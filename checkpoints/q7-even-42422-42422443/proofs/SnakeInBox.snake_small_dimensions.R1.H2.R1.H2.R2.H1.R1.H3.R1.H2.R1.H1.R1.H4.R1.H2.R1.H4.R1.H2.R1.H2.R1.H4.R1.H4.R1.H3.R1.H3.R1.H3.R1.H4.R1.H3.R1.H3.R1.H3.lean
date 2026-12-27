import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s26533 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 1144050653250650117) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 846767996055027750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811043) (lf 8191147092427720228900) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3539291) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 8560081960708442816524) (lf 130306960629901) (lf 130306960629901)) (lf 8389533805)) (node (node (lf 1812111379) (lf 119855693643804) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 136354072559706) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 6936696429023057936404) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 981886983751221386) (lf 1035923580733145134) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12550824091) (lf 8486466144289054965814) (lf 12550824091) (lf 12550824091)) (node (lf 52233044189211) (lf 8117288053041151606810) (lf 52233044189211) (lf 52233044189211)) (lf 2089087))) (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 16912449564) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 7674485122781442850828) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 7674728336952530599984) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 113261777895476) (lf 11745452175) (lf 11745452175)) (node (lf 114912858300559) (lf 8191291194421656813580) (lf 114912858300559) (lf 114912858300559)) (lf 1957999)) (node (node (lf 99516071190675) (lf 12214255623) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512781245968695334) (lf 7600869300864496861228) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 120960373522580) (lf 7674674278363839266836) (lf 120960373522580) (lf 120960373522580)) (lf 8121147495)) (node (node (lf 51131384602653) (lf 927841584031383557) (lf 51131384602653) (lf 51131384602653)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 51133398229021) (lf 7305757414586021543962) (lf 51133398229021) (lf 51133398229021)) (lf 3514795))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 1080966172666970140) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 5903651734897633214476) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 8560289150480558047288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030849681) (lf 112162668904506) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125297806) (lf 6936696425724523053070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040911055)) (node (node (lf 963870386017198214) (lf 16643981317) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 9372062976718496792620) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 8117261029244364079126) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 2617548835) (lf 1080976069681348684) (lf 2617548835) (lf 2617548835)) (node (lf 1515697) (lf 9298194954321929224270) (lf 1515697) (lf 1515697)) (node (lf 69825364418639) (lf 6789140497428692369440) (lf 69825364418639) (lf 69825364418639)) (lf 3293455))) (node (node (node (lf 598041) (lf 3244369) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 8191075021639542636556) (lf 59928551661581) (lf 59928551661581)) (node (lf 909387) (lf 8560226107782356140102) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 139651667968076) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 8560280120191559106574) (lf 14027432137) (lf 14027432137)) (lf 132507191877809)) (node (node (lf 14563877015) (lf 1035922481221517356) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 9150422829054728552500) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248486510616) (lf 8117414151631694954518) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 136905708208312)) (node (node (lf 11611218085) (lf 1080981565829988359) (lf 11611218085) (lf 11611218085)) (node (lf 1459205866317692932) (lf 9372081032898448162936) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 14967087265) (lf 7674692299359418548256) (lf 14967087265) (lf 14967087265)) (lf 3211553)))) (node (node (node (node (lf 286731) (lf 3457327) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 11543085084) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 846777891659677752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906414757) (lf 8191201135623248773156) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812045835) (lf 3342687) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 102266258800686) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 8191183108030599725068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389500973)) (node (node (lf 12013707411) (lf 131948911755271) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 136354877866086) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564352197) (lf 8191075026037589147668) (lf 14564352197) (lf 14564352197)) (lf 111830139851395718072385586)) (node (node (lf 51129505521691) (lf 1135002772535476270) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 9298239977124063477814) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 6789149501329412243482) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17114718431))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 1035922479140667420) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 6051198665889813790732) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996326) (lf 8191291214212866113584) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42334217805837) (lf 3506539) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 8560262104693537964044) (lf 122609573945487) (lf 122609573945487)) (lf 7584210991)) (node (node (lf 810731505810817156) (lf 13825064965) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 9371756731943835041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 7674692292762348781588) (lf 52232775720983) (lf 52232775720983)) (lf 8523800663)) (node (node (lf 51131384569869) (lf 1135007170581987382) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 9298122895628379537484) (lf 16980091053) (lf 16980091053)) (node (lf 1810651) (lf 8191201130125690634266) (lf 1810651) (lf 1810651)) (lf 3227913))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 1135019264605519900) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 7674539165976971395084) (lf 13893197963) (lf 13893197963)) (node (lf 16712081641) (lf 8560226102284798001212) (lf 16712081641) (lf 16712081641))) (node (node (lf 927820697673220230) (lf 3219847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 7674584203072756809742) (lf 62127843434573) (lf 62127843434573)) (lf 16040714415)) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 9298077843139431333934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068487) (lf 7305631311597431685142) (lf 135804653068487) (lf 135804653068487)) (lf 2039929)) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 11476983971) (lf 11476983971)) (node (lf 12685025441) (lf 9298194958719975735382) (lf 12685025441) (lf 12685025441)) (node (lf 14967070927) (lf 6936723457217891975200) (lf 14967070927) (lf 14967070927)) (lf 3277077))) (node (node (node (lf 1253511) (lf 3473751) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1135043453861691420) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 8117306059743079727116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 614443) (lf 8191345275000580702288) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 113258757996549) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 16174948497) (lf 7969669061156398088212) (lf 16174948497) (lf 16174948497)) (lf 132506789224625)) (node (node (lf 12416458905) (lf 1116987274514333740) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 9298077846437966217268) (lf 16711622825) (lf 16711622825)) (node (lf 1777879) (lf 8191246163922941165590) (lf 1777879) (lf 1777879)) (lf 1007707)) (node (node (lf 1368103) (lf 1144031962022789206) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 1130524462145044492) (lf 13758963909) (lf 13758963909)) (node (lf 14832836817) (lf 8117450185926272122912) (lf 14832836817) (lf 14832836817)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 12482723868) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 972880880249536572) (lf 5973286983) (lf 5973286983)) (node (lf 15839297700) (lf 8191201136722760400934) (lf 15839297700) (lf 15839297700))) (node (node (lf 11476770955) (lf 3457383) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 119858445107246) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 8117414146134136815628) (lf 52232238784583) (lf 52232238784583)) (lf 16175177933)) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 138554572243056) (lf 103915996881045) (lf 103915996881045)) (node (lf 14161584277) (lf 6936723450620822208532) (lf 14161584277) (lf 14161584277)) (lf 2056403)) (node (node (lf 33537051025421) (lf 927840484519739397) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 9150512904345811009594) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245001371) (lf 7674638252865355120666) (lf 122610245001371) (lf 122610245001371)) (lf 8523817073))) (node (node (node (lf 172037) (lf 3506491) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1080962874132037660) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 7674512144379207122956) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642343) (lf 7305757431078695960632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835723) (lf 3441009) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 102266795671606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439694991) (lf 6493920524759159963662) (lf 122609439694991) (lf 122609439694991)) (lf 8523735119)) (node (node (lf 10256777027746147745798) (lf 14362402902) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 8560136008302017871892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575)) (node (node (lf 1297054836503805968) (lf 1080966172666970119) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 2089147) (lf 9298239989218691383372) (lf 2089147) (lf 2089147)) (node (lf 16980353243) (lf 8117504225823265783834) (lf 16980353243) (lf 16980353243)) (lf 3178765))) (node (node (node (lf 139269) (lf 3440973) (lf 139269) (lf 139269)) (node (lf 12550758563) (lf 1144027563506122780) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 8559982881516640485388) (lf 1679437) (lf 1679437)) (node (lf 16712016041) (lf 8560280145480326545468) (lf 16712016041) (lf 16712016041))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716465226540187664) (lf 8117414147233648443406) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7584194609)) (node (node (lf 3825410069) (lf 17046741118) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 9298194936729743179822) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 8191093041535610290198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66527500640313)) (node (node (lf 10773096719422698307588) (lf 1080977169192976462) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5033746499) (lf 9298239996915272777818) (lf 5033746499) (lf 5033746499)) (node (lf 17114587343) (lf 7305703374689027883040) (lf 17114587343) (lf 17114587343)) (lf 3211543))) (node (node (node (lf 1253509) (lf 3277145) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7674593209172499939340) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 8560289168072744091736) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 98964972404764) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 119861129461846) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 6936669407425293664276) (lf 6107586627) (lf 6107586627)) (lf 1085498367919390896)) (node (node (lf 1269787) (lf 1144008872278605868) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281258) (lf 9298122882434240004148) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1777865) (lf 8191345243114743496726) (lf 1777865) (lf 1777865)) (lf 2056411)) (node (node (lf 56628540203047) (lf 1144034161046044762) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 1130525562327777302) (lf 56630151028807) (lf 56630151028807)) (node (lf 122060556402896) (lf 8560226086891635212320) (lf 122060556402896) (lf 122060556402896)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 14630469660) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1044938474623098940) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 7674692308155511570480) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 138550143057966) (lf 11879702671) (lf 11879702671)) (node (lf 100949364644900102929465414) (lf 8191237151226128269324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1941677)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 139654889193596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832672917) (lf 7674638249566820237332) (lf 14832672917) (lf 14832672917)) (lf 8121131061)) (node (node (lf 33537319477269) (lf 1144013270325116980) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 9298140900131284402234) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224362949183415074970) (lf 6936804518712649908250) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195139))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 3020251171) (lf 963870381587218460) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 8559955859918876213260) (lf 6107537483) (lf 6107537483)) (node (lf 16175145191) (lf 8191201146618365050936) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 131406606491791) (lf 8117243010447808053262) (lf 131406606491791) (lf 131406606491791)) (lf 17114734831)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 9298122878036193493036) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653084887) (lf 8560280123490093989908) (lf 135804653084887) (lf 135804653084887)) (lf 16712130743)) (node (node (lf 1297054836503805968) (lf 927853678659469317) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139650460467374) (lf 9372081008709192351820) (lf 139650460467374) (lf 139650460467374)) (node (lf 1826911) (lf 8560262112390119358490) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 204817) (lf 3440975) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1080983764853276700) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 6936696424625011425292) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 8191246189211708604484) (lf 893027) (lf 893027))) (node (node (lf 5435957263) (lf 3359103) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 8191237152325639897102) (lf 14027448521) (lf 14027448521)) (lf 7583965233)) (node (node (lf 5973155865) (lf 819749699107340332) (lf 5973155865) (lf 5973155865)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 8117360108436166410262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775325369)) (node (node (lf 99517413499043) (lf 1144027563506122757) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 9372081016405773746266) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 6936804522011184791584) (lf 140202699579599) (lf 140202699579599)) (lf 3326231))) (node (node (node (lf 1384593) (lf 3391835) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 113261241024556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 7231916387398939181068) (lf 121510062301325) (lf 121510062301325)) (lf 1958059)) (node (node (lf 14027202705) (lf 102263507337244) (lf 14027202705) (lf 14027202705)) (node (lf 64324987297813) (lf 138552827412566) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 8191048004439824875540) (lf 1728707) (lf 1728707)) (lf 958547)) (node (node (lf 102264984453258) (lf 837765192095219717) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104749883086422042) (lf 9298239976024551850036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 6789122479731647971354) (lf 16711885001) (lf 16711885001)) (lf 114852565098911132447113276)) (node (node (lf 88859811120685952419553286) (lf 1144046255204073477) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 828750299010629664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122060287901856) (lf 8560280130087163756576) (lf 122060287901856) (lf 122060287901856)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 1144050653720461432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 846773493613166640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709701) (lf 7674674287159932289060) (lf 15906709701) (lf 15906709701))) (node (node (lf 7379454317793767374980) (lf 3342685) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 6936804511016068513804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194637)) (node (node (lf 1812127763) (lf 126452763508764) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 811091)) (node (node (lf 18143888236565) (lf 1080959577006932014) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550758555) (lf 9298122883533751631926) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357961290) (lf 8191075029336124031002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523735135))) (node (node (node (lf 1335435) (lf 3227961) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 17046683676) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 8117206980551277395980) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 8117450194722365145136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 15944059559947) (lf 3391851) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 117659824472116) (lf 11745419407) (lf 11745419407)) (node (lf 122609573945543) (lf 8560226075896518934540) (lf 122609573945543) (lf 122609573945543)) (lf 7584211047)) (node (node (lf 10268876947) (lf 12214919222) (lf 10268876947) (lf 10268876947)) (node (lf 11437512781245968695318) (lf 7896017206044386557996) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 120960776175764) (lf 7969822183543728963604) (lf 120960776175764) (lf 120960776175764)) (lf 8121147479)) (node (node (lf 33537050976269) (lf 927841587722567734) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 8043708269816829296716) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605853) (lf 7674692296060883664922) (lf 68725718605853) (lf 68725718605853)) (lf 3383707))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 1144016568389681180) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 6493947545257412608012) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 7969876248729490063420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 113262180548666) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 7674566188674247294990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040911023)) (node (node (lf 963870385950048390) (lf 16643981319) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 8191048005539336503318) (lf 122609976631495) (lf 122609976631495)) (lf 16577781943)) (node (node (lf 11208532131) (lf 1080976068271767559) (lf 11208532131) (lf 11208532131)) (node (lf 1515681) (lf 9150566962934502342742) (lf 1515681) (lf 1515681)) (node (lf 1576329145188302926) (lf 8117306070738196004896) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3326223))) (node (node (node (lf 598057) (lf 3260753) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1144040757645852700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59929625468941) (lf 8560009903114404757516) (lf 59929625468941) (lf 59929625468941)) (node (lf 909355) (lf 8117540278809540624454) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 117661569302606) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 5903633724897170210836) (lf 16174948557) (lf 16174948557)) (lf 132507057856721)) (node (node (lf 10805780629) (lf 1035922481355735084) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 8117450180428713984022) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 136904768684216)) (node (node (lf 12148088997) (lf 1117010364258517078) (lf 12148088997) (lf 12148088997)) (node (lf 13758931139) (lf 138001326563388) (lf 13758931139) (lf 13758931139)) (node (lf 14967054545) (lf 7969840204539308245024) (lf 14967054545) (lf 14967054545)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 11677319196) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 882808887701962812) (lf 1646665) (lf 1646665)) (node (lf 15839592644) (lf 7674737337554715590692) (lf 15839592644) (lf 15839592644))) (node (node (lf 1812062219) (lf 3514795) (lf 1812062219) (lf 1812062219)) (node (lf 11142328842871013457958) (lf 112161863598126) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854107422429315212) (lf 7231970430594467725324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315497005)) (node (node (lf 14161191059) (lf 138547391594524) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352149) (lf 8560009907512451268628) (lf 14564352149) (lf 14564352149)) (lf 2056439)) (node (node (lf 15944730714125) (lf 1144009971319816197) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 9372026953419035902006) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825607806998102042) (lf 8117315074638915878938) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1148555360443678942))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1116987273641295900) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 6493920523659648335884) (lf 14564270277) (lf 14564270277)) (node (lf 1108013067185733798) (lf 8191345257408394657840) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 136351522422836) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 8191345237617185357836) (lf 131405666967695) (lf 131405666967695)) (lf 8523735143)) (node (node (lf 1237015) (lf 13825515598) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 7527091331768779194412) (lf 12416639143) (lf 12416639143)) (node (lf 48934106488855) (lf 7969840197942238478356) (lf 48934106488855) (lf 48934106488855)) (lf 8523800631)) (node (node (lf 85837127663781805736280076) (lf 1135007170716205110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913260) (lf 9150566957436944203852) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853197) (lf 8560136011600552755226) (lf 14832853197) (lf 14832853197)) (lf 3260681))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 1144026463994478620) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 7969687071156861091852) (lf 14698504387) (lf 14698504387)) (node (lf 16175145161) (lf 8117540273311982485564) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030833297) (lf 131953878499386) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434569) (lf 7305658328797149446158) (lf 62127843434569) (lf 62127843434569)) (lf 1974385)) (node (node (lf 3825410071) (lf 16912449543) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 9298086850338686091310) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804653068439) (lf 7969714098252183502870) (lf 135804653068439) (lf 135804653068439)) (lf 8121032793)) (node (node (lf 12013854883) (lf 1144026463994478597) (lf 12013854883) (lf 12013854883)) (node (lf 12416589985) (lf 9298239994716249522262) (lf 12416589985) (lf 12416589985)) (node (lf 17114587355) (lf 8117315077937450762272) (lf 17114587355) (lf 17114587355)) (lf 3293461))) (node (node (node (lf 1384583) (lf 3178841) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 1144050653250650140) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 8191093036038052151308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133264657432618) (lf 8560280156475442823248) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 131950455947269) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 136353267253326) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 5903651739295679725588) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1085498367919587536)) (node (node (lf 14563942553) (lf 1116987274648551468) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 9150512901047276126260) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 8117504223624242528278) (lf 16711885015) (lf 16711885015)) (lf 1007675)) (node (node (lf 30239724216359) (lf 1080983764853276677) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646789) (lf 846754801915494414) (lf 1646789) (lf 1646789)) (node (lf 14832836769) (lf 8117459193125526880288) (lf 14832836769) (lf 14832836769)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 13690830876) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 990895278759051324) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 8560136018197622521894) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3506535) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 126455514972206) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 8191201122429109239820) (lf 44535523106831) (lf 44535523106831)) (lf 16175177901)) (node (node (lf 12013756563) (lf 11677319173) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 139654083887216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832836805) (lf 8117315071340380995604) (lf 14832836805) (lf 14832836805)) (lf 1728691)) (node (node (lf 51129237069837) (lf 1080962875541815348) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 9150548933142830039098) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 7969786158045244817434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389599345))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 1116991671687872540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 7969660049559096819724) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 7674692312553558081592) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 112162400469046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131406606491847) (lf 6936642382528994508814) (lf 131406606491847) (lf 131406606491847)) (lf 8523735087)) (node (node (lf 84023517546404981246148614) (lf 14630469637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 8117504222524730900500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114800375)) (node (node (lf 158331889221656) (lf 1116994971095728186) (lf 158331889221656) (lf 158331889221656)) (node (lf 1499311) (lf 9372026965513663807564) (lf 1499311) (lf 1499311)) (node (lf 1810637) (lf 8560226083593100328986) (lf 1810637) (lf 1810637)) (lf 3195149))) (node (node (node (lf 204805) (lf 3457357) (lf 204805) (lf 204805)) (node (lf 12550758539) (lf 1117010363385823260) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 6125039685380314759180) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 8560289152679581302844) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 8191201123528620867598) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7584161873)) (node (node (lf 5972893717) (lf 17046757502) (lf 5972893717) (lf 5972893717)) (node (lf 136901614297269) (lf 9298239972726016966702) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571222) (lf 8117315072439892623382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 113643491687329514818043960)) (node (node (lf 10773132748219717271556) (lf 1117005966212005966) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5570617411) (lf 9372026973210245202010) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 7674638256163890004000) (lf 122610245099727) (lf 122610245099727)) (lf 3227927))) (node (node (node (lf 1384581) (lf 3293529) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8117315066942334484492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 8560289170271767347292) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 98965106622492) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 7674539170375017906196) (lf 6107586579) (lf 6107586579)) (lf 1085498367650955440)) (node (node (lf 50031738724379) (lf 810743593928343557) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104750433446281242) (lf 9298140896832749518900) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 2040025) (lf 8560280124589605617686) (lf 2040025) (lf 2040025)) (lf 2056379)) (node (node (lf 88858040197222780681601030) (lf 1080990363332509798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 846761398985261082) (lf 56630687948871) (lf 56630687948871)) (node (lf 999920078052524192) (lf 8117540257918819696672) (lf 999920078052524192) (lf 999920078052524192)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 15435874332) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 5460875833932270125068) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 8117414165925346115632) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3260777) (lf 11476885643) (lf 11476885643)) (node (lf 16040468655) (lf 139649654702126) (lf 16040468655) (lf 16040468655)) (node (lf 100949364644900102929465358) (lf 7674737324360576057356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484301)) (node (node (lf 83417800140907063963435012) (lf 12080021511) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163456660) (lf 9297942734051098345516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960776290500) (lf 8117360107336654782484) (lf 120960776290500) (lf 120960776290500)) (lf 8389566517)) (node (node (lf 51129505521685) (lf 837769595174993974) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570745373) (lf 9298239979323086733370) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956382669815962) (lf 7969822186842263846938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260675))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 981884780365135900) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 5903633720499123699724) (lf 6107553867) (lf 6107553867)) (node (lf 16712016103) (lf 8560136028093227171896) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891447050372) (lf 3391859) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 136351656640566) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297862) (lf 8191029986742780477454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194319)) (node (node (lf 819738705199775878) (lf 16107044869) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282290327) (lf 9298140892434703007788) (lf 12282290327) (lf 12282290327)) (node (lf 122610110881943) (lf 5903651740395191353366) (lf 122610110881943) (lf 122610110881943)) (lf 17114783975)) (node (node (lf 1319065) (lf 963882479369502796) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 9298122896727891165262) (lf 1548473) (lf 1548473)) (node (lf 52232909938767) (lf 8191345245313766752282) (lf 52232909938767) (lf 52232909938767)) (lf 3211535))) (node (node (node (lf 335889) (lf 3457359) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1117012562409111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 8191291225207982391364) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 131955086458956) (lf 12282405043) (lf 12282405043)) (node (lf 16174948559) (lf 8117459183229922230286) (lf 16174948559) (lf 16174948559)) (lf 111225344864161882050265136)) (node (node (lf 10268893333) (lf 837764097616855084) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297257) (lf 9372080992216517935150) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 8191147084731138834454) (lf 1777753) (lf 1777753)) (lf 136904835801273)) (node (node (lf 11611185315) (lf 1144027563976278094) (lf 11611185315) (lf 11611185315)) (node (lf 945866985711370435) (lf 9298240003512342544486) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1144036915530088654) (lf 7969822190140798730272) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3162395))) (node (node (node (lf 1646737) (lf 3440987) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 117659287601196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 7674638245168773726220) (lf 130306155323533) (lf 130306155323533)) (lf 1663147)) (node (node (lf 7674638256168252850316) (lf 112159112134684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 8559982885914686996500) (lf 1728659) (lf 1728659)) (lf 958515)) (node (node (lf 119857170497674) (lf 837765197128482862) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685107371) (lf 9372026952319524274228) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 6936696432321592819738) (lf 16711884953) (lf 16711884953)) (lf 139105000063196)) (node (node (lf 127005875314855) (lf 1144046255673950320) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 846764697520144416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 120960776274080) (lf 8560289137286418513952) (lf 120960776274080) (lf 120960776274080)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 548869) (lf 548869)) (node (lf 8486322024707362447494) (lf 1144050653250650119) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 936845486160740400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709669) (lf 8117396144929766834212) (lf 15906709669) (lf 15906709669))) (node (node (lf 1138699) (lf 3277151) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 7674674273965792755724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194605)) (node (node (lf 10134659219) (lf 126452897726492) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 139652607492186) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 7969714097152671875092) (lf 14698569875) (lf 14698569875)) (lf 811059)) (node (node (lf 18143888236557) (lf 1080959575597105159) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 8855419040162426601526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 8560009910810986151962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14093884496544902529118))) (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 918828887084204060) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 5682263784414951669772) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 7674737344151785357360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143932939) (lf 3441003) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452239) (lf 119858847760436) (lf 16040452239) (lf 16040452239)) (node (lf 131405666967751) (lf 8117540246923703418892) (lf 131405666967751) (lf 131405666967751)) (lf 8523751535)) (node (node (lf 12147925139) (lf 12483354682) (lf 12147925139) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 8855247897879028072492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 8117396136133673811988) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 51129237020685) (lf 1080963975053443126) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058221) (lf 8855365009061525962828) (lf 12685058221) (lf 12685058221)) (node (lf 68725718491165) (lf 7969840201240773361690) (lf 68725718491165) (lf 68725718491165)) (lf 3178761))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1080976068271767580) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 6789095450437302304780) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 8117459208518689669180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 3449251) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 8117288046444081840142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718415)) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 6493974572352735019030) (lf 122609976631447) (lf 122609976631447)) (lf 16577650871)) (node (node (lf 11476967587) (lf 1117004866700378188) (lf 11476967587) (lf 11476967587)) (node (lf 1450145) (lf 9298140915524447191126) (lf 1450145) (lf 1450145)) (node (lf 1576329145188270158) (lf 6494001599448057430048) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3178773))) (node (node (node (lf 79791760605869320014184452) (lf 3342673) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1135039055815114780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 7231862344203410636812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 8191345269503022563398) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 119860592590926) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 6789077440436839301140) (lf 14027432081) (lf 14027432081)) (lf 132507057856689)) (node (node (lf 12416393365) (lf 1080958477495304236) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280873) (lf 9371783757939645825076) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 8191237156723686408214) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1024123)) (node (node (lf 12148121765) (lf 1135024762768031830) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 792710506875322380) (lf 1614019) (lf 1614019)) (node (lf 14967054497) (lf 8117414157129253093408) (lf 14967054497) (lf 14967054497)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 12080021532) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 891816086956720188) (lf 4899528773) (lf 4899528773)) (node (lf 15839592612) (lf 7969840207837843128358) (lf 15839592612) (lf 15839592612))) (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842871013457934) (lf 113261375242286) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898083468) (lf 7674692288364302270476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974509)) (node (node (lf 10403111059) (lf 139646903238684) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832787653) (lf 7674584206371291693076) (lf 14832787653) (lf 14832787653)) (lf 2023635)) (node (node (lf 33537051025429) (lf 1144009971790233646) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 9372062982216054931510) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 6789194537325686030362) (lf 122610379350171) (lf 122610379350171)) (lf 8523849849))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1135001672419213340) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 6789068428839538032652) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365720617126) (lf 8560280138883256778800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 138550545711156) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439695047) (lf 8560280119092047478796) (lf 122609439695047) (lf 122609439695047)) (lf 7449927759)) (node (node (lf 47832446984211) (lf 13825531982) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639127) (lf 8855274919476792344620) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 8117414150532183326740) (lf 47834326425623) (lf 47834326425623)) (lf 7986798679)) (node (node (lf 1318945) (lf 918836587491065914) (lf 1318945) (lf 1318945)) (node (lf 1532087) (lf 9298140910026889052236) (lf 1532087) (lf 1532087)) (node (lf 16980353243) (lf 8117450182627737239578) (lf 16980353243) (lf 16980353243)) (lf 3293449))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 1117005965339246620) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 8117261023746805940236) (lf 14698504331) (lf 14698504331)) (node (lf 16175145129) (lf 8560262131081817030716) (lf 16175145129) (lf 16175145129))) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686377) (lf 136351925076026) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434513) (lf 7674638246268285353998) (lf 62127843434513) (lf 62127843434513)) (lf 62129856716849)) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 9298122879135705120814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804116066455) (lf 8117288050842128351254) (lf 135804116066455) (lf 135804116066455)) (lf 8121032761)) (node (node (lf 1351717) (lf 1144026464464650316) (lf 1351717) (lf 1351717)) (node (lf 103366442483872) (lf 9298194960918998990938) (lf 103366442483872) (lf 103366442483872)) (node (lf 14967038159) (lf 6789194540624220913696) (lf 14967038159) (lf 14967038159)) (lf 3326229))) (node (node (node (lf 1646727) (lf 3211609) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 1144052852273938460) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 6494001588452941152268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 8560289163674697580624) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 139647037456389) (lf 14026940559) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 138552290541646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 6493947549655459119124) (lf 1728595) (lf 1728595)) (lf 1085498367919587504)) (node (node (lf 14564139161) (lf 1135001673023848492) (lf 14564139161) (lf 14564139161)) (node (lf 9150418326558640242840) (lf 9298086853637220974644) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 8191291199919214952470) (lf 14564384969) (lf 14564384969)) (lf 2072827)) (node (node (lf 56628540153895) (lf 1080983766262743130) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679557) (lf 846758100450377748) (lf 1679557) (lf 1679557)) (node (lf 14832771233) (lf 8560181050895361425440) (lf 14832771233) (lf 14832771233)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 13825064988) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1130524465366270012) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 8117396151526836600880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3539303) (lf 10403045515) (lf 10403045515)) (node (lf 11879702695) (lf 131953073193006) (lf 11879702695) (lf 11879702695)) (node (lf 52232238784527) (lf 8560136003903971360780) (lf 52232238784527) (lf 52232238784527)) (lf 2072813)) (node (node (lf 14161240211) (lf 11678048302) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 138555109113976) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832836757) (lf 6789194534027151147028) (lf 14832836757) (lf 14832836757)) (lf 137455463973042)) (node (node (lf 51131384569883) (lf 1116991672695062580) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 9298122885732774887482) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675162) (lf 8117360110635189665818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 211114689233008))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1135006070465789980) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8117234002149041668108) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 7969840217733447778360) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 113261912113206) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 7674512145478718750734) (lf 122609439662223) (lf 122609439662223)) (lf 7449731119)) (node (node (lf 10256777044238889312262) (lf 14630838362) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669463) (lf 9298077842039919706156) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 8560226080294565445652) (lf 122610110882003) (lf 122610110882003)) (lf 16712130791)) (node (node (lf 158331889221648) (lf 1135009369605242938) (lf 158331889221648) (lf 158331889221648)) (node (lf 2089143) (lf 9298276018015710412876) (lf 2089143) (lf 2089143)) (node (lf 2072797) (lf 8117540254620284813338) (lf 2072797) (lf 2072797)) (lf 3244301))) (node (node (node (lf 335877) (lf 3359055) (lf 335877) (lf 335877)) (node (lf 6862972516324592599178) (lf 1135024762163740700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 6493974566855176880140) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 7674737355146901635140) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731791) (lf 3506557) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 7305793436785970806798) (lf 14027448525) (lf 14027448525)) (lf 7584161841)) (node (node (lf 3825475609) (lf 783720902088310828) (lf 3825475609) (lf 3825475609)) (node (lf 12416639145) (lf 9372026949020989390894) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 8191102048734865047574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775456473)) (node (node (lf 10773132750418740527108) (lf 1135020364721520718) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 9298276025712291807322) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 8117360113933724549152) (lf 140202699612375) (lf 140202699612375)) (lf 3277079))) (node (node (node (lf 1646725) (lf 3342681) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 6789194529629104635916) (lf 121509793849485) (lf 121509793849485)) (lf 2056431)) (node (node (lf 11879587985) (lf 100064484048924) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 7969687075554907602964) (lf 1761491) (lf 1761491)) (lf 1085497268139327664)) (node (node (lf 10404368996933625331722) (lf 819750793317302277) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11585104750433446215706) (lf 9371927873127721943092) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1777817) (lf 8560289131788860375062) (lf 1777817) (lf 1777817)) (lf 2072701)) (node (node (lf 88859811084653856798556166) (lf 1117019160351539302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1130517866014703642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122060556402848) (lf 8560262115688654241824) (lf 122060556402848) (lf 122060556402848)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 16107044892) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 5903597691702104670220) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 8191201142220318539824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624369291) (lf 3309929) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 102266661453876) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 8117459182130410602508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980484269)) (node (node (lf 10182728842672787832836) (lf 12080701492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 6862999537914772619308) (lf 1499191) (lf 1499191)) (node (lf 120960776290452) (lf 8560081965106489327636) (lf 120960776290452) (lf 120960776290452)) (lf 2023543)) (node (node (lf 33537319477261) (lf 918834384642424837) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8117396139432208695322) (lf 1810525) (lf 1810525)) (lf 3293443))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 3020251147) (lf 1144014369366392860) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 8117243009348296425484) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8191327247407931654200) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401540) (lf 3424627) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 138550679928886) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 6493947546356924235790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194287)) (node (node (lf 963853893275631750) (lf 16107217008) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577388711) (lf 9298239971626505338924) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 6936669408524805292054) (lf 135804250415303) (lf 135804250415303)) (lf 17114783959)) (node (node (lf 1319057) (lf 981896877879017548) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 9298140911126400680014) (lf 1548465) (lf 1548465)) (node (lf 69825364451415) (lf 8560280126788628873242) (lf 69825364451415) (lf 69825364451415)) (lf 3244303))) (node (node (node (lf 598033) (lf 3490127) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1135026961187029020) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 7969714092754625363980) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 8191345268403510935620) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 14027448465) (lf 8117504219226196017166) (lf 14027448465) (lf 14027448465)) (lf 132507192074449)) (node (node (lf 10805780631) (lf 918828887084204039) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297241) (lf 9297978767246163886132) (lf 136901614297241) (lf 136901614297241)) (node (lf 1549304248486510664) (lf 6936804516513626652694) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 136905708339416)) (node (node (lf 12148056227) (lf 1080981565829988357) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 14967087321) (lf 8117396142730743578656) (lf 14967087321) (lf 14967087321)) (lf 3490077))) (node (node (node (lf 1384601) (lf 3473755) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 8117360102938608271372) (lf 121509793800333) (lf 121509793800333)) (lf 1126030764565676202)) (node (node (lf 1204243) (lf 113254932381701) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 126458467762266) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 6493974571253223391252) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 119859250946194) (lf 927837185984806917) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685107355) (lf 9372062981116543303732) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 7674566195271317061658) (lf 1794139) (lf 1794139)) (lf 139105000063164)) (node (node (lf 127005875298467) (lf 1144046255204073479) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 1130524463487221792) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 7674638258362913259556) (lf 843875) (lf 843875)) (lf 3326247))))) (node (node (node (node (node (lf 155659) (lf 3440943) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1144052852743716988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 936845487771353136) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15637979301) (lf 7674692301558441803812) (lf 15637979301) (lf 15637979301))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 139649520484396) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 8117396131735627300876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389501005)) (node (node (lf 10403094675) (lf 131950321729564) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 131956831289446) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836819) (lf 8117288049742616723476) (lf 14832836819) (lf 14832836819)) (lf 679987)) (node (node (lf 33537319477275) (lf 1116988374025961518) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 9298194941127789690934) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 8117306067439661121562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783967))) (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 981879282806915100) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 5903624713299868942348) (lf 15638012103) (lf 15638012103)) (node (lf 1108016365787996358) (lf 8117504237917893689392) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 42333143965709) (lf 3457387) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 126455917625396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 8191327223218675843084) (lf 114912858267791) (lf 114912858267791)) (lf 7584211023)) (node (node (lf 12147957909) (lf 13691314252) (lf 12147957909) (lf 12147957909)) (node (lf 12416639155) (lf 9297969755648862617644) (lf 12416639155) (lf 12416639155)) (node (lf 52232775721031) (lf 8191183112428646236180) (lf 52232775721031) (lf 52232775721031)) (lf 8523800679)) (node (node (lf 51131384569877) (lf 1116992772072472630) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091061) (lf 9298086866831360507980) (lf 16980091061) (lf 16980091061)) (node (lf 1567303803656044572) (lf 8117414153830718210074) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3211529))) (node (node (node (lf 1171591) (lf 3211591) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 1117004865827602460) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 6936669403027247153164) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915945) (lf 8117504244514963456060) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 783705509597364358) (lf 3187075) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 119859250413626) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8560009904213916385294) (lf 1712209) (lf 1712209)) (lf 17114718383)) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 9150503890549486485550) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 6789122477532624715798) (lf 118211661586583) (lf 118211661586583)) (lf 9372063017957162926262)) (node (node (lf 12013838499) (lf 1135019265209892940) (lf 12013838499) (lf 12013838499)) (node (lf 12685090993) (lf 9371927891819419615318) (lf 12685090993) (lf 12685090993)) (node (lf 14967070935) (lf 6789149504627947126816) (lf 14967070935) (lf 14967070935)) (lf 3195157))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1144046255204073500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 7674584201973245181964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811051) (lf 8560280150977884684358) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3244417) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 126457662455886) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 7305586274501646270484) (lf 16174948553) (lf 16174948553)) (lf 132507057660081)) (node (node (lf 14563877013) (lf 1080958476085460999) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280857) (lf 9150503893848021368884) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248486395928) (lf 8117459187627968741398) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1040507)) (node (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 846753702403866636) (lf 13758963909) (lf 13758963909)) (node (lf 14966988961) (lf 8560136014899087638560) (lf 14966988961) (lf 14966988961)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 12214255644) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 936852083230507068) (lf 5436416071) (lf 5436416071)) (node (lf 15570862244) (lf 8117414160427787976742) (lf 15570862244) (lf 15570862244))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 117659421818926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1695823) (lf 7969840193544191967244) (lf 1695823) (lf 1695823)) (lf 16980517101)) (node (node (lf 12013723795) (lf 11543814188) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 136355548954736) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832787605) (lf 6789149498030877360148) (lf 14832787605) (lf 14832787605)) (lf 2023603)) (node (node (lf 51129237069845) (lf 918833285130780677) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064438813) (lf 9150503897146556252218) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245066907) (lf 6936768489915630878746) (lf 122610245066907) (lf 122610245066907)) (lf 8523849841))) (node (node (node (lf 106501) (lf 3473723) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1144008871808172060) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 6936642381429482881036) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 8560289146082511536176) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 139650057355316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 113813078204559) (lf 5903624714399380570126) (lf 113813078204559) (lf 113813078204559)) (lf 7449927727)) (node (node (lf 10256632912558071889926) (lf 14362001413) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16577405111) (lf 9297996777246626889772) (lf 16577405111) (lf 16577405111)) (node (lf 52232641372183) (lf 8191201126827155750932) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647)) (node (node (lf 1297054836503805968) (lf 1080966174076698682) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1532079) (lf 9371927886321861476428) (lf 1532079) (lf 1532079)) (node (lf 14832853197) (lf 8117459189826991996954) (lf 14832853197) (lf 14832853197)) (lf 3326217))) (node (node (node (lf 204807) (lf 3375437) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 1135020364117164060) (lf 11745452171) (lf 11745452171)) (node (lf 8043708269824413548682) (lf 8191048000041778364428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016073) (lf 8191345264005464424508) (lf 16712016073) (lf 16712016073))) (node (node (lf 927837190347636870) (lf 3416479) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16174686353) (lf 138550948364346) (lf 16174686353) (lf 16174686353)) (node (lf 12396576851988690042896) (lf 8560081961807954444302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 62129722695761)) (node (node (lf 2214797333) (lf 17046683653) (lf 2214797333) (lf 2214797333)) (node (lf 12416639157) (lf 9298140893534214635566) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 8191075027137100775446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8120901689)) (node (node (lf 88253503491431971867082756) (lf 1080977167783411717) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 9371981937213971415130) (lf 4765294659) (lf 4765294659)) (node (lf 17114587351) (lf 6936768493214165762080) (lf 17114587351) (lf 17114587351)) (lf 3162391))) (node (node (node (lf 1187973) (lf 3227993) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 95669054717996) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 6936723446222775697420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056429) (lf 8191345279398627213400) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 1105948) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 139651802185806) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 6789095454835348815892) (lf 6107619411) (lf 6107619411)) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 1144008871808172037) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 8117540252421261557782) (lf 16711885015) (lf 16711885015)) (lf 2089211)) (node (node (lf 30239724199971) (lf 1135026961791287386) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 846759199962005526) (lf 1630279) (lf 1630279)) (node (lf 14564335777) (lf 8117504229121800667168) (lf 14564335777) (lf 14564335777)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 14362001436) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 999902478013808700) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 7231970450385677025328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 136351119769646) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 8117450174931155845132) (lf 52232104501263) (lf 52232104501263)) (lf 1941709)) (node (node (lf 7748434236364146507923) (lf 12080021509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 139654620758136) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564237461) (lf 6936768486617095995412) (lf 14564237461) (lf 14564237461)) (lf 8389599349)) (node (node (lf 18143888187405) (lf 1135006071070359604) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 8855419042361449857082) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 8560081968405024210970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 1144013269854748700) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 8191020978444014092300) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757367775272) (lf 8117414170323392626744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918813498284261508) (lf 3539313) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526737) (lf 119858981978166) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532684431) (lf 8117234003248553295886) (lf 131405532684431) (lf 131405532684431)) (lf 16175194343)) (node (node (lf 118209782161559) (lf 15435874309) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388631) (lf 9298086849239174463532) (lf 12282388631) (lf 12282388631)) (node (lf 119311441748119) (lf 8191345242015231868948) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 158331889188880) (lf 1144016568860000314) (lf 158331889188880) (lf 158331889188880)) (node (lf 2089135) (lf 9372062994310682837068) (lf 2089135) (lf 2089135)) (node (lf 16980353229) (lf 8191327230915257237530) (lf 16980353229) (lf 16980353229)) (lf 3260685))) (node (node (node (lf 598021) (lf 3408207) (lf 598021) (lf 598021)) (node (lf 1417261) (lf 1144031961552699420) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 6789122472035066576908) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579047833768) (lf 8117459212916736180292) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473615) (lf 3539325) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 7674728318260832927758) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 5972959257) (lf 810742499852582956) (lf 5972959257) (lf 5972959257)) (node (lf 12416639129) (lf 9298276001523035996206) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 7674638250666331865110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456441)) (node (node (lf 99517145063587) (lf 1135020364855738446) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 9372063002007264231514) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 8560081971703559094304) (lf 140202699612367) (lf 140202699612367)) (lf 3293463))) (node (node (node (lf 1253521) (lf 3359067) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 112161729380396) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 6936768482219049484300) (lf 114912724033677) (lf 114912724033677)) (lf 1958091)) (node (node (lf 14027071633) (lf 100064618266652) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794259) (lf 8117261028144852451348) (lf 1794259) (lf 1794259)) (lf 958563)) (node (node (lf 120409073868947) (lf 819750798618968110) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 9150620987438333214772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 6493974574551758274586) (lf 16711885001) (lf 16711885001)) (lf 8389566557)) (node (node (lf 88859811120682653817520134) (lf 1135039056419192944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1130524463084568602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122060556337312) (lf 8191345248612301635616) (lf 122060556337312) (lf 122060556337312)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 16643981340) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 6493893502061884063756) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 8560136023695180660784) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 112162266251316) (lf 11745452199) (lf 11745452199)) (node (lf 114912858300615) (lf 8117504218126684389388) (lf 114912858300615) (lf 114912858300615)) (lf 15906480301)) (node (node (lf 10182836931263069331460) (lf 12214255621) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761350267028) (lf 6936804515414115024916) (lf 118761350267028) (lf 118761350267028)) (lf 8523817079)) (node (node (lf 51129505521677) (lf 918834388467810358) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107373) (lf 9298276008120105762874) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605901) (lf 8191183115727181119514) (lf 68725718605901) (lf 68725718605901)) (lf 3416479))) (node (node (node (lf 122887) (lf 3260741) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 981886979388424220) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 8191029985643268849676) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803303) (lf 8191345261806441168952) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448974183116652550) (lf 3473779) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 139650191573046) (lf 16174686383) (lf 16174686383)) (node (lf 8781587041621250719886) (lf 6936669404126758780942) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114718439)) (node (node (lf 7896026202252887867526) (lf 16107233392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16577388695) (lf 9298276000423524368428) (lf 16577388695) (lf 16577388695)) (node (lf 119311441649815) (lf 7305604289999667413014) (lf 119311441649815) (lf 119311441649815)) (lf 17114783927)) (node (node (lf 1335331) (lf 1080976068271767557) (lf 1335331) (lf 1335331)) (node (lf 1548449) (lf 9371927887421373104206) (lf 1548449) (lf 1548449)) (node (lf 69825364451407) (lf 6493992592248802672672) (lf 69825364451407) (lf 69825364451407)) (lf 3260687))) (node (node (node (lf 335897) (lf 3211601) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 1144034160575987740) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 8117288045344570212364) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 8117504250012521594950) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 138552156323916) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595473) (lf 8191345238716696985614) (lf 132505178595473) (lf 132505178595473)) (lf 132507192074417)) (node (node (lf 12416393367) (lf 927836086473162757) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 8855274923874838855732) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854838808) (lf 8117396137233185439766) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 136905708339384)) (node (node (lf 99517413531813) (lf 1080981567239487574) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 9372081028500401651824) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967087313) (lf 8191183119025716002848) (lf 14967087313) (lf 14967087313)) (lf 3178785))) (node (node (node (lf 1646745) (lf 3490139) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 8191147079233580695564) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 1543675923) (lf 117656670355484) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 131956025983066) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134467) (lf 6789122476433113088020) (lf 14430134467) (lf 14430134467)) (lf 974931)) (node (node (lf 119859250946186) (lf 963865986695086126) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399583387) (lf 9372080995515052818484) (lf 103916399583387) (lf 103916399583387)) (node (lf 52233044189259) (lf 7969714100451206758426) (lf 52233044189259) (lf 52233044189259)) (lf 139104999932092)) (node (node (lf 6715398561535624495238) (lf 1135043454465704056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 846766896543399972) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 8117360116132747804708) (lf 811075) (lf 811075)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p26533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc39781f1047e3e8a7dec1f10c313ee61648282905300e401e8fb88f471e8c4144fbb9f5633c2400c8b510013ee62b985229f6f00dc01e84e309193ed66bb8cfd03163152741c6bb09b6130a6e3c23f1d05362631f87351f35343e6c48d0f0306371a7d9c2a905153ec635d84db0de13ebe35b86ec9f5b13bc2de85849e773cec24c485b916a216a7d5cfa918b2062c6bd4fa98306065c6234f8f807200ec7c74fa785da1c521b8c76b047e0dc27d2c3b3075e26a44da823b07123cfa7d1c6191ee60dc27d0c6790de13e7e404882e9f3b17342fc4f8b807200ec16d8f8a9f371adc3144f998d76136c37547858ece1e127cbc7370ade1d727cac6bd057e1bb27c9c3590e721d7a447c88f118a21627c8c6490c153e3e1b183169f1b00e401e8f889f170d6418b4f898ae6147a3d4c8c10f5201927adc4d11eb601927c3c15f01053e1643587cf918e1f3a7b4c57b0105233e0b48f689177233c45d87089ea706c47a987d29f0721b43e3c8c90f8d3dde7bb81b89f03105c2b34f7f81fe04c27bec16102753b9e411880e8f673b9c3d94f7b880a13127bcc57b1ed92d7616b82d916b9206e462881a917b231445e870890df230443747b9918e1ee27bbc86f1ea723043f14bc59eee3d4c5e24f778b7a17045de4f758e4e1aac2aa85530b720fbc3c28f070c2d3dce448882e90d31cb429888690c2d3dc646487b29edf05ac7b4c0f50105255e1c8838d12ad007e7b7870b0cea3da432486ed0dd6182c3af860d045a03e401e8083003e08b41b182c903cd3dbe38586750ca61bac217875c9edb13a40414f6b81ee020a7b4c36b0e163d9e2bd87609ecb1ba41e64f638ae61d827b0c82b10313d7e2b387ab80ca1eac4384f5b9eb61ea27aec86f1eb7230443047eb91821faa7acc0ed01053d5e0b6808290ff1dc43b9817c82ff1ca42de84ef0b0a21fc445883111c60dd4331878482fb05f40bf4f558ade154a0bec02102f93d4e2df8bba9ea30b3c16680829e9f0dd47a5858a839f084c0e74f4d87b20f5428d4f4b906620dc44045b18ee216c277ac76d1de9219e462886690bb222c42e4f4982da08b47a3c0f901053ac63b581730b423ac2750c5ad1d413d1641b88329e872074448c8b511213d0675288ca9e7f0b6479ec76b06e13cee465885591b6215277cc5fd1df13ce607580c89e6f0fcc30b4f358d1e1df2799c43d09053c2e21680829cf7110427b85af0b3139e63b98e79070a39ec17482eb1e151f6e46387da9e631eac0324e798ee619ec12882531cf1208e46088229e5f08ac32b4f2d90e6209e44388269e3f15a478f4f2b8ad217d23d1c7a30ffd3ca634886ea9e4f1af437848a7914e19aa792c6b90f153c8e2d6877e919b140c016479f8f3e2332126c24d0cf93c861f684829e3f13d42a94f1d8e26147243bc8db10ed3c6e08681428aaf13e427d802c8aa3155c38685509e331124222802c8c3717f430d4f178e7a1e2a78ac225043e1832789c46b1de6213c38188a18f46228433548a38cd60a2c45188cf10093c463bc8f0f8cd6232c46d88a08f431e8443f4879919e21e2785c44d1e153c3604e81771e17112c016443f888610fc0164e9d9d3a21e2784c02902f53c1e77f88de9e0b234c429c8b510a53c0e778846c9e03201c77fc8c5111d3bf611f828a9df708dc155828a9cff39fc3354ef987e6186a434c891116a21a274cc769047e05cc74c8784850f0a1c24d4ef7847e0b641bc45b18b621dea77ac5b50ef53bce2c1846b1de321dc46d884e9c5f1b643698e2e9ddf21dc46d88ca901322d4404428f8ece08fc1478785101222d44704eed83fe1b0c10147ab915a1eaa775c3d508050a560258221052a07fa774c7c71dcf23243f0410b89fa1652084c10b02121c52772c13b0e8a04f2173c03905b60b9c0944ee3884612942754ee18e1e1c4c2a745358a6a14e438a4edf8db2134276ec03902ca020a2a4c623084e152276dc6250cf93b6602683d7087a100276bc04b048a091c1004ed58442087c13d44ad895a0f5c2004ed19da23b4c203840509460f542414ed38842108c2414ed1895a39d2767c773049219f2766c16d08663b2a2a4c04b0a913b2e025822301053b2608381289d8f05e40bd83830b2219f2762c10702ca04a22a4c203005610122a1c5490a861c52761c04d084e020a6f8c6d50db237c2760c11509ee05ea75fc76f0e761c5275ec107061e04a275dc0b5016e1a7c13d40b5806e02d23f4c8c90fd13ae610f804b0386080a422c8c710893ade27080829d6b1d94759858706e621dc37d87a311961de2759c765105220c43d187a1119621fc2c285870df2196c3bc4eb186ee1c1c2c44eaf8eda1a543be4ead86d20dac0414eab8862020a32cc6590ef2232c3d1882911720dc433387088cb3196432e870906e222f4462882c9d5316a42b985f49d4f13dc2d48e8d8ee217247464ea591b620a2751c7711d4313dc2c94e9f8a56126274ec79f11b93a6e21b846a9cef39dc2cd4e858d163a1274cce8706e93a5e16e83189d2b1f4c46087bc9d271d1438a4e9186c60c52747c42b0eb9174e3b884fd0ba63a3622385929d170794744c3ed0c213a1e46e882b919e20aa742c0a904cd3a0e16b83709d0319ac46e8e7f919e228a73ec2d906ed236646d88d89cf7166438983849cf3166473bc5030a0a00b273ac3d70811) (q (ReplayFast.packedGroup 6 0x18ec31545af88821a5c1f685af0bc6120a315c6270c5619b43618f159e2a41340ff504f89ee146a0e3c1c703cd3bb639a863b0eba1d7c2ad83690a620fbc313862b0cda3bb4826c1c30c19412e1ea8400a09315e4322875ca08f13d428d50458396410e11281fea08304241828128a07f40cc456503d87321de281dc3df1086019281cc6950ef53a3e3278e8ea0671e84471878487d31a5c1f4860a9f831cdc2bc808100fe01ec27a8fc11d8610b42aa90331f1140de04a80c6a06b15dc3b05033820a04ea788c4371e2140c6086815f027540be26e85f886bb1cdc1ae815f02763eb40148402a05b06f4756502b8ae61d72814c53110ce21ea813c8130f4d40960b28128a04736e42c35021812a033a720c10902510ac63d38813056138f63a7874b1c811a6e34d8e3ca03f135480ec5b30bf536e677787788b5f13dc2d783ed0a35366e6cd874d1b711eee3cc87baa0371f3c3cd501989aa10f434b85b31e41405e34b8f20a02b025406450138e661e2a15ec2bd0576020a808c5af1d451b1e3638f16a01f1a5c1f6860aa01708fc805500d8d2a3bd2805c3930ef23d041ba500981da0332738c6c51e2d1a6e3a68e708b6f1a6c2db877aa00f13bc2cf90058872160a801c5ab0b253fd63628ff4a00316a42c94f118eca08fc1c98f109fff10ec2c14ffd858e0b0c0414fef880600a409d4fcd821a04ea7dcc7a710260aca7d6c5510a9e140409d4fa98b8e13f42c94f7f847e0de27bdc22f0cad3de63998f758d8a1e2a42cc85910ce14c27a7c0eb01993cde11b88a6897b19dc25e4f2387aa1012789ce7f11193bee3cb879a9de71d9c7ba4edf8ed23c4a768c76b1e9d3af63b48ef28cb31d9432c4ebb808e3fba758c01b1ef521a62fe88689cfb139c7bc4e7788723ac20bfc76b02fd371e3b88e7691b700dc75d48cf8e5a3cda464c7711e450a3e359828e918f013476848c588363b7a461c19b1f9923060cc8fa8917f1dac6e348b980823dfa45ac6931f7122ce11688ce915b1d9c7d641cf8066073a455c6a91df522a60b28ebc914b023c76043758ed60dd208dc0310235185e2fe861683ab00cc0ea41d1806607420e9c03303a50f7e01a83de87c300d41f040af805e02ba055c02f015502b601780ac826701040994131808204c209ac041026904be020812e817f00fc05f40c1807e03020fac04303e907de02181f683e7010c0f9411f8062047a0fcc04303f10476018811c91371dac73e43f7808a0fda1fcc04507f10fd602283f487f701141fd46198bfa1862445c8db114900464568010907f22b441f47f9915a1fe23f6c8ad0fd91ede45687b690c722b444d4811915a20423dfc8ad0f7d21264568862907b22b44244837918220f23fbc8c10fed1f4e46087d2903f20dc40f4803906e200a3eec88b0fb9229e45a88a6913f22d44594889918a230a40bc8c5102d20d641a8888910720d44414843906a210a44ec835113d21d641a887490cb20d4432484d906a2132443c8871139204e44388128ff7221c3fd47ef910e1fba3ccc8c90f3120ee464883a8f2f231c3cb47f3918e1fca384c8bf0e11229645c87088cd722ac33547af915219aa3d6c8a50cd501963d780648f4f1eb403247a58f4e01923cdc7a500c900463cd80108f3b1e7400847998f32004274cc6b31d3120ce419883711ca1e121bcc76b06f10dce3b5837286ef1dac1bb47798eca1de22c3c7690b0d162e3b4858a8b071da42c145858ed216122c4c7690b113f7e0268fde9fbb011c7ee4f7d80923df279cc0471e713f0e3488fc29f6f1a447db4f358eda3cd2792c76f1e493c5e3b78f169dcb01247724eed80963bb2775c04d1dd53c6e0248f1a82171dc408544ad809a12b2762c0391d89152611285489d9300e476441ff809607fa100c04b0401080e0258202840f012c1034405809a1012204c04d0811100e0268402880301342004407809a101a73ac04d1ce91e2e3b7878a840b012c10245978ee2165a2cac7710b29166e3b8859a8b271dc42c945998ee21662750c7711d411dfe3b6877e817700dc05d40b7806e02da094c0390251032e02380ca819f011c067413d809204f209fc049027d050e0248142828301240a040cd808e0332063c047018d032602380c8817300dc05c40bd806e02f209dc0490275079e01d81e6870b1dcc1c2477d8eda1df23bdc76d0ef53f860238fe097331d945cc4bd98eca2f6273dc7711cf53e463468f909ff715cc2fd4ff9876205f27fbc38707993fd63b785d10f153fce3998f628f2f1e5c0084ff18ae61d8a7f7c0c7012e3fb604c867c9fd7172c0be4fe98b1a05f27f3c40507b21c5269dcc3b19c6062c69d4fe589fe14040164fe3805200842274fe181da12847ee4fdf893e0f5c2014fdd813203227edc04700960a9a5ccc7690ed62e627eccaed0b822be27e9c6490eb92f663b4876717b10d767e9804d0aa10d6e1ae835a9d1f3a3c3054fd78e6e15ac3b04fd58d661aac5a84f7b804a11247bd4fd38e6e15442a983d908053f4627a851e9f9f17ec7b4c5791ed13f360c1819718993f2e0b0815f0ec13f2621e84c086b70d6c0414fc79f8e066c0cf8c369f8f34dc0cb8caa9f8b006c00e817a9f871aec26b86f09f8315dc3ae4fbf86c60c6a7c6cf8f0e263e327dec56f0e6e153a7d1c5fd0d5e1cbc7de496192c225644aa895b0bfa) (ReplayFast.packedGroup 6 0x2da197c10502790c9e19783270e2946b63ed8107011e40440bd51ab84563b0a8d4c4f70b29254e4a989510105469e04788daa34b004c00d8082a347117c05651a19176223430d519f8d8218a28cec30d204943ee0a790faa3370244049867c9e5b159c1a6cf2d0699466624a80c0a2a3087c8a85177806245da8cbc08708b602ba165c6930595465607380b4a1e300dc077808289431284255867c9f3320ec4234e71897a10f425d90f10d9245c22ecc5d91ce112be3468f98853b12bc25b867c85270a4c14e867c8237040417a811aa327096c05751918086463e3d38827904e0d227c1c101031e054c08e8f830abd46362a281110279462e0868f7ca31312d42005187841607040e9518589ea15ac28f50e5828e03fc0c790e4800b20f4798800507e9457e070915ea307025c14980caa303066c774c1b11dd204728bfc421096a412a755c0f91d5545f614b82010046032a460c8c1184a061c617517b84f60a0407880b6a2f3051c07f812ea2ef3cc48bac7c9023945ce0739171811a031a8b7cf310ea220941a6516d8036019c05b516b8faa04c28b4c8a7105e0dda7c2c1311f0a157a055c18501551ece0ad91688157036c04480ab0f6606c28b4c1050251459e01080b6a2cb05240984fb981c23ee2479c02102510b2e16586f091e323c44798082a2c70b1411886eca2c323744158372a2bf1ea48a95027a04e0aba8aec2b90dd9456e4408f4506e51eae3d5855ea2b320f4438515783960bb28aac6990c1520fe0b0853f027d153641f88708a8f151c2a68714a2a71f8c0db51518386079a8a7c0f10169453631690430c4d452e308822b0c1538266498e0904b63872466c0e9206d094633d8251119a164a8a4c4410b56165a1e5c6f307961d8a8a3cead010619543b15145827615428a1c6b70c7e1baa8a0c51f08fa147289fc4f50e2936e6803859f1b711bd67a886f38dea19b4379513d8d22138c37548cf8bfa233a89dc15d027944e63698498a26f057c0a0454f89fa153a89ac3ff0e82153a85ac739216944ce34c827ea26318fc7c950b58ee642d2897c1e5225b0e94189410b8b8e042a895c5c71d413bd63478ef4a25318e435b86eaa24f1ae478b512591421ffa891c5cf209944864178f3ca23f1744826511d8ba23de288dc5cb0f1521a61f98868a2330b6c38a511784763cf288ac1c303fd414e389910720a60e12799c4d51e653a2e34f8e8aa2271c3c18951118e1a4222862c6070a3d42160f2869904f5225634c9084903f3e8c0f88895103e0c9276cc40508023b64862510f8222043c38a50ef811a039c05a80b721b6031c21e86c921dd443642687c2a217056c09d8ee505ce1c52884c179075e031a246c1610a7e04f2242c66d0cee121a240c48d0ce2121223ac48108ea19f2883c2e904a20e12882c6990c19440e30a81f507f621343fe5101805e037c3cd50ff8c3e14f420250fd8dc61b7433e50fb8202060c08e4f779eee157a87cc4330c221a3487650f78bd21bc2261c84d0fb112f625e84c29ad301140208d68a1d743ac3f3400d825e00340f950f5884e101a808c44120213f263628fc8a1e71c3428e50f18cda19dc24450ef8d3e42820bac58102e943b63ad865688f711c423d867c8e13224438450eb8fe607d2874c5692095439e07f811ca1cb047486388b8a1c70c2c09450e1866a0ca438a50df8f6e047286ec10103160472442c7bf1109047e17a811e8fb7023c05b411f80c2018c0e9811f0f971fbc3e547b1863e07040fb4175811202ac0ba87db0f61436e04680e70191436604880f3016d3c2e01e8f0a801f3cc403287d5109a04cc00783f4a1af155c28f50d5820604ba869c08b018143461968140a19f171441a87d89e4710847914e9382e6402a171c77305c63a4a866c0ef0179432e0ae8140a19303a406650c78f8e1f42862c6c10cf9430e047817aa18302540bd50bf8d661e1285ec81705f9215642a884e8f6f1edc3e450bb887211b285ccf310ac721c42b143538e720d4a85bc10d027942d61718714a16707341ee8610a1630b5445e50af8cd20de2856c34f21570b6c18a50a98e021e12853c38d117d427e39c909e8efb1a743be435386a61d82852c3591fad41fe83f83768cbb19743bc50a3848a09fa850c2450cf9427e1ac8760a13b1ccc815509b8f3e1de284ccf190cf9425e1c9817320e542562b7908ea10719942c14fc18e361a24841435d9fae15ac7e0835ca12705cc0bf50918e6a4222847c737211140f638d903ca11b13d42aa508b8e6642225afc2d916bd36e63438db8a1130d8c3b0508782b604ea842c1e50c193d0e39781f11f463d0c1905083872e1de2840c5fd0e5e22f27e0c0751f8141fe33485869e6f1ad479b4ba5887610e45d2507d84760e4479f507b9116232a83cc38d15512d7e16a8b5ea0ef19ec13f507585b20dca839ceb306e541c60b08140a0df41bc5bc838b173541be1cc839316bd2c965928399072a2cf2592cb7907362c92836c3830cf941ae2b4906989ea1472833c52b1cc941961f1851a9dcf0d2477382b2a0c70b7418a506186fa05f282fc15d027541760f2905b8d32184282cc23b06e9415e16e8714a0ab025c067505384a6155a828c0910169400e0ec827a9d43110480147dd8b42161a315c7350c5506ae3ee81aa8b633a8433885b0a09b1cec35f878a8c57))) (q (q (ReplayFast.packedGroup 6 0x1af492544ff8aa6154427f84029113175c7ba475391121d4a96cc1731da14b5e2ea8f1686ff0dfc33e48bba58a22ea96ac6390ddd4b4e34884d7252542860d18c408c4f1afc313469d8d3a4282968c03d00761842967c44109114b362fe86ad0876229a965c0110f913f968ca84be822f01347f28547022d4b268cd80baa58f107c85c5291a5220dda962c6670e0a3cf2961c18b18bd4b0639a8626a57f1a5c3064f118d0e1ad478852bd8d6a229a95dc04b009a18b295cc1f30ff31fe43ea52b78102080295ac1f111554ace0e182008e431a8c31887210c314ac6430883707bd4a762fe929ca55f111c2e485969f4f00a40158fa6a427132490952ad9dfe3e8a955c5fd0d5a229a954c4fd0e294a9e3a08fdea54b16243348374a547061446052a183063672332c5890cca22f294fc17316094a7639688bc9e030a2c7808618a537406c8b2479d8fde1e7294cc6bf0e7618a2940c43d25014a5e01d803704f145262e59148a52b00940148178a52710f424452918e0a229a858c72521614a3e3a08f9aa51b02a43458264a51734b464881971bc94a2634588a6a50f068c0d28de49b8b0c7c6e2528584920b741d18384a50710ec2c5528189aa130293fc70d0b3549f65858abd03e22a622b0c5fd0e5e07c42b0527b9b3a37740c28c86a4f310e42c4517ba33602da140d17b011e0a02939c0f1017949c63368677090549be9379271033649ca93bc63b0e6a18a2784c0251e1149d60328865099d49ce938818f1aed49c6676818919f949be6ea8d1b0306365209ec161027949b604e808f091149ae8a586570c1549a63428264a4cf18448a581e68cd710e433588a71e8a21f473b52658f42161a931c08f01754986164925f8d261bc292ec23f05b207c492dc3210516202440e5003848e400a92cd0d10282056c18a46c78b9e1b1a92bc2a90de54956226802c8a07140c22585929d6f139475b52538d76172426052518d26493e124827aa49b491c8835169847e1abc3b59168a4970914349867ca493109c200512b89fa44aa923c023004e05ea811c4390b3e408a922c7670d6608fc453882f10fa0de43838588a24b0aac11b912504c9235e40188d69edb139c7b6523585ae0e2488b5231845e48d28d0c5fd2341431611890c49e5b0564796400f8082003a836c77320d93bce2fe8ef29dbf10e476f5219882248c28e1c4172431209e10a88269dd3053c774425184a60942002c045000946060a791809fcf01347f34ebd88723af2885c1032385170e04585c2a1f3041488550e9846243e240fc72f103d425e21490e88b5f16cc2d74e3d8b46425a34dce3d0d35490e16c9116a47f1afc91f5233829a48ca7b0c0491ec144b61a7912c8237054408d519381ba464a8ccc0d92331465e06c9196a40b112c902517d81d645f28b1c69322c543b611890eca0931cd482448c581ca2312920c4a9201148be213922e894b109c25251fd888647f286bc12521ad0cbe0ad832ea3af08c48eb4203844a080a467c6ad119d43fe21990fea2531a3489450d182be434245cc14711713bde3b58ef6915300e44545195811a465288ac21f2229412e210904a9fbf108c7ef401f8cde007a775c4211dd548fe39d914ca4370b8490d50a38572428a91ec7331e4948ee32583e8a47316fc2c3512f85b60d3c8974f57845a3d5a40cc22703cd158645d8819064115762ae80610ac148de07980bca46b3d4432b52338a56040c0995159a2b2157a918c0450a56003e007800500021f5409947a9808205343d4518381d6032c8c18feca45f188c201522d8ce21302915c56f0aa148a636484bea44f03c48ff522581d640da911c6790cf61312910c0f308f21f6a90fc66d0cf209ea408c8110fc93aae1178eaa8137027404d867ca43b03e411786e905a1129630e84a5080546be07991aea4370b7c0164f6b8d7610f4348867c88cb1a1c21c859f08c93d860ae8f6a864b0b641928f611e7948662a683dea0af1dcc82b52178cd2198c42d889109321b4c30b4293852648560758ebaa42710dc232512d85b644b283dd03d05aa41ea908c70d0ec1483e2118402a41b2bec57785bb1609476e869810323b50a36354828ca417173c2e88ae2a4130b741ce8e90a3f747ec24145058a0a164a903c0e92029481601280290a0605e42cc520387160dca900c0ef23ff023c05a51fd8162092c04f51fb8d3e02d424051f98e1a1d728fbc14721cd47d6346860ca2070324063848f050a440a8cfc401233e10128f9c45d034a021c8f94e898d2e3a228f9c0d3015947c6135867ca3df12448e251ed838207ca8f5c47b016d47a61e7840d07bd479e21280828eb31d6408451e58846129c20051e3896a436a8f0c84d00c9477e25480ed0191477625380c8850710cc8ec427984f219cc14150d78042007400a802721ad476e74a812ea3b305ac87850c5a3ae43122a6c54d0abd475e0b6875b06d93e661fc8f9907c1080e3118202a3ab21d42af51d3884e10128e8d15503cd473e077847d016d47360af8884a39703bc05b48858a4a05022e1c0d9092a160406088850b85472606f845b0159471e04480aca367053c8d951c5881e0fd28e1c1491ea604c28e0c231010546fe27b8598a37b021c06980c0a37719248dcc68d0dd946de19b833f0e2946d62128400a36703fc8c051b1811a039c05b51af88ee) (ReplayFast.packedGroup 6 0x3a9c73d9011169605c42dc91609da31c94120878d149e2ab438c834705b213dc7688a851e7e1a4c4f3881525c53cfe46c8ea520ea3cfc0b886630b2a16e43c24ed18e4a1e345278aad1d4e1c641a382d924864d1c4168f45102e206c47282fd06461e1408c812b0b724d4c7ec49e7859209e490f89e6949f09047574a35848a09ea4f3c27b21b249821e4ceeb0aa9090651a82410f1a40345278ea7267e09043c6900d074a0f2454246619e8a239441887a109de16f43c286610b150f263c6900d144240343c68241149e3a9c26d83c90b723d1447287250f0a2c0c33088310f42279c0b983bf0b0e16742fd49e79e8a23943928241149e0f242dc87850cc2173411d88310f423a9c3c6900d070e15d42b892a702e6161c76885a109de27944f38ba91ea23f0a953c78d16050f263c6900d1442136c95385690bf20f249a1c68d1f614a9e41887a11d4e0e1c953859d0b662c0c0bfc17302fe4d0c5d452a789b60efc2fb4a4f8f1a4034392831d254e293c99fc38724860e9499f8a2c949f1e347a288e5149e20c43d08bc1269a16e43c286610d622d2c5de81730b0e16845d3933189c64cc29a6c78d1e8a23941d293550ad2293c9a5859d0b664d329aacb3b267a2cda527ca4f267a29729a6c78d175a131c1df85f8975b20bc4298bad177a2e9c21c80a90d1611aa5d6cf4511ca20bc429933d175a3a6e054868b1d354d2e2b484f50bea147428d81bb024a04ec2a892cb8aa61d047754bc19e8a23943c68bc517821e12953c78d201a0e1c9539243074a2a12953c78d201a0e945428f4511ca20b440d878d201a1c9416c92cb06464ce409585a909ee164c9a585690aa2154c95385f0a6974034576900d17754b2e806878d14420d147a288e5201a1c9496593398b721e143588aeca5970e942d4836f240a13dc80885950b2602743388677259615a428e812502f14b2e11d882f100213dc3b8900d070e1e043a4831d177627544eb87a3174e486c1548e850e2a1bc437681cd0e8e0c5c32181271ed92eee7a288e50e4a4cec57c4241848228d680688bb8f1a1e445884241a01a0dbc12086bb09b649841d542418f1a40341c3872505b24ce49a58bbb11be237440b881b105641d479f8243048228d41a3871905fa0c8c45d803101fe0104581817309e24b2c8fb4a3596e605cc51a4bbba6961e3480683870e4a4d3c1a387190cbe20b483a8b03267a05cc527465f8d260b2416c876b102e206c17e832306420bec08c812b03d2073432f93530b721e14350934d1695197e5e287850cbe1ac445e8bbd09de2eea9a9c4f50ad215442a9874126a33bac28f534f96da4cf45b9534b8d260b241c384f70b524d2c83a8f3f02e208d48d485991cf619dc22692610dda13a42f180b704fa181c28d534b8d260b243c6900d070e1c9416c882d1e8a205c40d88e5155a0d1c38c82fb064207340f4934b0b72171c3c291630d424d361228f27054e09f427191b0a69716a427b8693059240448d48593013a19ec33b827d2693498427480b6a673403499c53478f1a2f0635586b116962f0415f92f6a1d7070487581d2a68b16840b9934388724d0c3818588a68705cc11d876b08721a2c33587830b0d4d060b992798b4249e2332c1730cc92f36417889109b61a3425791291e4e18bc5e68fa3169d4cfe83a924302e62cea99ec6b10b7e1e1299dc6b10b821e123d1cb370f462e9a99cc36f0755458e7ec8b4b0f091e8e11d87a322c51d4e3a9882c96971acc5a54dd9a65a0ee23a9c62f0ab61d4a641cc831bb206146cc5337848a0a9a99ac6710cee1bb20d5c1ab10611b0e3a086c30c514cce03c807706d94cbe11d8a55265e2ea23d1c7a325194cc63488f26a65f1a2c0549163071e1e8c1324b4b8d622d2a996c245252e1a4c35e8f271f2a09ec7ed822b1ed94cae14a83cca653138c37947098bfa1c247d1532791223e8a992c2bf07714c8e593838b14594c8635286b115d14c7e1f78498a2670924899531d8e82154a98dc15b027d4b861ca823705564a3296bd2e125ad4c6611f838f01520aac79e87a324d141b62c8906ca62f08fc7a0469d8d921a72984c1731ded49fe448881b261122262eb844724fe222298ac30f07994c4e34986ec9e833d0479e507d872241f47a0cf410ef14bde35b92f6a623205c17d530f845a3b72986c07705a142f685e88d0a6070ad49815163871e490a841c229243e458a0dac1f1105a206c19041b391a2232c45e8877210501660d9805903694c2e8878142a6131c940f88fa30e9a0c8232ec82b0f3e197479e53078c624c1677b8f731f454bde34692f6a607091484253018ed608ec944c43725114bfe11282048e4307c439052fd857e3f0a948c38f04761a1494852fb811e472a8b0d1610f09495e26392569e4f0afc79352f9813605e297bc6390dd94bd635a843711414af621d92bca5e71a3430552f18d2609f292ac50324aa164a977c69304fd4bb679b88d2a2fb08848be51698bfa45a2975c0e901914ba686d82a6a5c319dc97052e7a46e49cc37852e58e7a1c52347c68f0ef54b8e0e682fa9e1f17f43568f0e860f0c1c38a52e189fa17542cd52df830634aa8a6c3ff0e821b048a652dd839a0c4a451c5fd0d5e07c445148bb8ed620ac45d4f9b8e863e6a7f2c4d71fca4b4a96dce9d1ffd093635e824c815f021c06980aea497)) (q (ReplayFast.packedGroup 6 0x10ec91c51398b4a1a1c81e4f7f8ee24aa21d4c3a90efd20ce38386ff10663dfa3d6c6ad07e617f43d68e7f1dfe215c89c88cea69b00ec01c83169e531ae4794534b8e0e16129a4d32710f9428e34990a2a68f1a4427184410b56120a9a2c39d07714cfe33d848293ab298c4ea8a2ea6771aec25d4b89971205fc5cd515d888e457299ccacf265f0ebc54c4e0f9c3633441448e0ea65b05f43ed824904fd4c8e11b8e7ea62316fc57552bd847e4af275ac5a307263ad2854c693243e1bc279ec7670d6210dc453882f11c242a479e48258fda2092788c5a51e214c2607c84ea8dcb1b9433e503f8b7a40fa981ca9905562a12977c6b90e663a3a971c6c509754b7625d92db884a101296ac4470bae164a968c7870e293d2616492ee9d1f1a3432491bb1fa63a3c3758f490ebd470621891c0a54f15cc84552878b421a2c0548ebca003168c9014f5589ee40023fbc7370ad63f4a3e9c4f51ea90a4611081c9052207fa006c7d30fee00328a8c087017d09be1379150a4db050409d8737221d494e2d491a90be6492e0b18ec8a4873c4c7d150bb90fa214c85d42538176498c1298384a4370084902c0770251480e27785bb1ffd42ee2d090baa32304642905163949e00043d550838b7636e2835c69120d50b161629082a1d7082c875424d8ee609328b0c197250d457626d925296931a345a45149874a4c0a881c729267543b621990eca0f71c6c83d50b38422440a7e3c03323213e161af8f84946b0ad451a4f739f8e37dc68481a518c11c865dd8f730e4106d616c81b5177516b62d6877b215f172c33686712133446c38685929e2f173c78b5085a1021eb2313c73b0c4d41f636a8c02a0d7138c3784fa9888245242d586b909c61a4493684890de249848a7466790f6220445e8f450cce0dda7c2c22b06353cfe344907c9e43172c7504bc180fe2f02768c4e31d0b1ae49304dd9844e0f325e6c68720151a5634a92d0916b0b241d2905d03ca421490f88b5049646bc9304bc180ee13aa5ddc2d906e12eb62e791268b1720ac43c858a96e71a4c35e915c96d31aec25f4b358d062cd25a5c6b125112d2635b92d496371aec84c4a4f829a3e12266c4cd093108d628d851d07ce08d24f3c1732405162e857858a93ab1adc93045af8b5e40424e4c6931f6122ee988882c8fbb42cc74247a38ed608ec34288a68d3b1db434e479d885614823c1c4290a35197e3ce81d084834cf42df92da846b049c041417f949e22ec527878d144205fc527878d071e272411a817f07160e3c527878d04821c9418e865f09c61a442d98f2716961e0c46e882b0f460b2493086f30cee487c30384828f472cec9848b1a8f074d3c3c285b926962f1232fc23502fe0e2c1c78a4f0f1a090439282d90cbe1e0c46e88790f461a4c4f387dd02e60de477b866913aa275e2df8aec93ab0b242c5858709da13bc2ce85a116d22ea45a48569265a049c28e47dd83ca2dca3d1cb3716762cd421d85bf02e61f723c1cb03267a2bb232fc23502fe0e2c1c78a4f0f1a09043928f4511ca275c9a742358b5208d422084e30d223c8211ac4f70b5205fc1c78a4f0f1a09043c0872505b20dbc18e865f11ba20ac54282c90d261e8c2cc817106f208d413f87db00ee376232fcea70ee2197c2dc85c70f0a458c3588b370f46492a32fcea709ee16a42c987a326462cdc9a5933b167105fe527878d14421e041b7831d02fe138c3488f27077105fe120878d149e197c971817f0e4a0c743c186bb09b649845428a4f0cbe1e3497188310f4227549a28ade93ab293c32f92a68f071e344188f4517821e84472856913aa16743c189d7a6aa1a4c0f289e68f073d1447288310f4220bc5d684c70f0616e43c28adf0d624d145de478384ae17e48668adf01524d146498be7177a1e0c98049d58ad213d49a5851d0b72049c3c28adf0d622d2c5de82bf265a4d149aa465f949e1e3439282d91d4e197c89584e30d2239ec793817106e63a1c8b1465f89ee16a4527878d04821c9432f89d511ba20ac83a81710b321e8c54249d59d4e16a43b88a850f463ea492591628f471a4c164867b0cee11349a4827e8cbf3a9c27b85a9149e1e3439292431e8a239432f86712672164a32fd2431e8a23947538a4f0f1a1c9499c924304761c942d484f71e7e1ffc1b792051d4e05fc527878d04820c742c9934b0cee1e8c154865f17760d841af89d513ae3db437847a3a4863d1447282570f464cec997465f9d4e13dc2d4831d0b264d2c2268bbb174e27544eb8e8524364b720bfca4f0f1a05fc51042fb8d26279a0bfc17f0f1a293c7688aad068e1c6497182d9105a205c17d81cd1d1105fe392878d149e2ab41a387191da24b8c835859d02fe197c4e4c6bb09b64984542417f85b21c941a3878d149e1c64971882d10360c8c095881705fa046441887a10e9245845e684db268a05fc4e489c70ad21734257864b0d1a44a42fc8fb1037648c2835c2410f1a293c3928aad068e3b4438c92e320d6197c35d84db24c22cec59a81730cc2168459c8e370ad20f0c2fd52e3a0ea05cc581465f905a3d14472865f26a941ae38c8347149e1e3439282d9248620b4418881710361e8417e8323023204ac8b08bcd02e64d14330906b175145867a288e5268e2f043c285b926a53b468b085a91da14586527878d0e4a0b6427186911e4e) (ReplayFast.packedGroup 6 0xe7474b41b38302005c18e872b0ece23440d990810b7e16f448088ff13a6278c8a689f49203060400b89d113be45344f948ff807a3e4247ac9c111e300ec01e86970c210ffe01d803d20b506064788d5b007a00e48c283b312a220a47c48edb1aea16cc2ce84ed0e263e3c0c089a913ca265c4f789c705aa10e42de858311023d1447a896d07fe0e7c4f389b491eb356c7c78fa5132d06066ad8573007a00e47c487131f1e48446ba88f1007200dc00a8013075e0eec1e1818111ea27f47d58d01007200dc95148f587363eda478cd5b007a00e48c283b312a21d9c038806f00e601d447a88ff105215cc7c48edb1aea16cc2ce84ed0e261c34485890111f63e3c3ae878f087216f447889070b060b5438d863f10f642044814fbb8ae6427a7dbc38707fe255c4ad4edb8b6a20a26b4c7350c7e1d726adc69512a235a46a88d5a9daf00e401e8e0189ea15a428f4d75807200f427b85a90a4135b627b85a90b3135a634a895113fe35449b24d658b7a36e26adc7910f1a27da6aac5b31f6d354601d803d1a471a343084951876e254265dc25d1c012fc66828c5d031635fa4fec039006e3eea4f0c6872045270e3898520936300e401e89998e1a14824c2c7130a3d16168ad858492cf341c9618d808ddf1a34377495d985e34040c28cf092130554691420185a608022acc4030ab11bbe3c989fa8c4b02a448644b78e8a0b6c7bf43ff856a4a5a14ec79314050a3e16d834f2699080616b899883fb24c42e0892c81cf039c34b80e70d1a00fc65d8d6903fa35b4076939c83fb07f46ba8ed7051d07f610081fd187e45f4073803f1976010c6aa82250c0618146b28d5108b6257412d8d5b01d60b42147c20103fa30fc4b389c301522422100c69901cd07f60738699007e465465d40e7807e32ec0218d55054600fc65d84b701da35b40738c3f01d6356c03c80431aaa35a40fe81ff040a44540e486250c46354413e8d750dde096c76b896683fb00fc65d84b700f201ec0218d551ad22fc4147829d03fa080476d8099019d0a3e01f8cbb096e03ac0218d5501da35b403c8d690cf2072410086231aea1bbc76b8985075a0ed482a89b113fa0ffc147872913c112de6b4803f19762fc40218d5522fa460c25b8eba9daf3b5c36b8d5aa307032c0128023012e026476d92b7080545f601f8cbb00860a8c6aa4ed78d9600fc65d80431aaa35a45f880eb04420a5c168939f22fa3b5c0218d55007e32ec14b8bf11ad24e7c3129183094e1b4c6b6539f8d96010c6aa803f19760a5c11080eb05a235a434f86d31ada4e7621184a709d545f614b829d22fa18948c142b18dae107415848f380f201f447980b4a7373dd48268406a733142c38a53978e7e3fd272cc26920a11c2639787089cab395472d84931cb1395624b84951ca94e562949386a38714ac8e151878382017402d87fb0fde221c0fb9187068e18da9c9c3cf07e94e4695c812e80b3060c87d87c70fc201628e3c14f03711ede06d90fb0f6e471a774c1011dd14e3e2078f30a71b0a6406351c7830a471a9c5c2311e153d7620d84cf1eba157a9c4c285017d4e1e0818a4e9dbb08c476e53858e9a2c3a9c1c74b161d1f063fd87c0977b0e443bc4ba7829a14ac3d54ba3977a2e9c2d18ba2977b16842d28bbca16f057485b53818f1a2c028a9c86f22a5489623c9236971b0a6491241af81c206ba108c04304221e92410c82106912e2e5c68793171526669a68998a6ff1e4c589529fa53e288a9bec347161d4dee0c4818321794de65d08b7f16ca0e4c51b4ba1a6f20e641c58ba0a6f329b41c68a42a4bb1cbc357925ca2cf40942d99166a6ef469405a5375844a08029b9c4310dd94dc61d283cca6df086407082b2a6db1cb430c536b8ce619e4376536994d61e4c536536796fe1e4c5be53658f1a1e3c5874f59885e3d620fec02b03fa100a916c66d24594d8e4858395132d42f685e8778a6c31ccc88d46558ca61954041535f82fa05e427b802324a9337e7348cdf09263992330c4470cc14c8e362843d09894aee35f873b25754b0639491ab89de0902764c425085e12ea642c63f258131c63449322919300ec8d5432b98e23214195849f844607fa0bbcacb02ee2c441d0c3a1119105de24f935d15962c4c2dc81770e6e3b220bbc93f127a13f482b8176893f4d745898ea704a32bd42e08ae882ef13dc92985a91eaa15a40bb82510ce2127c28e527789aa1202929c5a923511eee3dd80c09d931e34587449f8ad244ac3b887b31d92494c2a88077093d3cce34f8f329e2b49dc34c863b1e294d761d88aca88c719dc7aa445788c6115c4534ee3816e02f4349919a893f108c77184eb093e19f28f3c31f03ed421e0829086a0b301348f341ab871e02a40d590589f7308647dc5059871e4162145c6af05150e9e1d38eaea6b70e8475753598d120e6c3bc46618d8a13122c5c5bd09de19842c5837911ba198e3318784a6af232c43b9278a50713bc941459b89ee166a9aac2d70e363d0277cc72d1df13e7e3938784836b1cbc0da465b880218b2237c7030dee1bf4382865888cf11bc32d846697770e44344823b106223542d181730ef21bec1bb43d78c5a18a41eb924885172eec0f88f9f051522ee16b90a7071a1c6c45d535384620db29a7d11503fe088c18952a983160c021f2c3e50a413be63568ef8a473)))) (q (q (ReplayFast.packedGroup 6 0x9cc8cd428d811e16340bd420189ea3ef20f7c07b00f2195a0f5c7230d4e0fcc31881b38c2e223c24c41818b822bc2062c155036d02b621b86a70931027e296861a80eb035c06e8c2280e70b8418c4071829a04c2037c24f018a027a01ec68d0c92183201dc01300923e1a01bc18b0235006652385a31755005e32086ea802b00d422d84152075004e14e8071030201bc01b8017007600f4039801312f60a3c30888f10c1e417434681ff133626b44ad82d1135e0aac4fe89b30c7623e456480a903e231b2009c071007a417401d803d0c22279c009868d12ca00543c98968802b01c4147895905b200ec01e860f0c5e0a744f387650302254431d89608027004c038828f002a060400b8019007600f403980750c1e1a3432b923f209a3b5c01cc5d1080100564f381b30dde280a009c32b00e206cc1b1801304022434478868d139a4c644fd40138e6601c44f3839105f20cac14e8039002a004c01d83631f1e0c6c3af82d302f20ef41df8371105e200440483ff00e23e2c4f38391065608fc1778039006e115447f88f511560aac0f581ef051a099413081d301a6021c3f587b5015a274c4f1899288ab23c44cf43ff8656279c1c880711f1e0b4c1b8882f112218bc3998f8b07fe17f43578fa326023fd44d143ff865623fc31d89f32632240a195c9e700e2060401d803d0c221a344c1879313890be601d803d0cfe184214ec90100e31a544a4829d00e20ec44f782f90f2626ca17cc9ef05f201c4230829d08aa24642438793121627d217cc07113de060434a82f91311032e38d83fe80e3246423082d5053a0ec4065869500e220a42d485b3137a0cac4e389ad137623ec2dd8e3c890f0e34853828b105e1b549934461853a0ec41da89ef12321a540c089a912ee266c38d868105ae0e3411f8f410f26167441489a687ff0e3498b40cb81960cae22a892a819701bc03a8d5108aa1144275829d0d2a060401b8019007601cc0658989130613241ff82d112aa1e4c4c38071121610044bf898107e6326c705825b1c490be63c9898681970ffc48782f900de35440c0807307fe0b4403a845508a213ac14e80130196006401e8237209a100c4cb832b08c2126c71484971c49118601b803b1842332412d8ccc86571a2c21b89191aa21a54264845913ee27cc3b2871b072e3c3c3bc42f987fe0be414e89191aa21a5426489f712ca1c6c1cb85cf0b96277c84189ec85f316e40378d51030201cc1ff82d10d6a10dc03a845508a213ac48c803b007a121c195890f046e126c6038dfd180a4a244698e2104be00ec03780751aa2115422884eb1bfa246401c8d1905f230146038695007a118422f8e7f115e1de44e889f689373544155893c8657060401c8037002e00ec6188c6718f60bd4144832a890f01bc6a8818100e60ffc16886b5086e01d422a845109d6004c06589190d2a00e401b803b007a335c6108cc9196a121c666849b08c2096c17b82f910ae426c4b64487806e00f466b845f18410a760d98d5113f611544ed8487119621dc34a81b3140e00e401e86250b3a16a44f8920313d2461414e46258d2a06cc4018a06890f06cc6a889fb0d2a281c48c8625090d200e414829c890f1a540d98a070d0240f448644559232354434a81b31362281c4fd848712e211547e086258f2616744148a0288ab06cc4d889191aa227ec0c0898d090e25c41558455136e08fc34a8a07071a00ec469880124d23a243124487936206cc4868181131a11544db823f0d2a281c48c838d090e273440188cb10ee3a9473b8ea713e1200e34a81b3140e44e44864487806e00f426a843d134911560d98d51136227ec22a81b30302263415482ab120e25c222ac1b3136200dc01e8455139a135421e8697090d11560d98d51136227ec48c84550d2a06cc5038181131a0e7c4b8890d11ae44e222ac1b313621a545038d5113f61e4c50186810eca06044c686a9123200dc01e8803120e25c41cb82371806385c63b845508be22844658fc0936306044d889fd223a261a4d8c9fd13de246434a89b1223a27fa4d8d11d0d021c6c1d889b305ae0e3411f8f411fea16744d84907806e00ec48349fd8d2a25243c989ef9aa224f24f3c695129101c63998ff500ea0064485840300e200541da85cf0ade4512485c181002e006403a83b5121648fa4f2c4ef0b11189631289cc93c7065c0c18c42851708fc14549d3807200dc7da49b583e23be24cbce5519ae33642488cd48cd71da4335490ba09a173c200445391c2440a0d9c1b30d2a114c6a889f6916f08fc96c4453836606043c8845313123b6c4c344538d2a06cc229879113fe200e01c803d1f1215cc1e0921088a706cc22988f1138d114e0d989b508a60ffc4b644538366242c4cb86830d4a1d9c01b803b007a0aac9b192e10152200c5f28c79224a22dc22989d18db618bc30749b583661e444ff8039007624047c78363136a0b4c485831b074a4c644b649a58d3e121a4c9c18519d9255e22e8e2083671e3c0d948d791ae4b82483c39f04f106ce01c803d134a35444e889930e361e349b289571f1220a416a8d75120e13b42ce89ed036644e24e8cd511f1a4d924e2c181007200f44c3857322223e224e0c6b7190926964d289c126ca16cc41449a5807a3e443c68d551389255e7dd89a492a300e401d83871f7e255a480c0390076) (q (ReplayFast.packedGroup 6 0xb21e5c1bd03760f2c32a85790bde1bd21e5c1bd0376273432a84e70795250606780cd004601e40ff422383fe088c112875e927708ac11883168583137c16080c30dde1bc2499c41707c10ade06182b7266d1e763ce851c82eb064c0ba42df801a0c4c16f81fe84d703cc135892fa33647aa494c0412466104480d42eb8db2039426942b185d627ba006c2db0625002610d82b0800f083400687bd017e001c0049390923f040c2948130864710e42d0858282571cac39b856b1fae13d47cb83450c5e0c8c0958ef28f5f1cd431d875e8b0b08dc3d7437985b205cc1bc437382e6238c41883730e0e161248bc70706e5198e3558f9e8b0b16141ba87010cc5244e10f92b28fbb466c05c41fb83f6190c7cd43a3935e1bc20f2c3a303c918863108eb888cf02a442988010fba119a47ec68d0de123b6094802703cd0f6e2ab83da8c2b3274639861519590a0632486ea83cb079474582490d320a0494248eb8e661d82474c0f309d52056047817888d32f042f942679e0a1de2131d00d128e25041338263213a253a131c46904c51ffe2e5846326c111a64a7864f0c5e24dc351911d08d21ffc4748573076e25f4399908b0ec20d141ac881491d3172c39983b70eca15cc845876106b224bc48f89131266245c39683f303e213bc38d82d523411ffe31786810ae60ec41da8733076e422c3b08345078617d42ce87ff123e13fc48b4815934213fc4c847ff806225d44b989790e360b541c690bc89ff0b547a144698e6644743b7846884c724dc2fe8263213a192449d44698ade0ed42e784ff1f9649b2131c765005e00cc01a88ed13f2192434689b108da3e54445896f13b2262c4e58689046e10dc97a87ff109e098c92b846884cf099c4a08971125211b43c78ea713d5099e4a0897104ce16e449482ff08da16f447542ff8ade1cdc3ae87610c9e19441ac836b05fe013440a899a85ff1cdc2b78fac84cf24dc4a089710d561c9c17f88e904ce26e4445878f139d222e3249329247626bc2bd89fa84cf23a401780330d0e1e3c4e786490d1a26c47ca895f12fa08dc3c288e11002099c1cd88fc85ff250449b857308da3a9c80c82ff11163e5c475c78f13b9222e2368ea720320bfc327878f13ba23ac2e68fd706e220564e2902e85ff0bfc3c789ea88db192425742ff89de0bfc34390071de211b217fd09f0e4e1d942fe899d1406263c38d82d5111620543c782ff0c9226fa501c3630ec619245014b4b86e23f5a17fc033006215cc8078763068a0d8c4c7871b05fd25c649b894116962eac3178971119d2eae3c78bab12752ef638d8d64975725047c9893716961a347ca891312ee247a5a5c92f0ade1cdc7e9878f12752c6e46c933c88db00bc01a84390b3e11b2503c7391ec50bfe16a82fe93d30dac1b489c513d217ea501c78f137d27fe777920293fb172c80849b1859200f432481e10de626c44f389fb86d61d8a4fbc6bb24c1216639683f30d5a16ec21d84ef10b21262009c0131eb11956009865493eb004c82c49f380264d7a4f8c01325dd1bd600986f4846b004c11a49ef80262c6a4f6c01324a9045e009811693d3004c75b49e780263db24efc0131ec1276e0098f5693a7004c91849d180263aaa4e6c013228d271e0099052857b004c15e49c5802640b24dec0131ff926ee0098fce86b7004c1ad49b780263da24d9c0131edd22ce00988b29363004c73e49af80263d424d6c0131cf126a60098f18934f004c786443f802610fa2abc0130aad26960098dc69347004c765499f80263b324cdc0131d8500b6009802c8107004c04149978b8248324abc99712ae389c22d8e2292af117c4ab499798fa31ec22c8c78932716942d08b3a931b1c3c3b0498987860f144c4497783e225da4c4c9890c921bca4c4c5ef1305261e12e825918cd260e3248762930309fc125824902f125fe04e844e92f71dbc97249779df225c6783910292db1c34388930a92d3004c2178f4692cb053429584931eb9258685b895b89ea43e24acc1731d69122e022848a8cff19fc88a40cb85ae032a4aac38d26a925463b28c708b171ca42c5494982aa06e249ec729207d24ae3b492bc91af1aec46b40ad899202b248cc68917790f5e33b83d690671acc419490f81da4772486c40d272501be224806e921703ac9c64907841647b2330c5d70cc1240e0699150809313d402440e78082039a480c16502ce1d8a47fc2c9073e494247dc76b252123e63b2907a91eb104c85948f184263f1a04dc09b1d8d235e21e8fe4899b1a9c26648af8ece2d2a455c719216122860a69218911f1a0c9094857802610cc1178f6e84df0c4413748298432457a401c271244d122e071938e8017051c07f852f001645aa180c39b072e28da0edc69907da3a240e681db0602464400983ed09f6155c21f80b109151fae17393988f7f13d42b5851c8ddf19b433884be8d2b116c6f44049809a01242b587370aa919fe00986bd1d721cd47474625897212c433e461b8306046a24dc53b20e111860ab8189036111560af918d21c204ec0a0854b221d0be616d82f887ff190c7d743f5811a472a1b8c0131d590cae00991c085f31d1489f4019803229a45ea85a11769006600c85a50b3e296a005c7bf107a030400583f485c30f3c20683e085a700bc06f87a6853b105401a80e302aa1e92147d237016e) (ReplayFast.packedGroup 6 0x36466e98d329a8b1b4c7164d3b9c4e1b5473541c78456071a62dd26f18b61b6469d4c5b8db2316a69dcdd31b22340a42acce51a8a278c42a8dc51a75259e68e86d71a2925764ae89669a6736c469981831bdd37c65058a111442032c5064dd3833606246794d4593c6307c6a291db1aed34d64bc8dd71a32060c36a8d348c8f191c0414d9191863ad26a3cd470daa49ba68ccd911a32060c6e94dd79be2375a0d0c19b034206246784c77a0ae33320d4cc770352068476141a998aa06a46ea4c779c36373c0cf8c7698573a3c7108c2b033a345a747cdcf18aa068c67e4e5189ee4b52656ccad03223942714c14b000d38860cb819918ed094e16e825299f733ec7478c91030a369a68dc1950352310267dc187034238a263ccadf0b462b5a628c31b062a181c4e144bf897e31e40cf819b185530e661c8c5119f5278e75689e3030a30aa628c19718a132de50a84c91425316e62d8c49186206146794c498306065c6244c5b9afa316c0c58e20935326a465b4c7998fa065c68d443f887e31e417b4ec3833a31f275bc18d1b013ad60c78d7c9cf3041498d4007863e001a6aac6c51d9239e26a4c0450082352263ac1611aa925764618cf7030a30d21b6c16d06d92306460895d18ea42846754ead93c633b2755cc45032e33ba61cc183030a30e2747c19f0312311a184c30927313a2e34c926a86130c246664e7d9e462662719c22f11f538a60ce8c4c9c2f317c0c88d80897f375425f8cfc9bf3145c6f3861084e709a4139867c9bcf059c08490e32731325600d817898c7318c6f38c95034232b26f3c19d033e3942631cc631bce06a46fc4631943618c450f4e07a3f602da69ccd290306368a698ce071a6206640d08d389a6339440cd8d309c0f379c68581a71bf1380e338907687cb155c1f24dfd9c0e37f47018c270352341a703ce07033a06640d08c349c0f4a2c0cd819f185d380e0d3916118bd37f662c91611a01351e6a38d859b0a36f40c18d389b0b066c0c48cfa9a8f385c6c2818f1bf133966728d4698f731ec6abcd0b18c6062c6c24d21884a101a686c18b18b533360b38e4098f7230c69c8c238336067c61c49a9832e066c61144bf834a31521f2c3e500590f664d484be84eb09d48f8425f87b23e9a0bacd571c4e38646c88e2918f637f4666825f02e90f6e53a838d15090bde1ed802c85e70bcc17b8d2905ea381a179c2f705e60bc46864b358d021a1459a42f79c06348417b8e3299970114021803f199539de2198f2e9987330c73b4d479a8e338c0a58cfe9cf310149714cc381c2330a73bccc301ca037462d4c29806200cc0178c289cab12f42128e229c4b19cc99f4d6583de1cec35f8d650c59388e3628445898212f422284049c2f385c6814ce5829e33926e0c213043237026c6c22f1b19388668185151bdd385e67e86d71a15385602582210105382e01f8cb89aa308746a84909980a2422704c0872331351e0a8814f028e351a702c41507c123ee02388fa9bff077c1af831a999b034c06f8ccc990332043698c7a9987330c06d80e318f5330e62a80df1ba5169e2d38cc301be036460e4cc398b6034c66145a781b6038c06a8c208b0316042d34ce582aa05246724dd79ba61b4c6eb4d1d9a3a1b4c68c4dc793421e126d9c42d07aa18ec2014d9792763afc32b4d4b829e352a127c24f1fda0a9a6c6c6572576020a6bac04d0842020a6b2d04b0802356e1ec8520974f01045d34d4b82a6051c6a54ce98292055c6744d55821a04fa6a8c41f22dd05d6081817499471b646514d158db234d266cc8b9218e47da66bcc5d032235fa66accd51c2a084c7024cd5842a08646ff429583860a52664cdcb041e377265ed273016a1a5c8cd45458a8a25b2261c4c307f532ee14b822103fd32d650f80a9150523064ae819d118132c61a381f1064131d60c68191184d25767d5895c937f2ac44df8a0e800f0a240034c1f983e32c40c58cbc8017103c248800a90ab31d468a818b1b1902b642a80ac990b0d8c7b14c7987c600b2434c6ad10d131c62779029240531b62b78f9c98d71d0c88c4c678bea17c40b4c16901ee0caa632c67b0cf2172c84c4c07829a14ac2b24013808e004a14cc2991e9d07160e281e6980b054c0ab815919fd2f9601080c697ab107c0ab87aa92b7256c1974bab88ee03cc2148163246e45b40f0808288fb11f43ed4b8182ae3dda501c4152562133a4fdc0ed008e05b419549f981f21ba421884ea93df4df455c49eb80fa4c324eec4c9250d162e0b9858a8f5b485c3d649d9815231a4633845918c90bb67f382ed0809273e57f89cb82e62b2a4dfc173156d26e694f8ad09363009c09449a18e561c9c3948b8086e710e41b9499d8836159a47dc0eb010522064408cab186e063c6274881910236ec0d28cf89103062c0c98d3685ff173417f46cd90fa220442988011e8a11ac94686cd11f5264602582250105261e16a870890530554414437382e60e2c932837292eb261c4ba498f89ba1364041498b9c12262c12c825f18fd262e65d8c6a92fb01ec04082d08fa71cdc3e9497992f21b6436a8db292f336443698d9692eb381c12d8c8c92e71b5471449718d4a19ae1c7866a86431cac190496f8e660eec3b04255804a00ac12a42ed805200ac176466b84761a2c335495f85423f8433e494f89c64072226c44b089a))) (q (q (ReplayFast.packedGroup 6 0x1c28a855b209a16c408383b10b8732544f945b1990234ec8d485b08b6f10cc0f786568b6325e40c98cb68353318c36a81a88a0b10cc935447199ba397a119c3630799024623882ab0465001e00385b301210bce2198f7a800f001c17980f122da02f4147c5750ae226f2048c00705e603c41f2904d0b623dd4282800705e603c43b783e50b621b14048828f0bed16c6369809107ca1b2c68682f28b5b43bc2e145058a0a11dc4cc45059cfa39c2119c233151911c653d8a7f14f2216453e42f3800e0f94826876f05e611c487785e91ca911c617985b305e616c400380910ae60bcc36585e907ca41342ad8471017a144c28289670b59141673b905a88e31b2c17985e90ae602441f2904d0ab607bc2d48967196d0bce1f2904d184210bc1798e7d27350bce610842f07ca001c048877b209a0edc8b982f30d8a18c2179cc21085e0f9400380910ef61b2c275847105e60ec428242f38d9630841f280070ae602443bd842f09d641346e883b722e616dc68e8dd324de1b546c282f2984302446114631a646170e75880b68a0b023c0be850502f102461e28091000e0f942f585c3011e0ec40be8179088214122e1c6cb10aa0f9482680911ba217bc2f58d3b076e1124690800722e61e044bc87210b86286c50b8a150c620fcc730409187ca413442a800701de1b2c05b90cd0122308473b8699077e09ea610c00701de1f6c1f280b7012617ac2cb904d076e11242f7855b0e4232da42ac3c31fe5002e06c800a8ef703cc2fb47219a2a34ec0c78978800f001c369c6cb0ae60f9482684979ba2403a119ca9115262164547400798b60f941db904d0ede001c7ba86c50e1e1cfc1d8844904660f041de83150da62e340759215018e2304338802525b612ec2f484968da70f940038f750e1e08cc1de83c1062a41341db844907621cfc72a85e91bfa125e3bf8c2484670f9482683b7000e11241d88f750e7e1b143b786d30bd2137424b8c7b018e40dc1194609943e286c5058a0f0e422842119c023040e10bc2ba8999234a180c304900d187608cc1af8c24892f0f948268573076e001c22486d3085e1b143658f750e1a17a496a83b10e1e266479184c5244619c43bd88551cee43b46cb827d092d21563bd817d1876374a369c3e5209a15cc1db800708920ec47ba870d0e1e1b1472a85f7076e41343b786cb0b5216d42b8817d0da607bc8768d971d761a6424bc3ab0799112636285ef1caa03a4063802508924b72003c573000e21543658ccf07ca0a648268d210ab616d42b885751b1a16b468e8ca3137a13246a380a91942308424b8c9a90ab21543658007199e308e1f285f690ab0f1400345ad996e16b46e9465789d617da179cdfb198e125c6f6400787ca413469083b70ae6156c36582f3000e10cc32b81ef21da089406684eb076217dc2d4817d10aa32da003c2f3000e17a436985b1876216a40be400785e60f948268d21076e15cc2ad86cb07620ed42fb842f09d6402403c80d1040a001c2d8817d187632da003cdd31ee637f425f83bb1a3a1b540038ce1092e399a003cce51846001c0d28d0a85e70f9482685730ab61b2c2f785eb1a6239dc8769039077e31446518d331a3a13241794d31876e41346408d151a7606941d883c3076a0efc7578d3102fa3d5433b878b0e1e0c546124d319a2a320469d81a524a632da686c5f7199f15c49844c7b92be3aea369cd311a2a375c6618ee912f1170e36986d91c5e170c6674c538d021a0c5244c3ba4de1b5463d485598621b6442a400798ae307461d800718a5337624b8cdc985b3aac0c281831859312638d8986986330c46798c491af930c66868c49030a30c2686cd0d1a05387e34f8ecf02f934c66988dd69a8f2a0c3c98a8487cb0ec47f583e49a6332040cb8d14999b1b4c36c8e1e87cb1b2c1f285e50bc6177469881670f0e15cc807843307da12046a3876f0a161c546668309060a0f326e8c4330cae08ac7444d318ae637442ee85e30bca34c41f24d91834e06840c78d7a9a672aac3c98aac9a631b2c2db85750ae234cc1de8d471a62374a699cd911ba534c669986d31a6137462ee85e307ca0fb42404d358f26287a68cc1c903fd307e5568a7107222a724f1c9e31f69259e6eb89791a6a060c4b348559986346460f885513c6124c6e84e278d461aa45494c25941a28445078a211416121c50d48c3918625740c4819f1849311e0d281a7188d38860c5818f031a324270bc3630625384e1078e129b1b25143c9894c9a8f03c46c643e58bba0f943bf85731ba615c42ba85e50ba2172c2b983e50efe351c70b8e1b98f2359270bd16d137a49ca6a3c5e307ca1dbc1e68e170f0e0ed48eb8d1d194613246a38d3298f331e42d28c790b422c0a6c8d26f0db234ce6c88d329c2f375c4bc81891a75359667d8e171bc9351e18293989a3b2bb43c98aea87cb0f943b78d469947347456e4c8199021b546514d478f0e0c221f2c5dd07c934763c98ade87cb0ef41f24c5b876a41c21f2d0390ae61b2c2e585d10bca178c2b883b70f120ed462d8dd307ca02f405d8d4700f2008c0ff8d6487cb45b43b7827704da19f48cd8fe3089e00ac1f24c5b98b6374a68acd1d0daa34526e9ca1f0f26288265bca15196e286450b88591435371638d8db89a8b1b644ab4d3b9a8a34ea6c8cd911d6a340a6a2c6d91a89) (ReplayFast.packedGroup 6 0x44e2204cf4d08112d5e2fe92ec8f5b2ec43c88bb48dff0fcc3d646fd846e10ec3b486fd0dfe1c0c740933c8dfb10ec3b48fff048221f437e8f3696470e641cd8b2296a7138c3488488968748743b14b3796fe0e545a14b2796da0e5459b492b96e20e5459c46cd8e2e2df438d8be08d0b1a1411d81731ae6168421c80a90d9919ae21c866b071e14c2391c38b0e45247e0b984390b4214c492247238e46360a298c6f70a611ef68198322818b1f7c06247a985b60c5a382cb5b16a61e445ab46cf87160e3c5934667874a26f411945899e964d02299c575135d14c638186fd0e0a199c2c444cd8e6a40aa1ffc083135e0ffa265c3930b4a11ba24ecea520e9090e7698406817f0fcc356872d0bfa13bc2dd843b1af621f443d885b1122219c24e8499099a233c29885330d9e132c31987a91256247c3de8243017d245e43b8ea5122d37960c78d2e9baf0de47a58d7b8b7635ea332c8cb10ee23443b284ef0b4619926c1c4ef02e616ec6c18d7a9ba30e2c3ed4dcda6ce1a0481e4bd797a61e4c5eb4d678e6a3212293c5290a4e359a48bc917254931c627787230b760fcc7ff8c7110fa22443a588ce9b831cc447c4dbf9d3a198a6cbc4ef1b2717f447c41e78e36278201ec649007a079c3b144f989f241926c8c41f1ebd36161f981b29b070b5c38c86678ed6199a6bdc173250535ce2779340903320648fa4c2d88320f822cdcc2d0b35356e38b8db888df11bc7884bcd8e2e2f3264fd2ab105d31de6f78db1030a327a60ec77318ed22fe35e82b924bd1f6e60e88be8b3733fc62b818b1af1072e0e5822284e303c41389376812740443ed80b70126166a6a8c2d91c79351e06b8e28897b1aec25e8d331d921bd26a2ce530e9a38e2699c6710cee1baa698c70f0ebd344e38f8e989a1b4b6c7918d5a893f127c9954d0b92ba352c6824d0985924c4a683d1192615079e11481e699f319343258082983f268c8cf43db87b6307a675c42d132133a625c829299cb243c01291e499a7387466982891c2133863ab8714866f043c19b814299bb312c6d2825d1b250f6e1ed8389072e2b3a016c55720ca00b2667c2491e91331e47f82c90c0e1bca650c1070b8531666508d72974331640c98d7a96cb03cc91b905108f52d265a48f2294731ca43958a38945f29b41808a2e94832e845b2839316fd28c68378a3114ca0e345204cb789ee1472657c0f30fb524de11380828c2b00bc30a8936994305646a84c9ba1121c3c7484c99974228da64ac35706aa020a58ec39b16392e1e33982a696a32b245c38ef716a131466288b1498ff08ec79e436586ce0d92631c2470059135e26b8f6b25a619e4134925e98b703cc3ee469593c61a5410c8c2c98a32b3c0bf8abc97fb2ff40c28be8989f30dc28a85ac887f02c421f49a993523312623cc731a26065c6e54631a6de03843184c37986e3424630818b1b0530de6238cf9030a30da623c1970306313a620c40f082a395a61dc0e101b631fa613cc271baa037462f4c2781c2036c63e4c25886610bc37944858d22121225ec047009a12f2611c6710cee1bc2242c4850de10d961b28082984310e44ac4c1d9d0e42fa351c6a50d462c32603ce95120529e61e7840d07f127ce42283f8937f10f47ee499786f60ee24bcc10322c925ce24789969213053c484491f8ed24b323d8c411180d19fe0ab891e85831af4160404b809619fa0c0c5bf0301082e10587b092cf0e946ff495d829e33a2476c14d22c5045e013811691871c6c9bd41b38d5a06ca00ac0df00290026072800890b31c6c85e4811a16a49b23bdcc1d034a32ba369ce2f12e639b234ec45f1cd232ac22d8e5c8d2b37046df82151b99195e86d91732362465421e869c8c7b18f47914631902206da304d1b11e664652282c5051b61117e22f8c9908b2328222fc45d08be396a2dbc14f023916c60f091048b5b16b42d88189033e313a2d8cd83032631820d0c5b10b6e0684683818719ed06860d0819519d516de2d88d9103323ada2d8c5b11a02068469645b19b2237940c18da68b5b32ac6dd81851bed14166ca86d71b79125e9138dfc889b11348df44498d2a317a1f2c95d11860f9462081a519d50f960c9818f184d0bce1c981a9871e2a12048c18f188d001e17980070a2a0f9404883b7089240e40d444498d8a41343b791730ef6395421784d50b5906a600385150a2e024493b8091000e145472883e5076205f41798f7903520ef470d8dd28353024400385151ca20f941d883b705e6145c7ba873f1ef20cbc0b3904d0d9606a421981ef21da264474583cd070e18240be8d47194631e4054927b189a30f4639831f137d06a604880070a2a0f941d882f30a2e3de422481a91ba511268aa83ab0622183a179c09107ca41341db84488123125c00385150d960f94826857301220bcc8078d0c892f0f140484175820e430a048c6d307ca001c28a809102ea1b2c2fb842f11d105d604880070a2e15cc1f2904d0d9615c424b8e8b219902462b983e5209a1b2c24b80070a2a40e41f280070a2a145c2b9904d02ce1b2c048842f0bde13ac2db8079209a1b2c745860f02ea4c5447641759d16183c18888ec81230f9400385150bee0f941db8007065e145428b8573209a156c36590c90b6210cc73b85051d1642bc1df83b102fa18c404881748c63351465145b187ca)) (q (ReplayFast.packedGroup 6 0x18626efcb0515f62afc5708b0d15364d248034ddd9632143c85a85f90b7216a42ce88098d022c1457d8abf15c2401c43e87a11012235481e8aaf1ace0ebc9428b0d15364ad45434c99960624f457c47bd8f1e1a942dc8d3f16062be427787bc98a70e9454344fb94da292c52b8a5f1932371451b42ab855616a42ce8fd10bf216e47c4870d0eba18bc27d4b5b94da292c52f8a371486326494f81e689f7314c50c8a131442285c803878f10fa288c448911d142a233c50d9091076e0ec46f842ab9f121c342d482ab1ec617e484484fb1ff2061a27dc4fb030e05f414683c1077630ac89986d90602342a58ecb0515c22d6c557418787820eec0c38b28938f2c141918ae0855717e47c4870d1fa216a42ce8f6321120aac4d4c78f16062be45568b1d159d0aae3c784fb0b3a271c146906107820ebc4d48c2b22660aaa4d4c1710d4a41841e083af127a30ac89989a8938f0eec4e347bd8e521ef26edc0952211353e9b28d4396221e4458a4c3f9a8630fc0c28d4e9bab0e741194dcf955e2c5c1a38abe9b572e442648b8e9b372b742648aea9a6f34dc5878a670f1a299269bcd3726d1363e38f872914a52ce650f8a210f262872155cb4d05562ce26c1c71f0e522bda6bfcae109922bba6bdd28504a535e658b937f163135de57684c915bd35263c78d491a7d35965768af915322af44bb8b0a9aaf28846a5c78f144535262648aec9a7f2b6c3c78ade840308047eb460989aa1822342c38f0d09090e73a824299630b546584337866e49624b9c52512e5333e1cf8cce92530534494496581b225925d3c411174d230e1cc88c2892f125c0d049f393e61e6a69cc0f9085e276a514cac914520e4453047ada6ca1eb269bd3650f2229a2695c22b062511e61b18ec4865711e4079916d06550ace36c82b284eb498c4bf827496772cec7e8830321d111d607884751dc531165758c45156934a607984791dc532a61a7800c96832d040548bb68dcb308c5b4429389621aec25482930de11b7e36f86e49907314458c4c738d7223f2622cac302fe2bba375c2cf0cf219cc4d78cf90dd610a49794c1b830a31ca14fc33d053e0ee25a7c5570a392cee29a8fd0830f1b640c34b27872a2ab24a1c023004e48140634921988a320a48dc92112360d1c4a14725964e1c943958b16964f2aec38f8abe890b011402084851a9116463a78ca8813b02742c8817a96432c9c1cc839b164129c61cc839b14e126a659d82ab169d1dee4d48c1b0ef534966cc874d1b55346634986b922f603cc1654d1782e62b3267ec6d5270533c6660874f1c7533063a6874b1c692cde59b8cc099db2a6454d878d152d3176067921b019930be62e8db5180b33f46f94193844a3462048c091185e064c67841998d224b3a0c3cd17180a061c0cc8cec9a2f373c68b81831b1d323664681851b452056083881499af34945664c8f991e312e66b819d030e312a682c3c51a0932a63a68d9b195206146fa4d2794ea2a1c539817f1505317662e8c4b033e35fa62ec18903263172692c1731601346e3a88b0e85430a843124d1195c22b74560817f1565343e5878ab9162605fc5654cef8b46369a666cccd1c921b5470c42018fa63e5c100842700752c8e5d8936517650f268c28db30401069e1dd88c0832b3e5c31f873709ea46142b583c8831b06345918195034e33ba659c74b1965342e6948c8d032e3782682c3bd1181147e1f6851e986713d49a88ee097e330cc5f849b1840a081c03e89b0987330e46ab427d89c609f4681c6731f41339e35d922d0de1121667381831a7d09f63798693090a181c13e4cfd830a329267dc21d1c25310e27a8c4299c7188c9ba4c879a6e068c6554c1b833e066c60d492f81e624ba62bc7b30fa5315671b8d9d0322321a622cc4519c6315a622c187033a3112501cc551a4d125624a8a0299c706446bc4cdb82ca4d4a65fc219197d31be6378d11032e37221bfc77306fd25764ae8ce28c131204938860925011976648865d1b4d063671b8d25031a3672476c04111d92e866b28cfb1a362e82238ccdb08e133166628dcb1a9a37746a38dd499b7124424a8cda99c7352c685814d19c533d63a892c6986733f4619818519e933f60cb8183189532fe1068d0e980b32fc6bb4b2998fa33fa484c909180a340a45bccfd1bc51b3e3678b29116d323e6f18c8f1b49340e6ed815102aa3412659c21b258d191e6598de28c8b19143234d019a0634040a98de29a3f106c20a8e429a07055c0a78d2a99ff34e46f04cfda5be3692647c185191d33ce6468da3030a378265fc18d19f932ce6958197191d31f663e8187033233ca63ecd7d031a340a62acddf032e3222621c7b30a2a154a5b1c41b0f552cde6598183197d159620d8564965f46147758200964738dc6cc818f1a3d11d60788e5908e919760c58d2c8cb3058c72044099a42102204fc65d0cb2223404f4b1d8716424a45bc39316390a063468280906720cc45b492b964624aa367cb290d9e2d8a594c39507160e645974301966e0c041cc8b2887d3193c1f44be19a4e32240d28e3e976b2ed45f0819f0312310a5f0cd95030a31f25dacd771baa064c62a4b7da4f62df40cf818918892df65be8d7896ff2dfc5da819b031233ba5dad2a11a492dfe6bc8ddd031e33fa5bec19318ad2dc63a38fe696db00ac2024b5ba6ae) (ReplayFast.packedGroup 6 0x2d8a0eec1dd16310ac62ed83ad056116461ce8b371d2e0d8430383eb0de900f69238bd30079158e2c681710ee6143428c83dd0b3a2d1c2aa8bd309a234fc23c8b1115f22c0c5428b35184222b223cc78f08f111d6431856288970094015844b13490c5e1778bf1069e0b6c18b859b0c0e1644796821d18710ba635d91b125ce11d45a486ee85631dcc346912905263c8c3a38b690e2a19ec17482b098fb0e746bd88c0984302a485d45558b9a1cdc7eb8f9708aa36cc2aa4bd386c61d8c5c8d08906c61c3c3038316966f0e7483141c78f262eda0cec39d1935009e0e38a21038e009c0ce85f90b9616e45d68a171432284c803887d112217e42e88a15175a285c1da8a0f076e282c4da91291435289e79f8a2694531c5c8418c7114511e563438b0118422b32305cac115ae354455945458d721dbc23a8c72838f009c0ce85f90b963a141d8817d038e1ae43468c730c16192c97382cf078e4c3c46041c7804e0ec40e3450f87362e420e3c19d004e3a143ca85f90b9644a40be868d0c160ed4639864b038e26bc287854502dd184611f823714e9071e35c876f0d1a31cc3258d2325ce274c30881c725a12a4e54b8a93152231c4547496f918246c459b48e78e9e3d7a3cac027033a1d5e2fc85cb1fe61dbc22a87330e921e0436583b11d0a25bc845836b02fa1b3c7208795116e33fc4ae875711cd2e5e50b85bd1431009e013819d1f222e4e5b08a2093ab27543c68d8f14b62dbe52991ab149927565358a4b14be295c5288a430e2e36e41c88c7113a92d865118b3b8f1a287a512c6890d0e28921cbca2b072e28ca15fd261057d271e6df8582804f009c5b7819d0b3a17e42dc85c70b9a13d44e38387172e2f4c349926105920bec79386750d6e1bcc1e6862f17260ee459d8745065a2d847798b0a97a72ea45768a8515be2c0c358838f0d161bf499c4ba987361e345414b9796320e6c1c98399150e2b445578ccf21ae0a3494249c789ea16e44e38b970d2649841648f270cea1adc3798b93123e2c0c58a8a991a262b3a48fc78d15ba2c0454b8acd0d0e247a5c9c2c909ea23fc1cf83cd16762e4a5cbcb9715da2a1456f8ba9174a2a625d4c68b0d621bf45814b978f1a2a0c5758689172e2e963468f26972f1ac458086fd152d271e5ec8aef16322c5c5828ae10e2e10ec343877913c2234c4658171137221dc4e38703075e2a6c79b8a8705924a1447f839f0de62e4c1e64b6187260e643c68b6097270eb466d90c496770c3c59d4b91872629d25c7cbf10e9e166a5b8c9771611250e1d290ad077124861d68861a0ae44a43a344d195f62c6458284ef1639071657c85bd1605009e2d4819d0bf2176c35d92610b5217e45b7819d038a3fa42fc85db0d76123c365868d225212bc7d88f2725ce192c4e981450c221b3c1d5926719e6230464780271286347c81285a709a22484430874f0eaf21bc4ce4611824e34120e2c5a916de07140ce45878b0e22b421c8ba887b333046788e4c83bb2c1457083010d9a27820e2c7730bf2176c35d868d225212bc8a586110526192c0ee9267038a49343ab867c83bb1dcc86b82dd075a07745b883d8970b359458c4757877a308a329cdc70cc61acc54942ed87362a1a15fc3ab0772007c15f86f3079a194c3ab837105da0b025bbc12702dd2dbe7c8819c855736e457d417f97a62e140bf8b96833b06741558b1096cf0ecc55c42ab833a28740ce85a915fe0aac0ce8b0f0e2e2d9c56d8b6f0bf216e42e78db915e92dbe1c9935c96d70e4c4f04b6785562d1a32dc11910b106761558dd30556196c2d48b030bf206742e78b46833b17e42dc85a90b3a2d1c2e88b6702fa2c5468e8ca3159e2be46bb86830d0a05cc39184ef1afa3af45428aad014206741d28c8c96cf0ec45a3cd4f1af1196e155865b0b521ef63c98b008cb71e3c2fc82ab0cb6173c6bc465b855616a42ce865b1af20ec40be85f90ba21a042dc87930f7a0edc5b58b47171e032c5b34b6b8d0210e44ac8dab17262e445b08c7d13bb1c6c84147bd8bf217442dc89dc8cb717e42dc82ab0b52143c6bc85d1076205f43b789dd0f7a1cec35f83b51d7e04247208fa722ae01fc32d49dd99461e4c57b8d1d159a366c27789dd072605cc6d183a515051ef63c98add0f2610e43de900715ed1ef63c986810eca21f43d088d522722dac5bb8b6f0dff1cb437f42ab855628743de8ba50bf23f446ab4ba58f7a17e47c484ed0b522c4c88e908b15fe16e42ce8ba50b061e8446a8b1117eb2b6c89c8aa88f7b28745fa87370a1e16a42fc8fd70b7205943de8b5fa13e423c55c8b5f15fe35245884bf58bf2143c5fa8b131aaf2c442d484789a9338f45654c6d9aa22b2a23cc5b915fe2b6c57a90070f4223544719139155242443318b0685570aac287847917eb1dbc399909d1bba3fca23cc4791aad2d6e3b9908f16b61e3c51044798556143c2d484791f2e1cdc7eb8c6d1bba143c39b8fd702ca1ef40be8de10f1e35245678b0302e62fd26f0c17d15de2b8456884c9253e2fd26efc4c917e937760b2904119c11ef63b990571c8111e62d4859d08f21ef4352878f159e2c0c49ecaf902e624f23dec5f90b722c6434085a9160a2b846108ad088f316a42fc85db055616e428790b50f7a37740838f09013a430423c87630ec218bc39a91d32452377c58c41ed83da))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4263920d15f62b842688aaf09de1a1c75e81910e360aaa0cec363033a1d8a053c02709b2136c26e84ff16964d941d6859d004e136c26c84dd09fe2d2c27a85450bbe44d42638b8b0466234c44888530a4a029c5d98b0f16f61a1c2328399068e0b541ee885902323802053c57d0d021e4c9b38bb7140228145ee8399087211ac5a080a7075e0e7c5ac924d093e07c47d18e0d1b9218cc5ea454589ba136482b850d06be0d844c7450d873a2cdc1e69113024e24da27fc0270b3a0eb426d8b4709ba136c26c83710ec63d8c0ce871d0e6a121457d84fb8f1e2bd2242c4ef09f61e3c56d8ab91552121458344fb95c22abc55f8b0d090b1a1c6c942339b9a2ecc89c8b7a833b06741ce8233024e2742013c5b3004d0e5e1a384fe86e705fc58742f98f1e2bfa15fc6912285098e3c68af6807b1a943558bda804f0afc1318027057e00f41b982f90bf228842e8904b0a1a16a42ce83971d0a0ed42a58a170ba2287c38b84fb090a284a27dca3b144e28fa242ca2914290e5e69a8a1c85f300f451082bf06e600f44f882f90b3a422c1db8df086e70ec415f42f98d021a1c52242bf807a2e4c1b98027007a0afc2fc85a90b72173417c801f072e12145ad8a64890b007c23c439782fa292c5218a51253e377c53342bf807a28842fc8027007a16a428c8373072e35a45e98fbb0bb61aec15f43978b5214641cb84798f1e28721cbc5f90b722f4c27d4373804e00f41b985f9144214342ce85a90b720e5c5118d370b9a16e466383af144a282c359878d14b628ac37e8a4c872f2f6423c83971492297452a8a69087213bc80287a10f2229946638a2d0d1644a45d28a6114163f542fe8584872f11e469b8cc712421e3452d8a4714a628cc1cb8dc488f3295c5368a4b14be29ac38b8d371b72331c4908a2e86e717e401e8a21007a009c2d4850d216a16e43b985550a322f4c18382f90f1e11b450e430797b2295c5368a4b14be28f451b873109de401c38d82d510f64a744338eed14c502fe5cb8a22807b00f405f82638b9e17e205fc0bf0bf107ae3de8afe817f00f41da847906e600f40138fe90ba2412c2868519017e3a142428306817f14342e8904b0a9616e42d481eb0a1a1744825854b0b521d241318b0316222b3c57c8aed017e2c2a174cb0316162be45768c71162907ae5818b0b16220ba457c8aed162a10ec0f54373807a009c23c8372890b1ae43b78d190d1a4b9a1b9c3b51fd21744825850d0a32152c1b98e850a8a0c1e46083ab18622fc420d88c10ede1e1c68283bb060e341c66186951212166c614848511cd152e39d86bf1d7e18b431383b720890dce1b985d10b5216741c0c3810f263474566826316022bdc05f8b0886e7174482585a907ba167484e909f0eae422c1db862f0c560dca23cc3b100790e0e5498a8c87032bfc5878af515d231c458343738ba216e41b98ab3156a2ae41c0888e86e71d941b98ad515ae2a7c5458ad909de31221b9c5b90d0e0dcc1c0888f15fe2aa457a839913b90e06427885310ee234c89c8aa5200e2a8a1b9c5d124162b945738aa10e5a365a01ec03d0bf10c5e0b9866a85db2b745668b011ae62bda0eecadd15562c045de8af6830f29c45938a8481770bb458c403d804e00f405d81dd030e0c5c2dc859d0b5214642868327917e49841648675064e250c1c381e7123e2c0c56f8aad06e62b3a18bc027007a07740c3801f0a950be62d4850d0aaa176a0c3cb470a3216a42dc8bd303ce0be47eb818716bd0be62ce847913522c420f3cae116322c145208aaf1372079a0eec0bb004e07746638b4683bb00f405d802703ba1dcc2d4850d07010ba66bb8b10856335fc58941dd8ee6146428685550b5209242dc859d073e07741c2898d08f2061c58840bb807a009c1c182b1017616e42d485190a1a0ba418b9273174a23f433a8563064e0e1c1d5891f05f23142193c3cd064e0ee22b1cb190a1e163218bc8c118622fc41c383ab08360c5c2b1858d95c22c645828b170e2e26e44f042e98b72176c2c686bb05d219bc973458d918230c45f883870756106c18b82e30ac731443c6879515b90b8e5708b19160a2bec6ad8b168563158c1c1803d0b72009c2ce85a90a32143463e82b10a4a173417183af22522f642c687250b2249cc47e86a119da1e1446e879f0b4e2c0c56f8aed150a1a2c37e45a78f1a2b7489c8aaa8b2323046188bf1083634141dd86f313c6330c484859b0c0e4bfc65f874f123630a485c458d95c22c645438aef0d9a2a6c58684370d0e2d5c9ac45638ee60e0c013854b8b5214342aa846d0bb50e0e01e802707062d1c05dc7490a323eec5e983db07562304594896f116e340405d80d9133a021443583b90f724e221c1c027007a2d1c3b985b907ba16742d4850d0aaa07742dc859d1a7e11e45888af916062a1459a84ef087202a4781832283bb3eec5898809163100f601381dd00790e062aa89f70bb507767f48cc710fe16340b88b470a1a14642ce855517a6134423c8b110d4a326201ed2630b1a3c249238fe910fe009c286851902e216e42ce8563007a164415885cd05c61c940ee9061174a40842d382e322523bac4bf849f19961a341c088190de50e063038c290a4a05c42dc8383070219f436f87150d4230ac2a5878512ba237443c864717522c8491c8b028c8f342c3238c6f041a) (q (ReplayFast.packedGroup 6 0x11120c0d20d03020aaa202c573034d060690681810b7a2b8a195c4db06550fc634684af0c723ec432589d28707228c36a80be870317f4842437ba1222c320e3cbb9038e2eca1b2cb4307990d6e35c8d1925cd0cae2e885f8860f136c56141a78b6a069a174cadd0f222b6a0d3c03d004e029c0d382e90bbe3c9439f84e309b62eb482683b705db288450d8a11142e28545098a0f14161d942fe86ad047e1a1c21b8f1313690ba60d380a7007a009c2ef83b5076e413459c908b1442286c5078a1d1422282c2438a0c834f0ec401e40a78b520bb405380270bbe00f4826859d034e0c1c5d682e8860f177c1db904d07622c0c5888a99159e2c2c58a823d260e0ed455e42ed814e009c2ef803d209a1dbc263859d076e069c17684e9175a1ae41d883b509c63b8c0be832b0e2e0c1c1bd835b06ca10ec56a8ac5151e0e4c0b985311e210dee5728ad7158e2a441c9846e86cb0cac38b835b087640042dd887d0c160e0c6dc8c3f10b61ad474f8c4a86b72b4c5618a8d0d0e3a4a195cabb159a2bac5808af7072605cc16c85bb20e50bb62d982ec860f0cbc89b8b8e85db177c826859d17820ed41d883810e7a3eb478f84231fdd069e0538027007a422c1d8817d034e1394270837111d5069e2ef923d0e661dbc5e0909d1fe6390419581a6814f009c2ef803d09b2137405382e39112176482683b7076240dc0fd84050cc1029e01385df007a17649cb911d209a0edc1d880a71606136c11e8b1505c62f245a68b9517964c1c5c142e3847a135427782e310621e8493c8ade85c708f426d8b5116222af454c9307159d029e01e8027223a136c0f5802709aa136c05382e30f262b6a171c027007a447426a8adc814f009c01e83b1076e136c2ce8687014e1c5c3c98a951d262b2a053c4390d0e009c01e85df07622e641db84d50bb2447426d904d161e2c241768a97159a17f443e823f1c4e229a01ec03d014e16a458142018e5a36120fdd295089506761649370814f0804013819d007a029a09bc4fd09b6139c3a2854f0aa6100c09b81fa814f177c2d48b050f1a13a40538b00840316a4100803d053d0aae0c08ae4853f4e045824239a01208ce152895e8097012c99b42018b52009c0ce84e309b600f42638d69040208e46b484e709d208cc4d0820109b6131c1b8829f0ec610d43178af115ca2bf42e08d84853f139c2748233003e0dc43b18f630dd21b8c36e8f6521fa31ec1bd83b907560a7c99b423994be2f1c5df8b75175e2f3c4b9843722721ab41f98f3a8403139c2748365130507b69b28bd6833b067401e85a905f1067601e819c83670df41e6419d8b522c12053cf971fae08c4100403d807a28842d980a6817f17f411f9242814f029c01e8a2308f21e3450f8fbb07724c9435e91ba814f00f401385df0b3a029c05f815f16c102fe26d8a2308ca363c3c68b6e814f029c0af8d36814f15f405f84791a6e3eec0ce8306807b16cc15581b30afa029c01385df0b3a05f401e823d04720b8c5a384e909ce314464a8b1515da16fc0f642e39f760f2211cc03d047208f60b98ace847315f45e285870f42238c57c8aed0e524cf201ec4d909b6137401e8b4b168d00f626e84db09b200f45a341ed9b6e1d3c6cf403d86e23d8c39a803d127a2b3a0d9c773014e009c2ef859d05560d6c24e8d43162a2bb438f85bf0d62090427684f309de13c41718af9155a0eb455e834703661d0435b8f1f188634a461b9031140506ce5568aed15be13a42be85df161606cc1cf8249199e0b24349932d079a459c619838483670d1c21c89471296131c2ce9225150a1a2c1ca80a908d631846538edf1912324c42881570e9608f411c83c71dfe06cc3cc8c3b03da0fc43d2449d82be2be49608aec86b7136426d84dd168e15f47dd837116961d843b187350c5e2be456f8abd038a2c2c277832310fa22441d78fa315310aae58c80a78b66029a0fdc1fb13cd08ce1ad8a0682bf13d43b98fd70fa6057c40841e78ef2402c465849d1689029e05381e704660aac3c684d18afa2bac56e85bf0f2912163c68acc8557079c053857d0b3a26e45688ae1162e0e4c34387170ef2245c465423383ce009c26d8b4683cf029c01385df0b3a3eec24283c903ce1e3c1558fbb21120d8c3868763086208cc27f84e90caa049c5c88f8883cf15f40be84c7137248340f38ad115f62b841c984ef1b524a1c62943c98fa63e5c84383c8890b3eec05380270b3a136426d84dd06e22d2c7b1871d0e6a134427f8233090a13ea27fcd3f09fe05cc3c78aca89ff10e428784ff0b7a2b1453d8af50a6225c227fc78f18da2ae2268c0270afa136426e8b4b06e2136c05389b915a22bec5708b1309a21a1454382339f76199c1d280bb866e2dda053c0270bbe131c2ce80a7046602ec28684ff168e15142a5c78d15b9151634384390f1a169c469885308d602846678cb489ff13d427f802685c7139c27482e320ad143605d84c70b3a2b8434384390a1a2abc89c88d310a611ac05080a9150e333c5a3450d89ea13fe82b8b4709d2139c171c50d04c70d7c1b089e68177167405d8d8304c613bc3c6824115d502ee2be84c70b3a483457d8ae105c613bc3438ebd017602846678d78893f02846674233833a08cc62b83c91f2d08ce119878f05570aac232c4e909ce0dc44c142ab97ea2ba44ff8af48467) (ReplayFast.packedGroup 6 0x109c671862316d90afe21889908523069486f91f2851f128c825428b8462266a140c1bd0376020a139c6e90bf509a627482ca83d748f435c87331fa6178c14041998e5e07aa024c271009209a4271801f03321cdc3aa8273131217e42fd85ab0bb509ce348843d0d763f0c8cd8273229d0666145857309ea0662145c5b30d22138c15f85730be2231c00f828b09ae235a145c4e30ae617c413885db088235b427182710ae617c42ed858f03330124134801f1ec637748a0404989c616cc5a98c230176138c2d985730be206643489293111601242ed42718d7202ec8354027804e17ea134c26907964ca42718d330b662d4c00e806904e240ac2b990f30e1e1d8c094919d1c2d09c6034806b00da09c2134c4e30b663fea12ac4331f0a020a0fdc5cf0ac507ae35781f11e0102ee0fd82df033a0f041de83b7076a0ec41e281eb04aa02ec134828f05c60a2a147c4230ac50a2e82682a913d625f40a084071fe63abc2b1832b07b6001c1458a9484d309540ce83c5051e158a05dc19d078a0b8c05d8255209a07ec16f819d077a0edc1e282a91d5e158c00385750ae22a545838b11137a0a2c1c88a80817709540ce83b5224e02ea0d4c50f035102ee16683c1077a0f1421181a70176279c2fd4255877a09a479a8787033a0f0416782c90f1207ac1db83b507620f143b783790b9e0954211911b034e253c3ee817d17420bb212ac2c90b9e1dbc12a932b052200ac011867d0846446c4a7844e86f31a34134432b85b21dac5798b0914fe2a9c39883470e3248d41c48d5d181238c4416852d117909a63c3878903d60b7c0fd819d077a0edc1e282690b9e0de42dc82d91d5e0caa1bcc37912fa001c0d385fb086210a48aa4379800e26f40d385fb01f2487480784ea84d3173c1de83b713d61e1c1e08f670f1207ac16f81fb05b206741da83b1078a0de400380bb000e27ac3be911b034e17ec5e0826915da2be45818b15155a1c8c51042698d3e09a40be81a11a6909a63b7812325f234d45d08269125d0de63be85b906572c4488d8aff1c7a28720f5c19d078a07ac211832a83d707ec16f819d07820ef41db83c503d60f140ce854483d70aa454a823f1fea1cec58386af03e23bf40f5880515fe28744158378898b15bc2e785f4884715d42b889ae83d71b142eb81ea85c7173c2b4856283f707ec2a782df033a0ed41e282e305922eb40ee850d084616e455b8ab514e610ec3448959141d111e2b48006860f443c7be42e3876a153c1718ab90f262aea171c19d07820ed4399830715720f5c3b041fb8b9641342a7819d07820ef41da83b1078a0b8c211873d25ae13f41e285630ada462c0fd85588847158c0f380070bee2ae4273853285c71b140f5c889088e07ac26084c501f2108c171454f876a0ef47578abc8a8b17642e8854485bf0ed41d882df1561151600385628a1b136c279c5d10bed0d961b285fa87af15bc00342df85be0f047f943078e66143216fc3b1060e2b24826854f059215143b2877507820ef41db83b5078a2b345448611175a447c2e58ac515862b1c35a84ef04aa07a416f84f3153a0f6c4038347181222aa12ac73b0d721dbc94c862d07ae190420082550dbd0c1e1e283b1076e0ef41e0854f05920c1c3c38a890c2207c435784f3100e3fd45d68eff158626d456243078a9e0b242a2819d07820ef41db83b507620f148938a890c222b140f886af09e6201c0ee8eff0bee26d4183454f8a8a0ec42a74563834e17d22a9c4a3241d00e62e780388a9f2b343c98aca85bf088416f454587620ef47578ace8a630ec4567419d876224941e083bd076e0ed41e28531033a40344d5839311ed067695d806d0a8a153c1c683910726282c2a9899512d606747bd88948aa7153c15485630592154a2b1c23f12c649740f886af09e6201c3a692ac8aa71e4c49f454f9d5e25322a2d00d129a0e4c50583930e6608fc2a2872f03e21abc27988071dfe1864317875e8a8b4aec4824531876e0aa42a28531122915161da89228a634aec14589388a1b3d9c81a89ae89ff069c2f944fb8bc2177405344f39f660f32278c00721150dde1c98eb304762eec1bb87a12695033e82a8fed019d0e8e4f383a289cb0ec450844e18b96494c2d484dd994232da26cc62f1b090b7e88a82de89a31f044814445888a2c4a24ec70526ca2d543c98b5888f30e4c0b98cee88df092c6314327834e15a40f342a79a060a9a0f3c1e7076a0c9a1f8c5dd034d0c9e0d385e90bba079c20287750b3a16a42d985150a0e2d1c1d685750ae226bc3ba83f119ce06044ea83270a1e16343c684d116010fc62ba91b107e211e20f3c1e703ba10141d88775168d07ae5c683cc83cf07740d384050b3a16a42d993650eea35e400383b703d62ce456d8b0f15962a544e58bcc83bb069c0f383b10b5217a4202859d0aea16cc28a85070ae226bc37a846f093a24848eb83cd070e077224ec3b1157e288c5708afb160a31f434384ef23ae2c745578dcf05aa37044618bf888df06cc43091d683cf16a40d385e9080a16742ba85b30ae226bc237849d18e62c5c5118ae115a21c5c1c98687253e079a24ec8bf076e2c5c55f8a2315f62b445828d270e4a1c5c16c8665123111e60be8181189e2752237c78108cb2e941dc444b818e009404c8d5483bb1e340ee444595ea16f457f42ab8d76))) (q (q (ReplayFast.packedGroup 6 0x1ecc0a2c2ef061e0a2a09cc31d00a6013c02f8be30c0217fc2fe813917de051c0a58bed1812051460081f70fea1fa42468bf302061e6431fc08b011218ce5f590ef17cd1236300924b115212320a2c13917de052c604814717da05145f183330fd51236177828b83a62ffa09cc31d00a6013c02f86010bfe17f409c8beb051603f4086810517e62fb404581510f3230243fa833103ee3002145c31d00c2017c0a28be30c0217fc2fe913b091a3b942928c0d07f2212c3fd81f7051504e6030805f028a2f8c2ff85fd01d204e489d848d1dca149460683f910961fec319828b98020cc419c8c09273205445f6413980c2017c0a286010bfe17f4014802102722f9408280c9050a2fb4247815118120cc419a8c0103ea1ff442683f7181a10941458c1e8c6718042fe81f503ee0a1418e80c700423df2315c5690ac515262b987352122152230cc5e90a3901ae7aa806b24a5185e0d291f686ef0dc40d383768a931dc47b185730b520dac7208cb687431d7c3b0822b0af60a041d083cc8a6715cc013451d8bda069a15cc2b9048a4bc2272c4c70db50046008917483e707cc3fd82d2858340640c042a7990e393a061c58509be030c1608549054d11ee197907112da1472136c26d08f50ade36482b686a30d440ef800c89b32f042fd43ff81da31ea1d1c1e70bf5005e00b86b707fe01e41d140178d6e139c00b44558ab223f21f8c1491ea604d2176c6790ce603b475d427182c21642024d00d14420bb41388a1d07e228640ca8a230f1a012450f8a130fee26242cf8a17064e17dc39484ef09b6090450a43f184e22874176819514462cec4c48ea887df15cc39a90490b2e3d8a024c19514461e340248a1e85db09c450e85b90eea0654511801b05da1fdc02489890ae63eec50b8a13004e35a451c84c709b613a42738a1b142a176c2998437196e136448042ed832a2d82138cd4b032b0fbc2e88194844717842024195942a0fbc8068a21032a287c38b8793143a2eb42e586b9142e28641118d09227a2824509908307221392111d00d1442065450f8793143a2eb41da86b9076e0ec405d906b0c720bb20cac3ef0ede1ccc1f88a1d044613d47eb8f9708aa37740ca4223942a088c50d86ad07e228741f785b9201a288450b872d07e642743178617111a21e42e582711432401c509422387e2287439991311382362431f8d691f2e46d401583b704450fc639983ef201a28843b283d70eba18bc2e785cb213e4a9c1db8a171432283c5068a0b09de1c6c4c3863b14350fbe30c83ef0e6648f450e80070ec21d742d583c308090fbe1f7862b143a3c9439f86b90c32413480683b7076202ec83582ec87df18ac50e8f250e7e283c8068a21143e1c5c8268a1b0c32285c3968765076e0fc405d8ea709b6282c50c8c2326761abc0f884ef07de4682315d00d1ba518668938a1d0bb21cf4826900d14421dbc78f895b165e34d21f8c3b5141e0b64272401b80360fc212ac01b04a9128e00d84a28847006c21144ff803613fa2b1c01b0ac5009e00d80268503006c14045458036151227dc01b09f507ee00d81fa864f006c19341dd80360772237c01b08dd098e00d8262826f006c09b403d803600f2202c01b08090e8e00d83a2834f006c0d341e78036079a053c01b014d184600d8d388c17006c3754169803605a22fcc01b169d177e00d864487ff006c1ff45dd803633e22ebc01b261d00b600d802c887f006c21f45c180363252226c01b08990bde00d82f68b57006c63345a78036263a2cdc01b2715165e00d89e88b23006c4b441db8036076a2c7c01b23b1163600d88568b0f006c76e45858036195211ac01b046915de00d89ec8ab3006c4f345578036276a2a7c01b21e10a0e00d82828a83006c4e8453380362732236c01b1e150af600d82bc874f006c4e243a1803626f21bbc01b13750dc600d89b6833b006c4d94179803622ca041c01b135d01b600d89ac80d7006c4d340678036155a023c01b010500761b8801b80ce007400d81791f8a0e8400e8067003605e41d880470a6624fa033c06700d62474492900d008e24fc4a6854f0d02032c48a83b70a6501ae1d38047127e14cc9538d8c80d305cc1bb40678762011c49f900d0a6501361f2837d1bf9011e0ce8573033a427c023806900ce01ac036804d12a507f69cc83148353415c1d68746809b156402689230f1a25144e080490fee24e4493846d0ab21a1c2fe89310eea23bc49681fd12ee24542a083af122224940d48c7e8a9f23bc2d285a3124e39ec49a419d808e1564034806700d601b42a78952808f011c2dc86b925761564477804d003a006c2e585cf0ba205ec1d88939126224b4492893507e6168c0b98daf06ee177c9308910808f0ec4477804d008e3a0c91e86b90ab224b44a28925076e067438b891520d6132c493456d8c5e4c122accef51299153e3c689448a83091415c86bd1fb514ce034806700d601b44a9878f129914b6670935288e311c466f450fa6062c420dac391036914362e585970b2a19dc386911a87e317841f844d78aa213d49659046896714f4184437f86fe4be2183c3070a8241c218bc5a1062d128e2bb879d0a4647e49c59210889f043482f41898312442a220c41b220110f620d81590f4d0f2e259904a86f3187425990f4865714a409a42e3863e0b7e0a490d48597) (ReplayFast.packedGroup 6 0x86c0888c110e9615920a1c13f17e600348438bed0076300c0278bfb0306050c3f281ae828700fc607800d0bfe20f40a190710936149429f8c1723de30320a1c83d001a421c5f6813f17e62fec0c18031007e303c01d8c03009e17fc2fe8c1108360584606814307f247346044161807e303c608841b109204fc00690870076300c0b085252096123c462416198222fb45f98f83029f069c609413f801a421c5f680310076300c01f8c0f01ca013c227903123163c6c5fd8c091822149410c841b032e21cc43887ef110e122c7988153029e30340218bff183230040e18202807f00fc608813f0bde2fea0a1c21901c20114208819d1e6214943e4814301fa16da01fc03f02c106762ff85fd082227ca0b0cbfb027f00348438bed0272012208fc0f3008d045e09c91c680bf0f5425286030406188c0e48fdf0cf900fe214803b1806003402786010bfe05744ef844f01ee08245f990cb20be421c292802101fa043c5f68031007e30242cd89a31832300420f804300be2fac06b808b1df5017e300890f11ea303201fcbed004217f401f8c1904560afc5ff8c0105ea43ac1428289018e2faa01fc0210a4a2f8c2ff85fd083e053c44b884507f2045c606403b801a00fc214803b1812047c5fd815d13be1504104822718322ffc02f8c11029e22643f48153210e2fb202fc00d00be41c208fc03f00763024006811f1cf22fb409c813f182209c463a8209044e2fcc5ff811b0f96054a09fc03f001a047c73c8bed027e114423b8be70f6e056e78d8bf2827f00fc01d8c09023e06b409f855b009e17fc2fe85f50e9e0a3c60684110ace21cc4358887108a053c1fb8c19091e27e209fc55b034d047e01f803b181210a402f811f1821017e07c816104e2150470a8209044e3064600805f17fd00ee116803a823f00fc214813f0a4a056c0cb841f023e30620cbc04f0abd047e5f682210c02181c08f8bfe82b7156c01f8429027e0884292804f10e621bc3f788870fc6053c60c815b00ba06e20adcbed044206b40ce805b02ad04fe29280f9009e056c2eb8541008e38546048c190412089c6008bff00be30443a8841f08ea053a09cc1970306066c5f38bf32442304a01fc3c1181204e45fd813f007e14940fb822184422fb40cb818303362f9c5f98c1301e211f2110c00d210d08768a9855e83ef2fec6078c110836038c0cecc1117f6013c2af886f0fc6252201fc13917f6303c071800d009e18042ff8e7917da00c40fb8beb007e087407e810d17e6060c045819c843b00340a141f783ee2f9c046890a83ef04e40068e7917f62fb40cb8048833b1e5c3ef81b0827f04e45fd83c11812303c006804f0c0217fc0b0842b033a30641178e3308da2fac078803f17ce00bc04381f718ea04fc73c80fd17da230400841f78bfe149429d853f182e3034704910d23dd06760b080e3001a013c30085ff043a10740ce8bff044e011c47d80f117d62f9c01f802f2202021c088879701fa04fa0cec21d001a00cc0888c751cf22fcc5f681530f96186a09cc3c1181200340fb8c11085616340ce8139183233ec1138c0117fe41c402fc0330bfa017c0889187109507de07a815d07823024607804f0c0217f420d81f71c2a011c6008209045e089c0218c1917fe053c0198897113a221c03287f305a603640fa8be717d60a148b841f78836057400685ff0bfa10b42108c19181a053c44b8845110a0fe2029c51717d90036196800c807710a407c803a801b0cec600805318220c7430085fd1812083c0fb87f5107600340a88c0a801b0c74604833b1802083c30085fd03ee1fd40298c110ffa22740a78c19001a2fb43f4815782a6181c5ff41538c020bd40e9400d80a63044604831d0c0217f419d8c01041e07dc3fe889d029e3064082815b02a6302c09486070019054e18e86010bfa0cec60081f70fea20ec0298c1102a317fc499414f8bfa1d4410e841f0c6d051e2ff83e0827308840ce41118a7e3034022804f00be104c8f0406181c603846078c0304421642029cbe300a614248db4053865a3024605811100c2014c18e8be30c0217f429081390bfe1fd441d8e050bd2303a030cbe3041e0182088c1110a6e04f209cc1f700c3300419c83410e29017e2ff85fd0a4a14fc606841307f1014e02f8053181205845f1820f00c1017e3d98161063a2f8c30085fd00be1fcc0fb806198020d043f5405f80a60bbc604831d009e2082029cbe300bd013e5f1804f17f6053c0ab815502922fb46088c0917de014c02fc329066a4e62029c04f17f605245f7814f17da04140ab8c1100c217fc2fe8e79107e149428b8c0d1f32302a027c06100be17fc09c804f089e2fbc0a3814b17da302424687f110860a2a027c139009e30240a8814b17da421c5f7404f97e6013c0298bec828b18fc3cb4053828e2fbc0a98c1102722f8c183404f827201845f185ff0bfa0cc4423804f17de39e43d98525060a0fe42a38c0c809f014c027806100be18042ff814d020630441b681450fce1fc43cb8843011602245f58be7236211441ef815886db0cc444c813900c2017c5f185fd204a475c3ac8c1906da18d4116907c8663018402f85ff0fd220ec0a287b317de0a2e0a683e11822056628b8c0a828b18040a2413980be18042fe831d027230440a9814d02b22fb45f78c09066230040fb87f50fd2)) (q (ReplayFast.packedGroup 6 0xde60780e3006e2fb42ad800d17de03fc0d69181029d016645c87d9009e475201fc015181600345f785250a5645fc6064037981e06b42ad84ff01c6106c00a8c0b001a2fbc28c8c13006e14942958c0d22fe412c5f5848f1d4e01643e187b910ca1f7c267846108ba00fa02cd0d3237a00fe5f9817517cd00de027821c805717fc2fe852b07f100562ff8015005624cc608402b802a17fc1f0803f181e10bc02c8bfb02d603dc023820900562fb420c840d006e306460687f502d223243f48c0902a62ffa02cc03f181e00345f7802b17da03fc00a85ff0bd2304c8c0805d07c100fe00a85ff1c0900ae00a85ff005630b460c402b802a17fc1f0843302ce1804031805d082a10346078c0d0a82300c0158bfb006e03dc3fa804711921fa45ff81d303a20bbc12b825b11e62f9a015c43300562fac4fd80ed1812011401dc7f3018900ae0b38541180610cc0068bef0056161c4c88c091a8e3002015c6010bfa03cc5f3802b18020a2426881f4805703cc5f38087001a2fbc02786230056123c26f80c121da1ee40628c088057188c9178d21005614941018ce3063a0a146038134802b210441c883b0ff61ee43f0801517f600ec205806300ba105c20a8419081a30446078c19181a00fc601811717da011407680f317d62f9c48191bd050a0a242478c01245e00ac6714045801a2fbc30085fd02ce161c4c88c0923ce300201fc03b0832306420a8c0f082e304400a8bfb10861f340068bef009e15040b3807317d900ee00a8bfb10721f3c42087ef001a2fbc01f8c1100b22fb40b3803b01a203840718061008a300c6078c0117e618441718c08807701645f68035108600fc608800d17de01040278be300ca00ec6018219041a086c1098c09180230645ff875b133e0c3c99983331bcd00ee0068bef0082013c421803500ca082401f8c1100b22fb40b3801517f620e43e78845107617fc2fe8591181e00ec5f580eb11f627d42198c0d18320fdc1088217091e30045ff9015052e44545f9831d05bd00ee01f8c1100b22fb40b3801517f620dc3da8839108a00d402d8c0d007603c45f38087239214540cf8c1280b717fc2fe810080b300d4421801517f600fc608883b0fc220e43e78845001a2fbc020804f0c0217fc2fe80ff0f2e02148bc831d0146019402d805917d6300c0438be701e2029460486110aae303c2128c0d0203124c1fb40a5801a2fbc8bc831d042a083c5ff82951801028e00a8bfb10861f340068bef009e038c60780738272439a02dc00d17de45e418e8041009e019402c8c03171a2fcc0c191c680b32f8c10c820d0436084c6048c0118322ffc8eb81c30c420c0c0338714807f00545fd88430f9a00345f7855b007e2fb407f85b70336053a022c60100b6038406d8c0317ce47fc401825703a22ffa01fc035107200545fd803f17e620ec43683dd008a2f9c02c855b114a146a02cc107001a2fbc027855f0a520a3460b4045806a20e400a8bfb007e2fcc2ad88370f6a053c06d855b07ba16740cf91a30a360214760403f8f9e00345f780410c0217fc4bc81030cfe14ac3cb8c17181a022c0448beb23c62f9a00ac8410ff600dc00a403b908621040068bef0082013c2fe842513ea082403280d901ca2fac6018e331c2a155c1138c19180230248c38bfe806f00345f785fd082e105420c840d1822303c60c8c0d02d603dc15f816911923004604820b17fd005642187cd1076217c41c8845006a00345f780410c0217fc2fe801517da03fc8fb8797010a00dc5f9803b17ce021c05280a317d6481c24783f7181a243c2678c0e8077005442187cd001a2fbc5f691f70bfe00d441c80410c0203fc3cb883b10da00dc5f992fb08a22f8c8778beb07ba17fc01d8c110bca17bc60b8c0f01b2125201dc00d17de013c2ad855f0a52305c2f08522806f2fb45f1818b011618ca00ac839006a00345f7804117c618042ff801501fa041c3cb863f17e5005601a816310821fbc0948037182200ec5f9803f17ce00345f78041009e17fc2f78c0f0ae20a041048014807f0bbc30080ef24024bec12b81d517fe077c0ec89f5087d00ee41c800d17de01045f186010bfe040c0a24037806e304c41d886d10be00345f7804f0076305c2f3855f1f02303c29584590e961d3c60682eb18323024601842702f100ee41d886d001a2fbc02785290abd00de0068bef006e14a42f08c16806f20ec4368196801b013c2ff800d006e302c01d8bed020a39e4292803f181a20fc60884170a9a0f8201fc00d00762fb473c8525006e302c2fe8a79108e20ec170403b801a00ec01b8c0b009e17f48658525007e211c4368a79181a14fc60884170abd00fe006803b089e2fcc0808037181600d430085ff10760544608853f181a0114206879907be022c044845117d60fd45f3403b97f600348438bed007630448c5805917e500ee006908717da00dc605804f082e051c41d884310da1f342af90fb0a4a056a01bc00d210e00fc607803b180617f40a1815d2196417c087803710c61fb40398c190436107436b863480e72fb45f18073181208640ab4037801a050c82f810f0042432c0ae813f17e6421c5f68be30f92044460c80731812181c5ff811b006e063c5f391cf182501ce280852d0c0e01ca088c871001a050c8658525210e2fb4018803b180600fc60780e5009e) (ReplayFast.packedGroup 6 0x309c0f786d90c2a3d6a022c03f17fa0114028c4ab12be0bb425040458bee00fe018803f07860efc62a806300c2058c1df805b12b60f141e190c925d60edc1528021049e04a417780450bca15a40324045808a052c02884d700cb060465581911c9d014602885e70bb614947eb90470d1a01943038cd50e9e0d342ae4065995a34ec68d4063878600c41df8c5500b6256c022803f00e201cc0288063096a0192031c03102c60efc028805b12b601141e18c55078a00fc2f885a7094e12ac2a8806307fe10442958673070a021c115831304f21dfc9ca892b1c9d021e0288763195a1d4468b8bc280e703a40b183bf00e217bc2f283c5078615cc2b8828100e608ac18981290042031c1d783b7007101ce65684bd1a764e12038c3bf00b61c3c3898659190a3fd482b803880cb018c208852b270d01860748163077e016c4ad804507860a8c86480c70046008409480610e1e0b9c16e8ff50771018624783bf00b60c4c9a7821f12260c7419e82810c260ff40fe840b00a20184031ce4503223272030c52b098648ca02fc215043201541378bb480bb106c3ea87cf1e6211040718c5e80b72fa40c88c1480b329d40b98a7c80af306c6e540559b8606146344053987a06146a64039807226e2028cca50322392a022c0451879013e2198990808b06446b0403f81d24abc7ee8d6c8073335c3c8878d0072272c347823c80732c0c3478afe806f08f4581403187ca00c41df865d1c42064461a403199ee313408c80a1034619741df83e4805b0a1414488cd197100ae10781c105e2073c4128348802b03bc8d6401186be3764189400d8e7a3c7a000c031182200440068bef00562fb407f802d0002005460580410c0217fc03887d10f3200dc04291af17cd00de018800d17de00ac5f680010f8e185c28e8c12806300c400a8c0b0a26304c000802b17da00345f785ef0bc62fec60b852f2366303406a9097094e2faa018c02b17da00040068bef0bde2fec09c8cd8805700546058517182200440008015181600345f7804f17c618042fe8519182600c45f3803717f6036c0cf802b17020fc40d88c0d00c6107c18e87df0fc21f8c60c805f0fe61fa44378607180215745ff820b0e92074c60482ef19b500de00a8c0b00622f9c01b8bf300220004214800d17de013c30085fd01ee058c925804705de082401c8bff03a61f9c3f887f310ea157c20f8c1902d233ac604820b180100e61048011005a00345f78041009e08ac11482271832302460180dd19e900de008802d001a2fbc02086010bfe040c04487990fa201c2018c015181614646098011005a0004214800d17de010430085ff08ee32bc5f9810300622fec0b18bab0a9e46bc8668bff0412021412b865e802314940084031831201749c3402b88224564015401180020054605800d00222fba016c001002a302c0068bef0062015402b805117da145c60888ed0a4a0046294852b182e0a3c6064001805a2fb40008011182500060008c11002a144c6054011801a2fbc07f801117f6303c0719180805b0004608801502b1004600a8c0b000230442158c0f001a2fbc020804f0c0217fc0b5802d17e6040c0088be7005e02243cb87c500722fac0748047006e43745f64039801a2fbc0818060806f17fc300800d17de00b45f9810300222f9c017804101121e643fa8c0f01be00546058001182210ac027807904121e94022841d183100460008c11002a302c0298015181600046088513182610ac2c780ef001a2fbc0168bf30206010402786010bfe00c40c7811d00221f340428883006e14942f28c170a5e16046068451017218f42d84037801a43945f7402d8002304401b8be70ad200b201bc001182200546058513182600345f7851717da03fc0b5842b181e010402786010bfa037c0d28291023a2fac3e280e9119a1fcc0238285041207d48bb8c01083a33ac60c402d8002304400a8c0b0a2e2fb4018842b181e00345f78041009e2f8c2c790ef25f611cc1048beb01b200b4606840f23c2016a016d04b1e461b042f284c0800300dc5fd8c0f002a302c02c8bed0a3200dc5fd8c0f00b22fb40b1841b002a302c0068bef009e2f8c609802d0002040c5f9924b0a220bbc01f855f133a1494294852b025a1d2460b8c0d08420f548258f23009200e42e48c6b156e2afc89483ed0b420ba201fc41b002a302c0068bef0082013c435886d10e221147b8884900563034210803f0a9e35d45f380d101ea03a422e8f3118062fac26982ad015d00fe43987ef10ea00345f78041009e1804104806503a603945ff8227180500b6607841b001a2fbc0168beb149e00345f78529007e305a016cc0f006e2fec02c8bed083600345f7802d00c2293c01b8bfb005e2f9c077803317fe058c2ad8015181600345f7852b181a35d4464822704523064379876319fa300a030c0d9002a302c0068bef0082013c30085ff0f3201cc3e8848f092604c46068525209500b602c8bed0836156c00a8c0b001a2fbc5f18085010e022c5f38bf3020e4bec900802d08a20f9c1f1847f149e259412385251db2303202cc015181600345f78041006203fc0308c1700b21494295803f181a2fac210904b079612b406c848f00e6021c0458be717e64bec90085c91c3d01ce30085ff0f7501660068bef08360162030c00d17de03fc20d8529149d)))) (q (q (q (ReplayFast.packedGroup 6 0x45cc32b90db0ee61dbc3b889b9006e4bf4007c78f139d00260018bf721dd00162b484d68007000c626802f17ee00c44ad8d410082001407481630012362c0078d9501ba08341e183bf1b3a369c0a5831f04ba00ac6c38025050a43240638013004236c409486d905de3b9a012d027055e102c4078281104608ac1a5874d1b79004e24785ef094e00fc6da400f878a0012004c3c501d2058c5fb895b1a820104626802f1b2a03740078db1002636d40278dbd083a00240a583c31b39004e0178bf712b6350407481631b2a03740078db10082053420d8009132233ac2138dad1b5e116c1e791c2801336c46ca8dbd0a0a086c0048f5b050a123c864400f8082179c2f782bf1b7636d46de814d0a5232ca002c00300622fdc4ad8d41189a36045d0800505de0c441868d871b3a009400782a312820c748048db1042a036c0a48041005e2fdc8c7841b0069003e012800300622e84002830d1b3a0c446c3821505de36045fb895b1a8231340078db1002600cc01acdb50612085406d8149008200bc8c7840f083a36bc6de82a30a7a0b2a009c003001e36c40128031174200141868d9d0622361c10a82ef189a360406d8bf712b635040a48041005e0c741518035004606fc06380eb176a096c00981cf1b6a1fa428b829d1b5900d60018db11b0231340178cbb20862ed46de850504b610747dc400f804a000c0188ba1000a0c346ce83111b0e08545fb895b01da129c007831d0546031c0118207247e4d12007cd41095236ec2538daf0a5e03b42478c4d1b02036c0a48033001e36d42098167009e36f2012c00300622e84002830d1b3a0c446c382ef189a36045fb895b1a8205240208d8b063e00946da8309006a00ec6d884a9094e36ec6d7852f026a209c3eb403b8076105428b8dac8077085406d802f231d00d60e08d41063e08546c080db0292010401d8db1006a103c20a8daf1b5a14f4825403b9a820c7c6c09009050a00ec48340259a82362c18f8215189a360406d8149008200bc01980431b6203b48048285120e1fcc3cd840b019240240128099012e0112021c1c1042a106c01ac1f311e20a147a78d94806731346c080db1a820524020802f091e22846d784a7096a36c46dd805d065500160018c4d1b02036c5d0803117ee256c6a0802f000a00940108099012e40940948d9d00fe059c6da80330086362c18f803517ee256c6a08149008231740228db116c62e9c29284011b5d01160208bf7174e36bc8f284030a4a1b0c30e87ab0cfa105c3018dac808700c40018ba1000a00848128d9d006604a40b38db500fa36045fb895b1a82010c1518c5c8087008c62680db005e123c037801303fe36c418e84a7007f22846d74035891e004c4508db1094e36ba019c20f042a08646c58d8704de3652002c003189a360406d803117ee256c6a0802f000a40940948d9d00ee059c06480c71b6a00cc10782191b160a5c6ca4033802636c44878ba71b5d004e0a4804108362e9c3d58daf0a5212d46dd4005800a477c2fd8003000a477c6d88029189a360406d8ba117ee00c418485390a2e36b420a845b002636bc8f4883b10be0bac2678d95091e3ce2009c4252311001601880fd000631346c080db17ee256c6a08149008200bc6dd85f502ce145c6d685690bee33940098daf04121034297929a800700fc5d083bb007e2df45fe8ba10062010c338867312b6014c081814b006a0a645da8c270432000c63b80510bf6142c18485990066149429c853d0b5a01142488131081e00143ea40338302176c2d64003807e0a645da8219184e00c45fe895b00a6052c08180ed2012032414282a3004a015c18f8033180a000c0228ce5241e149430981330ff207e2001c9292466000c95c4033807e00c45fe895b00a640241518057063e03b4064808500420a646138bb50296040c0208ba102ce04a4188812f0066015201ac03f16fa00c45fe804312b6014c0a581030ce219b45d0848f006a14942e685ad02621f543ec883d106a171402d84a709b613542a8922b008a145c48682e91bd2325c05480aa80b717342f984b3097500d6018803f17fa2df44ad80530296018401a84b50bed00d601f804316fa00c45fe895b00a6052c0308c7700b64abc24780410ce219b45d084bb008a16e420780630a56301428b805f030a325c01a8829077a2ed202fcb7d1742317c01780df089249d402f8cc880c700fc0188bfd12b6014c0a58103081e2bec57881310faa20f48e283fb07a20f4c4e34061806200fc5fe895b00b6014c08184a70952136c02285ad0a5e2bec0988af50fb221d43c887b115ee15cc602405b891e00fc029810317fa2e8401887810ba201442d684a7008a14bc8678130808b37ac0c28c9c8067085401987d10faa1f3c7b887df1e62102c02284eb08a2464c0db8c5e808b43f48fa4043808600fc5fe8ba1006208e402280518bee1e1c18485fa808b00fc5fe8043047217dc01f8bfd008a08cc9204045807e2df402185fb007e31dc14c8bb500622ff44ad80531742142c18485390bb6166436c86771846033c1518057063e2d9a021c03f16fa2ff45d0804300a213cc02282a1132e1892021c03f17fa010c02885fa8087123c01f8bfd174200c4184833d0e721d0c19f805700a6010c107814b0a2e014463b8045096212d425c82a1052633a46208ebb176a) (ReplayFast.packedGroup 6 0x244a036c5730ac501ae003856280b715bc2b1403d8032021c00c803d18e60b7400c803d00b6340c1c2810700d602540bd8ea7075e4082035c2dd003200f43798c2500b6059c039851501f617dc16e80191a060e1404787732732145c28a86f3184614d4035915d268e01b412980b90d26400a039c0470b0e34aa036c61f081101ae37985db1e1243fc372405b85ba006401e86f31a060e14611877300b601ac7aa85f70a0e3c2487f871480d7006401e86f300b615a41bc88fc80b7006401e8d03076215a416e86f31276309418a816d008e0c6402d838500d6006c03684f70bb61aec47e406d83521484301801680d70ebc2b48c230ee63d542fb933b0a0e16cc8108f09035203ec35b8274807b00642118086805f1dcc7f080ed049a01ca00cc2dd0032098c18a401980320b74017835f00220c4c2f381d700d500be01781630ab100be00c8f35076202cc3b982630ac600f42ac83cd00da048437086e7013500b61b0835f008d006606383b101920eb419b83af1e6a031405982dd09b6139c27182630ac61864804818120c60c4c1e280150502039c866820904564dac34d8385003200b47158cab1cde39cc0a68075005e3642064c4db0bb5031e06382dd01920e141d68fcd0166033400885e70bda136c26b40cd818e1562064c0c70c160b7433c8673018e4dcc06680f70786032402340cd85ba031c0088558819319e4339831304561bb2063c361024e2cda062c0c506ce418c0b1805a818b0d8c06280f700b5031605985850ec502ce16e80b3062a05b418c82290ab102ce0b380b30ab103061188d2a8173049428b82f681670b742f78010816310042038503209a060203dc07b207216d403dcaab162a1e042be8b4701064d0c03d80b10e021c941d68e3d159902c658a83990e361e045a3808326862bac05c8b1b119644e456e84e3266209f403e8c23152e02cc05883270fb6381c6638acc81732bac21d8781162a168c3b48a8300d24d643448acd11a6232c43b85830e063cdc1d78cec815f168c02440ab8b521dc42b485c70216140c002906912c2421c09b85f2814b02243b140a3a09a1764711409f854e34bc0d28c92812f19b45c340459a2a32040d18ccc802b00540f08096802b00ec1248015070a1c3c94287730cb2441c04b809f008a0a0204fc6071309005689992fb0076005404f81150a3d027e89980ef011e024c0bd403b878600ec04bc699249d00ee2b9816b075a44cc1248773013a00ec9428385076217bc2f5870f26b61bcc720809f0e42025c0c6409fa6b634da01dd13325f6027499485eb07520ec401d409d84560a0a045c08b15c102660bb8444812f27bc5bd936516f102467aa8c7881070ef404b83c50592024424b81670ae2020a04bc2cd078a025c04885fb0ab20b2437384e3246e1b8404c83c5092e0f941e3887f02de043404e837e81330b341e28097012217ec2ac86e109c60b2491b86e702460ef45d0887f0135025e04883c50be902461e28423034d019e0e28b188083041c40a8980805b00b41df8d60805b0e1c0338c3d078a356408383c30122357c016804080cf0f14925920125f600542f2806680830f146ac825d013100b61df8d610082357c0178cb901a600b46a9809f1ad6086412e80970565027e92582ef02c617bc07b82bf18b235ba04cc3c51ab2086465c80d7055e202c3dc8902812f20347b88813005e32e40209197087a358c28b8d6e812303a46ed400f877e024429185710ad215cc2f2900d1332270c04b878b0cee3a8c7fc800e812f025c04885230ae217bc2b485730bca05ac1e2900d1332270c3798c231a063a8c007817d037a011c1e183af075a08ac32188cd11fe469c155848103021a744c58be116562c7c1a38b32812f148c806803b8ae62d1a019c7ad038d003e2f785e5078a003c3b983850ce619e46818e2504921e2c9648033007d003e2f785e502d6025c0de8047001e182402189f7168d003e1e285e50bde06f40c088810132003c930906b2199003e01d800f1b5102661e2866d0cf219dc9388e070086008490f8ed5027a08a411583430de61c8468740979e4a3fd4003878b273641bc4e792711b52369c6d18da109222e8a048c5230ae226644e185210e2205ac0de804706be0efc0fe408b95aa16f456b40899312021c27484e7003901060208e0a810f069c2fd408583ce17da040ca8714fa16f453d4071a11201c2033c4f90d3e400c033824b08de04942fc40678d3e400c13d827f03be02c40598067046901fe3c68aaa80e316cc7b1836b0b2e3904038407d837606f41e285dd0de501ee58b9311160101de31692490c5101ce06686bb1d75016e02d8dd480e301ec251406f8ede0d6a022c081008901a62d1806880cb142c60e40638e5a027a030c1550c61017e0788cbc80bb09ac5b2405b878a0b3c16683c106e2069c139876280af1a4424140558a8216443b140538bbe1d8a028c58d0a8217c2022c3eb23a2183a021c6cf219a00fe048865c807728c452093650f222aac1c58b9e807300dc3c98cd6801f26e40078036806b15e4327876280672c9418087910f1e2aac1ca8b3e806300c41c9838f167900c6596839b173500ae3988324804b04ec0a08501021e25ea006c5cf0019004e3b687730ede1dc45fb89b9006e1e3c01c801f139d0026084843e8007002400191b121de)) (q (ReplayFast.packedGroup 6 0x12049388e2520d6236c04e86d3139e04c46d44009878a1a7c2f2803b00820f0c2858ea10bd617bc1dc876f000e41340a78fc90486273c00481310ae605546cc40098d3e400c0ef827922260022001c00325f60efc0b180b7004204a46bd85150046113486685e50ae215cc023802d0056077c1a882fb243e444c587878b01a205fc07783b880070efc28581630bde0f0c2f585e50a2e15c402380331a06308c7a486f30b26013c11580810006262c53b40038a1617942f78c230b26022c04883b11e4a0edc0be9113000604e47078a8a81031a744ab80a3010204cc1d88f2502fa016488981391b4d00ce0b185eb0ae2011c2b985170bde0efc019822b04f200ac56d89571502028e05489d912ea09646488459191500ce2b9802b0bd615cc2b885170bca0f0c2f783bf0a162c3c01981070b860dbc1d8913301321a746a2810907362cc2019c5e50bd617bc2ca80330006028c82683b708964322019c1350065028e222845f027900ce01980a3088a1a7456d403395d211c469080b1209a1a74019408d937e120404691fa821f00ac0f6810e82ab27bc554411fa43e09e485482c5262610c408f415382a6009c02441538c320f0c7954151957e046c3c68aba829f1ae405d86f081a3403406840e1a01a0382033d00d00cd0536806853280674034019414ba01a3f620a4d00d19d902468068090808740340214147a01a061a01bd00d006d00c68068030828b40342874143a01a2e120a0d00d05e5029e80680a6827f403469b413da01a2c8a09dd00d093904e680683da826f40345184135a01a31e2099d00d132504c6806906e825f4034592412da01a2d72092d00d15f1048e8068aec823b403454c411ba01a2af208bd00d163104568068ace822740345854111a01a2c42087d00d17a1043680683aa821740345564109a01a2ec2082d00d15bd040e8068a84820340349bc40ff91820122012d0d1065e42aa006c00d02ba0ed401240fd82d6013a078c4e30d7241ac1178f2880f340dc001405b95061e345434053891e014c02d8bad0d8e01e401583b500f501e68068aff1622273c56580f11529016e806805302fa123c013807900f6016a07bd00d190501ee01383c880f34294806805302fa009c02dcb4700f6016c6dd861900f9016e80689b9006e1e3466b4053876201e401380f70ade016c0dd81bd0786014a07bd00d168e020c97b4079875e0ec424783ad201a009c03c807b01ee42541ce8b4701f7006403e40f7a01a432401380f702be33b207bd00d078a0efc6698015030d01ee013862a80f3081c1028023249a491c03c83bf073a0e7c4d880b5186d00a6806927c802721fc009402781ee1fdc01385cf0b9a00a4575878d15dd00a680680270b8e173c07b87f7053e168c0148ced09f616e421d80eb00f61e3407d83ad007a2afc5578dcf07320b542b4894f15c241a4343865a81f7168c4dc8ad101e30e4c11f8eb306e901ee58b807b007a335c5668393106500f61ce803c81df4d941df83af08f22e72014c5cf005203ba076c2f9160900a601385cf0b9a171c2dc87f726620ecc1d78c451a2210dc343829f00522c5c4dc8ad10e2e2daa014c78d12b22b32013d00d0b8e2c0c80680f70b9e173427d85c701da2bb40788b190e3e15a4014894f18f2009c83440f78b9e03be07780d881eb403458140f38a962b82078d00d01de2c52014d00d0b9e2c64077874518a21d045858abd0ad22c542e68aed0b8e03b45a3900d1606253c63c932f0e3e4cf412088e111be1c1c93f4027a01a15a401384c7010610ec35884fb0b8e16e401483cd20c24cf400988e112b6216c98f908c805313a427385690b82098c81281650b0e268c8438029251e154c84640efa01a173427d856f0e6e1efc823909f2056421c6d9908c81db40342f280eb162200ac39b83c30ec103ae2f3807c8017391c6688d2d1ac2002c72240e995022b2c55482d7222d039e86c892e81cb1bc487b851c81c700ac58740518bee17c46118d3302d6014206ac16709b1031e08585c701aa031a070cb0313ae2c6206dc52915a903361f48651050100e61e18fd6805700e406d80cd0a4a001c0158b0107621382015c03901b600ac1da8aba805700e407080db019a1a040158aeb087616ec1d88acd12b20122069ce3d009100ae2be80d30072038406d8a97019a1494003911f0a8a2c241d883bf03e22b340be819505b208fc0b983931c7a00ac2948da481a70edc06d40cd81b60edc01c8a9701b600e40668aeb0bb22bda066c0db00720ed455d80e101b6038c1da80e5019a448c35486810eca00e45668b0101a62c22072c03915ed038e1d880da81c300e406fd00d1629037625b80b881b71b2c06cd00d168d00e63c88793201a2c6401c85cf01b500e6806879301b20dbc1da8447157a41341db8b0b15324c1c0ca84e10071036e3c9900d15f203641da8abd0b9617445818aed076e2a6411f8dd7009103663c980d7a01a14c2035c0cd0b9601aa06ac71305ca044c2bb40d3887608fc1c140d197122f7a066c0cd0ad216a42e385030ba613f498e8551241e17c2066c6cb0b52171c89585d30216113c8c584691f9902e62e387710ad23a9c2d480b90009031e3a28f7e818b172c26e92528173256c834847a816718e475c864b0b8102561b885f4811f273c6d44075871200043d14073a5ee) (ReplayFast.packedGroup 6 0x45c0a580ab01c102b6085804f0d26001c00e80df0c5e1dcc1d68249075e333c0a88149072e044c35b892f24c1013e02780670239013e0818007022e007406f871f007618bc14286b3046e013c0858077022a01240a080af217e3a6447088dd01ea224441580dd258a049405686b70d76044c4678096815b001c08b906b020a22bc04b84db0b9202b2057c007022e16e405786bb09b602b2057c14b01ba0382056cc2320d6041418b8f5501e900de5d2814908ca00f48eb83cd073e02b408b86b3006d02b602481b3007a1dcc5d2814902a20c9c2fb802725ee1a343a38fb11bf2025c5bf8dcf0f1a2dc457b40a38b4a012204ec48515a1019e00e8007075e0ecc07b404f806e007406f871905de001c06c8103022e1c7c0248147009e019c1e6834506aa0d5c1d68559022a1bcc04387532469019e1e181bb037a01f42ee85ef07b1013e17783ad021900de081811d003a001c08d80f7006e013c03b8067021501de1ce80fb0079019e003801d022e08dc06f876725ee044c2fe8397196218bc40e84af2652025c9448104809f00dc01dc083009100de003801d01b100a61cf803a803b15cc00e802923f21d8c1e18087034e1e0a014c64f00390086753809c803b007484f811a803b013c089801d1fae049400381170ec618bc010866311c22244467809711ba21e40148651024a03d42778037020a0c8c0244029803a3f5c0928007022e013c08987630042198c31788e11122233c75380968043001c08b80671d4e052a00ec31d000e045c0278113068a0d8c1b4836b003a042c16a80290c5e3d0c08e80770042237c40d812a80430da40038117009e044c39380210112044203bc2bd0c5e001c08b804f02261aac393812500ee371c010814b02221aec0614077800e045c35588e111ba224441588cf26da025c0f4807680530d8c08582d5003a0da41a2831d000e045c02781130e4e1d7439b80a50222008446f88dd103620ac19081e90052027403bc2b7075e040c91a8114809f1cd431d875c806f0a0480f40218d4a1e142dc82810ac5001e0108111076e00ac01b8145000e013c08940078042044401583b7006e01dc278810b000e1b54399811d076a046c16a8f43068a1d8203bc3b500ee044c2ec8021022200ac1db80370daa047408d8fa306ba224c42e888d00ee044c2fe85d9012e008408880370db21b441db811d0d5216e42ea80f50ed210ec1438e7e80ef0084088802b076e00dc0a2804f8d7e0ed478a4037804204440158733076e047401b875d0ebe3e4c00383450236013c089925d01ad013e399876f2532189c82681cb0a8500de3178021022200ac39983b7023a1aa43b783b11fea0f5c02783b5022a422c4758125023604b411f834507860664398925b0ac6044c0f487890c5a097c03b402183d600dc7d48ea7020a0ec4010403787622eb409280f509de012435c8115006e0ed41db80bb023604748358ef70b120412010c097086e00ac08886b9022a1dac06f868d076a0edc08d811d01761ad497b86ed022618bc1cb80bf02161a2c45a8102800b008424785690092009c04180a701461bcc30c8004814f029c2fa40a3804201ee0dd81bd0bb90086247808b01b23eec03d8048800b00842b490690092009c09a801312b6001204ec02b012e027409281170296028c08284c9086e1a0c3b380ad20561cd408986ff08a502b62b98097020a10dc08b814b024a18bc10081130e6a41247b183a70ac615242ed40a3805615cc2d985af201e176c06685f4813b1e3c004c0090b661b2c06c83ef012e16bc5828afb0bb606042d98b0d08120fcc0578e648013025c3c78ae1086e1b2c158809d0d021a9c02485a50012060458292030f2621f43d080e310b623542b98499207a0fcc1bd8aae80131e3c57080490b4a1b2c04e80970b5203642b98fbb0a92413c23d8b0d08120f741f98009111e16e4056409d8f1e2bea04bc123012e2bbc3c6878f15d62ba42b986490149025e1da8097013a2ba478b8ae3156a048c3b283b701760ec40f58a8d20d62b0c5758ad305b208fc38b86870146413457386af01622b949298f5502e215b499a40b189de10e41c040a3824616e42e580d315c9027655a80971e2e2b8c091802b076e0ec4809936109e22a3456185b900362b94550838d0e36121c6dc8ae707de2b4a04bc6b90f122ba401583d7011f21542b1408d8ad2411c27a85550b55022e2e78569001a158a040c73906b20e9489683530af20e82012c2db0e720d640128342809f15bc01640418d260b247d882450d7a2dcc51a90a304d202cc974403395fe167c56d402d801a07ea011c6bd0d26091445f892f0571008606380b8801300246b785271ae100260048e6f0a5e398a004c52720cd000e0de80490bd617bc1e280030012145c046400982c60efc1e183c50006142c2f28ea10bd617bc0048571008e145c2b9848124e2389490088f320d6008404e830b070a008c36980070581008e01889cf1a4a2c3a010c5eb077e058c1e280030bde0f0c0048571008e145c24080b50886120c938906b11e648042f286090a163a84654911300ca1e2c1dc8181012e03f43698031011d00260b180090ae2011a004c3bf078a000c34f85eb0bde00840048a35043e145c938933680430efc1e280030d3e179401d804123fa142c75085eb0bde0ed41a885170582))) (q (q (ReplayFast.packedGroup 6 0x200444f826504c202840e687af0d46115c03a8ae1086a4afc34b862f09ca122200cc0bb05860ad416383b901b20dc484f40178176040409c82c901b200743c79079159500561de83c1024e0c6a007cf1d0629002e00280d8800715cc001802b0015000e2f58569000600540248571050206f42f285ef078a05ac02886f31d4608ac0be83bf04aa42a409c8043001e03c4160400b8ae20a0400a85690092000c0de85e50bd6005c00583bf001f393c697809f031e024c0be8da8801700542b48003009215c414080170bd6003c28481bd0bca17bc009904d076a0edc1df8d0d2196002c08885a30b4a2bfc7908ada801701e40054017826e259c0184013888a3a3400940158ad20efc1e18003166e0f1401483b1037a17942f58049002a47fc86680930582051c6d48de51c9d00562f583c3078a17bc2f281bd06de0ec40148003166e0ebc00b8281009215cc0158019206e01f400a813b013204bc1128cd28033051c01f40178af210cc612813f002b005402291ff0e41005604c8b0f025e3512009c25116250016009801b0092004c3468f95095e025c00b8023002a00dc04192f7075a00140a14015804601dc00b80670e3600bc3c68015070e0e7c00f8a82802b004c01d86f3002a008c03b801700ce00bc3c680130d1a3e540a484af012e4bdc1e683ad1612054c0a8897715ed00560118077002e019c38d83c500fa179c02483990032016c1cf8014805f00ec00b8117006e2b843438013095e025c21b8b170e2e008c37984c70092169481e839911a600644298a87093e11aa011c037002612bc04b80170d1a3e540a4802f00764bdc01e8117162e2b8458687170bfa008a01ec0130d1a3e54257803b002e00bc01b8149012e0104025803d078601241df804d0f1a0f641c5810a809b037c0378adc80971bcc273868d095e098c30680490c32078c14080a7079a009c2ed8311196d0106009868d1f2a12bc01d86f3201213a499a8037002e05242f785e90bc600f444a82630c1a012405e83cd062201cc0488c47097e0a243bd403d80764bdc00b80130d1a3e540a4802f047e1dac01b84af012e00f407980670f1a429c21b8687193e2c2201ec01300761bcc27484e7002e00bc3468f95029212bc06f80f7021602ac38f85c11fee1f6a01bc01300764ca2017c09d0229008e7888048803f012400cc0170026020c00c86f2803715cc052401780261ae405d91b8802718bc01d804f0026005c00f86b9076a41ac1db801b158229d45448ab125ee31cc56484db0bfa1abc7d18097111a10dc4a8401b803e00ec35c801b0aea193422a401b803e0edc01d86490d7241ac00b8013009e006c53b8a8314de1a1c38b804909c204cc02c900a8037007c01d86490d7241ac3b780170026013c317801b0dc6316c30c804909c205f401183bf077617d45be8c2f0b721d3c0348b0080370e441db86b91e2e41ac1da83a3009213840d690cb219a0efc0be81350046006c826802f00d205cc66e81ab01b634f2017caf116022adc57e8a910e2e0b6435781f100c6207a011c1350722324423c80a915ad007e024804f0c92007c033871b002e0274009805b04760e44344803b0032308c4aa859d0b4a405c079401f802e1924027809d0026016c11d8391007618bc97b868d0c9a192c7d88281012e0c9c024801f0292008c61180370bf617dc1a7855b0b72009c01784cb01e6015c30385170f5100be37c8717161221a457b40238d121d9426384e3003203cc37b877725ea213c74d401f802e19243468049009e0274009805b04760e449988f2701e6131c00c85a508ce1bec89040198d12131c27184db01e6025c2d282671d35005e324803b0762005c1d6807d006d005e1d886490026013c01d84e301e60ebc0a48019075a005a00cc6e3005e13a427381bb0bda01244c885a5077e00645388e0e802f013c32483b1064e1b7427180130ee61b8c27487dd003e158c024804d00ca059c2b480170e8d007e0278649076200f4033871b064e136c04b86e3075e052435a84e301e61a1c36e80130ee613a43ee85b90046028c00f4023807a1b7427180130ee61b8c27487dd0762192401d83cd02a6336c064906d01fd007e392838706fa0eec3bc804911962df446c87851b9d004e01d8693002607ac7dd801f131201041e6839f07721af445f802307fe012a020c75b0111004e349803b00261dcc1d883ad073e333c9288041006e1b7402e4037806e021a020c03b00260e7c0758014802701ec45a803b1392025c349804f00820e1c02480610d7a22fc99880e5098e0ecc1db8d1102a2027403386870b4a10dc89c82d90e36004c46988d11196008c42988171d4a073423592a920e90186020804f00c2027402788b500ce052401d89c9012e0c9c024838700de03cc853882d102e0b5c38d81da80df1a1c2d284cb01961c5c555406180820124349803b1392095c365876f0d720ed47688e851e2e01bc06780e5077611ec03f92f1222a08ac2ac857509c2018203fc04903263194030d061026a2ed45be80611989010645a804f00760f34020807f0d720ed47688f1703ba475c66d85230c0e0bea03fc345013a05241dc8357023e073445d806780fe2aba027c01d009e019c00381e5225e03da033c04f007627240038117003a037c38f810b015a045403381490156374402440ab800e) (ReplayFast.packedGroup 5 0x1e0018fbb00550016003801d0015000e0028002801f1b2c00740118d960352007c0ed01e9003600684c48007004400181110eca025c009878101160ec49cb911f223a2bd45658ab9160e2c3c27782d90e2e003c2b0874d0e11004e00880972032004c56583ad01b2044456d8687000615f4019801315962c4c008809705fe2bd404c90070f4223544718049207a2aa46b383af0ca5004e5898011012e000c06c8fbb15720b6417f8af50b160122008c0030222004456580131626022c57a83b50b762ae416c80d28027004456580030afa04442df80490b460e4c029909315e900461d88b13075a2ae439580030b7e15f408880490b46014c8d58af4801f2a541db8b1280072bfc009800307620362001c01100260c746878111002e00642e58f55086a16a428681710022005439d89fd01760edc001800f070e2b2c56d8b07152a0b643439168801f0444701800f15022b2c5838a95068a06d2001c5a90006031200cc5a90a1a27f42e58ea709ee4bec40a80850f3a23a2009caff0026005c0088af507622c4c75380970a922c1c4bb83af1529004e00987ff15fd004e57f80170022044457a8b13159613dc2d48ea70ae632dc39882d900264c8404b81190f0a238446f8891102e006c1a2836300322aa200dcf631fe21cd431788cf160d006638d838d05f9005e00d83b10032005c087401b8116005c008831d06e6006600b8a590ad63f5c1e18027014d005e008831d017100562e584632235004655c83b5162604447dd9364800300041e6400f80220f32000c3c507820ef40008011059a108c04385590c32049c0074011803e00041de83c1078a006c00b80f90c32004415d829b00aa0dc404a80152112326c3b1870b02420124302805f01362e82008c01701f2006c00f8001077a0f041e2921d05a234c40084017802e000400d909501760ef41e083c5010e15ec2bc82bd077232a400c8024802f0f1400d801f075e0f0400b401f856a000405d801b010207941dc401b8176036200cc7af1225005e0a6921d1fe1000605d803b01b20f1400e840500020ebc1d683c10552005c16182c706ee02541b884c70b721d8c31780190f1e2ae454a872b0d661e1447088911f461ebc583401996262afc54d86810d521b6c4588eff1f461ebc5864017877a02ec01d80d9078a101400083af078215cc1b24001877a005c00080bb07820f1415480d9003a1d94202801900361e3c5408acb155203a4344823b0e360b5c417882d1e8a3d0440088e504ca1ebc58386ab0e4e198c22b88a7117a16e42bf8adb09da3a8457f401b8eca00045438aaf15a22c4c344871b05ae08ec91a8f41105e)) (q (ReplayFast.packedGroup 3 0x1240be80091c8201c4008400983420f94136827701cd001e000800307ae179c04740018006001c000800f01720082000c00500061e3c0038abf00561a040008aaf00122bec39884ef0092168c47c85fd161a18ec2664009800a000c3c7800915a200ac3b9815f1fae3e5c111808c8013012400280030f1e0004557838d000e2afc16a802b0d02168c81e8173119621dc752907f113616e4334806d13ca00e457d40018afa0014001878f000e2afc015909506c62bec0248d6700123fc4586862f00022b444dc9305153640648a48ae10d0a2a1a000c00300560d8c7f88f630e1e0e7490480010182049c0de8035008d) (ReplayFast.packedGroup 2 0x600ac000800b000a001c1da85630f12000c035802d09e2002430c83b10ede01245b2810d02fa2e82002c001001600b400283a307863fcc01580028017000c223800080130004001802b07ae0ed400385630f1201ac30c800d09e2447439983b10ede))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26533 : (runProg 6 (evenMask 217) (s26533,get4 s26533 0) p26533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26533 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z4725,Z966,Z966⟩,⟨Z1813,Z6409,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7509,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3741,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z4917 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1970,Z6827,Z1970,Z1970⟩,(R u53 Z2755 53)⟩,⟨⟨(R u1 Z392 1),(R Z4018 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z5033 u15 15) u79 79),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z7072,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z650 u78 78),Z4234,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u95 Z1485 95),Z5476,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2299,Z7303,Z2299,Z2299⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z6725,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z7661,Z2648,Z2648⟩⟩,⟨⟨Z228,Z3801,Z228,Z228⟩,⟨(R u95 Z1169 95),(R (R Z4941 u15 15) u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2007,Z6871,Z2007,Z2007⟩,Z2806⟩,⟨⟨Z469,(R (R Z4063 u15 15) u79 79),Z469,Z469⟩,⟨(R Z1363 u31 31),Z5077,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7122,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 Z3001 57)⟩,⟨⟨Z668,Z4325,Z668,Z668⟩,⟨(R u96 Z1530 96),Z5586,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2357,Z7355,Z2357,Z2357⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4822 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6764,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,Z7730,Z2698,Z2698⟩⟩,⟨⟨(R Z303 u15 15),Z3854,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1218,(R (R Z4967 u15 15) u79 79),Z1218,Z1218⟩,⟨Z2027,Z6936,Z2027,Z2027⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z544 u79 79),(R (R Z4109 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,Z5191,Z1387,Z1387⟩,⟨Z2225,Z7184,Z2225,Z2225⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5745,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2418,Z7400,Z2418,Z2418⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3691,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨Z1943,Z6790,Z1943,Z1943⟩,⟨(R u53 Z2728 53),Z7821,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2067 112),Z7032,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2895⟩,⟨⟨(R u68 Z581 68),Z4170,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),Z5337,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2265 u42 42) u48 48),Z7253,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u114 Z903 114),Z4607,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5872,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u112 Z2484 112),Z7447,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R (R Z4733 u15 15) u78 78) u79 79),Z970,Z970⟩,⟨Z1817,Z6493,Z1817,Z1817⟩,⟨(R u114 Z2605 114),Z7528,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3757,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z4923 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1974,Z6836,Z1974,Z1974⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z421 65),(R Z4035 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,(R (R Z5048 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u106 Z2164 106),Z7079,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2929 57)⟩,⟨⟨Z656,Z4246,Z656,Z656⟩,⟨Z1505,Z5504,Z1505,Z1505⟩,⟨Z2320,Z7321,Z2320,Z2320⟩,(R u95 Z3257 95)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4763 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z6734,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2661 u113 113),Z7675,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z248,Z3808,Z248,Z248⟩,⟨Z1182,(R (R Z4948 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2012,Z6876,Z2012,Z2012⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z487 u78 78),(R (R Z4077 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1370,Z5087,Z1370,Z1370⟩,⟨Z2196,Z7131,Z2196,Z2196⟩,(R u57 Z3011 57)⟩,⟨⟨Z672,Z4362,Z672,Z672⟩,⟨(R u96 Z1541 96),Z5678,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7359,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4847 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z6773,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u114 Z2703 114),Z7757,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z329 u79 79),Z3868,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1223 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2033,Z6953,Z2033,Z2033⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z551 4),(R (R Z4114 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),Z5256,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2232,Z7195,Z2232,Z2232⟩,Z3052⟩,⟨⟨(R u65 Z849 65),Z4508,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1646 96),Z5809,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z7413,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z4901 u78 78),Z1105,Z1105⟩,⟨Z1947,Z6802,Z1947,Z1947⟩,⟨(R u53 Z2735 53),Z7837,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3930,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5008 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2076 112),Z7048,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2904⟩,⟨⟨(R u68 Z589 68),Z4178,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),Z5361,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7275,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z917,Z4618,Z917,Z917⟩,⟨(R u114 Z1750 114),Z6016,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2491 112),Z7464,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z6549,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7594,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R Z4929 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1982,Z6844,Z1982,Z1982⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R (R Z5052 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u106 Z2171 106),Z7097,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2940 121)⟩,⟨⟨Z660,Z4269,Z660,Z660⟩,⟨Z1509,Z5539,Z1509,Z1509⟩,⟨Z2336,Z7337,Z2336,Z2336⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4795 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z6742,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z7690,Z2671,Z2671⟩⟩,⟨⟨Z264,Z3828,Z264,Z264⟩,⟨(R Z1207 u32 32),(R (R Z4952 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2018,Z6889,Z2018,Z2018⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z515 u15 15),(R (R Z4088 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨Z2210,Z7135,Z2210,Z2210⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4407,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5703,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u106 Z2380 106),Z7384,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3674,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),(R Z4858 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨(R u114 Z2707 114),Z7764,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1231,(R (R Z4978 u15 15) u79 79),Z1231,Z1231⟩,⟨(R Z2055 u48 48),Z6997,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u64 Z2874 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4118 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,Z5305,Z1422,Z1422⟩,⟨Z2237,Z7212,Z2237,Z2237⟩,Z3072⟩,⟨⟨(R Z887 u50 50),Z4538,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u1 Z1672 1),Z5833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2435 112),Z7427,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R Z4905 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1954,Z6812,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z7846,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3986 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5021 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2100 57),Z7058,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2909 u128 128)⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨(R Z1469 u31 31),Z5388,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7287,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z935,Z4646,Z935,Z935⟩,⟨Z1771,Z6224,Z1771,Z1771⟩,⟨(R (R u112 Z2501 112) u128 128),Z7477,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z6561,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z7646,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3794,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u95 Z1163 95),(R (R Z4935 u15 15) u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z1998,Z6860,Z1998,Z1998⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z440,(R (R Z4058 u15 15) u79 79),Z440,Z440⟩,⟨(R Z1339 u122 122),(R (R Z5056 u15 15) u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2180 106),Z7112,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z2950 57)⟩,⟨⟨Z664,Z4310,Z664,Z664⟩,⟨Z1519,Z5564,Z1519,Z1519⟩,⟨Z2346,Z7343,Z2346,Z2346⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4804 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),Z6746,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2693 114),Z7694,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z277,Z3833,Z277,Z277⟩,⟨Z1212,(R (R Z4962 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2023,Z6913,Z2023,Z2023⟩,(R u117 Z2834 117)⟩,⟨⟨Z535,(R (R Z4104 u15 15) u79 79),Z535,Z535⟩,⟨Z1381,Z5163,Z1381,Z1381⟩,⟨Z2221,Z7168,Z2221,Z2221⟩,(R u121 Z3029 121)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4469,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5707,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2401,Z7390,Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z4879 u78 78),Z1087,Z1087⟩,⟨Z1935,Z6783,Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z7800,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R (R Z4997 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2061 112),Z7013,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z566 4),Z4130,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1427 96),Z5311,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2241,Z7234,Z2241,Z2241⟩,Z3088⟩,⟨⟨Z895,Z4549,Z895,Z895⟩,⟨(R u65 Z1700 65),Z5837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z7434,Z2444,Z2444⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R (R Z4910 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1965,Z6821,Z1965,Z1965⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z379 68),(R Z3994 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1308,(R (R Z5027 u15 15) u79 79),Z1308,Z1308⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7065,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4197,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1473 u31 31),Z5413,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2285 112),Z7296,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3183⟩,⟨⟨Z942,Z4717,Z942,Z942⟩,⟨Z1789,Z6305,Z1789,Z1789⟩,⟨(R (R u112 Z2505 112) u128 128),Z7484,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,Z4726,Z967,Z967⟩,⟨Z1814,Z6453,Z1814,Z1814⟩,⟨(R u114 Z2598 114),Z7516,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3749,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R (R Z4918 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1971,Z6829,Z1971,Z1971⟩,(R u53 Z2756 53)⟩,⟨⟨(R u1 Z398 1),(R Z4030 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5034 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z7076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2926 57)⟩,⟨⟨Z653,Z4238,Z653,Z653⟩,⟨(R u95 Z1487 95),Z5479,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2316,Z7304,Z2316,Z2316⟩,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z6727,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z7663,Z2649,Z2649⟩⟩,⟨⟨Z230,Z3803,Z230,Z230⟩,⟨(R u95 Z1172 95),(R (R Z4943 u15 15) u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2008,Z6872,Z2008,Z2008⟩,(R u53 Z2807 53)⟩,⟨⟨(R u106 Z470 106),(R (R Z4064 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1364 u31 31),Z5079,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u106 Z2188 106) u122 122),Z7123,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 Z3002 57)⟩,⟨⟨Z669,Z4326,Z669,Z669⟩,⟨Z1531,Z5655,Z1531,Z1531⟩,⟨Z2358,Z7356,Z2358,Z2358⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4825 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6767,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,Z7743,Z2699,Z2699⟩⟩,⟨⟨Z317,Z3860,Z317,Z317⟩,⟨(R u96 Z1219 96),(R (R Z4968 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2028,Z6940,Z2028,Z2028⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z545 u79 79),(R (R Z4111 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z5192,Z1391,Z1391⟩,⟨Z2226,Z7185,Z2226,Z2226⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z840 65),Z4499,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5793,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7407,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3692,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,(R Z4897 u78 78),Z1099,Z1099⟩,⟨Z1944,Z6791,Z1944,Z1944⟩,⟨(R u53 Z2729 53),Z7823,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),(R (R Z5003 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2070 112),Z7038,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2897⟩,⟨⟨(R u68 Z583 68),Z4172,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1433 96),Z5338,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2266 u42 42),Z7268,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u114 Z905 114),Z4610,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u106 Z1743 106),Z5914,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u112 Z2485 112),Z7448,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6537,Z1818,Z1818⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7546,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3763,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1151 u31 31),(R (R Z4925 u15 15) u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1975,Z6840,Z1975,Z1975⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z422 65),(R Z4042 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5049 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u106 Z2166 106),Z7080,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2935 121)⟩,⟨⟨Z657,Z4249,Z657,Z657⟩,⟨Z1506,Z5505,Z1506,Z1506⟩,⟨Z2321,Z7328,Z2321,Z2321⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4765 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z6736,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2663 u113 113),Z7682,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z249,Z3809,Z249,Z249⟩,⟨Z1186,(R (R Z4949 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2013,Z6878,Z2013,Z2013⟩,(R u53 Z2817 53)⟩,⟨⟨Z493,(R (R Z4078 u15 15) u79 79),Z493,Z493⟩,⟨(R u95 Z1372 95),Z5090,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2198,Z7132,Z2198,Z2198⟩,(R u57 Z3012 57)⟩,⟨⟨Z676,Z4364,Z676,Z676⟩,⟨(R Z1551 u78 78),Z5684,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 Z2376 112),Z7360,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3649,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4848 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z6774,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2704 114),Z7759,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨Z1224,(R (R Z4975 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2036,Z6964,Z2036,Z2036⟩,Z2859⟩,⟨⟨(R u4 Z554 4),(R (R Z4115 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z5266,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2234,Z7197,Z2234,Z2234⟩,(R u64 Z3069 64)⟩,⟨⟨(R u65 Z851 65),Z4509,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1649 96),Z5812,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7419,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R Z4902 u78 78),Z1108,Z1108⟩,⟨Z1948,Z6803,Z1948,Z1948⟩,⟨(R u53 Z2736 53),Z7838,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3958,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5009 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z7053,Z2079,Z2079⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z590 68),Z4180,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),Z5370,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2271 106),Z7279,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z922,Z4633,Z922,Z922⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6061,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u112 Z2493 112),Z7470,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z6553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z7595,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z4932 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1984,Z6845,Z1984,Z1984⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z430 65),(R (R Z4053 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u122 122),(R (R Z5053 u15 15) u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2173 106),Z7103,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2944 121)⟩,⟨⟨Z661,Z4298,Z661,Z661⟩,⟨Z1510,Z5556,Z1510,Z1510⟩,⟨Z2342,Z7338,Z2342,Z2342⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R Z4796 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1864 68),Z6743,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z7691,Z2673,Z2673⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨(R Z1208 u32 32),(R (R Z4954 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2020,Z6891,Z2020,Z2020⟩,(R u53 Z2821 53)⟩,⟨⟨Z517,(R (R Z4089 u15 15) u79 79),Z517,Z517⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨Z2215,Z7159,Z2215,Z2215⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),Z4410,(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5704,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7386,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3675,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R Z4873 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,⟨Z2709,Z7766,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z4991 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2056 u48 48),Z6998,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z4120 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1424,Z5308,Z1424,Z1424⟩,⟨Z2238,Z7223,Z2238,Z2238⟩,Z3076⟩,⟨⟨(R Z888 u50 50),Z4542,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u1 Z1674 1),Z5834,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,Z7428,Z2438,Z2438⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z4906 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1957,Z6814,Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z7849,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3988 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R Z5024 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u57 Z2102 57),Z7062,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2910 u128 128)⟩,⟨⟨Z609,Z4189,Z609,Z609⟩,⟨(R Z1470 u31 31),Z5395,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7288,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z938,Z4694,Z938,Z938⟩,⟨Z1782,Z6253,Z1782,Z1782⟩,⟨(R u112 Z2502 112),Z7479,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z6713,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z7648,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3797,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u95 Z1164 95),(R (R Z4936 u15 15) u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2001,Z6863,Z2001,Z2001⟩,(R u117 Z2787 117)⟩,⟨⟨Z461,(R (R Z4059 u15 15) u79 79),Z461,Z461⟩,⟨(R Z1340 u122 122),Z5071,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7114,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u57 Z2953 57)⟩,⟨⟨Z665,Z4314,Z665,Z665⟩,⟨Z1520,Z5582,Z1520,Z1520⟩,⟨Z2347,Z7348,Z2347,Z2347⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4805 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6749,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 Z2694 114),Z7695,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3835,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z4963 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2024,Z6914,Z2024,Z2024⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z540 u79 79),(R (R Z4105 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u95 Z1384 95),Z5170,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2222,Z7173,Z2222,Z2222⟩,(R u121 Z3036 121)⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4478,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5723,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2412,Z7392,Z2412,Z2412⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z4880 u78 78),Z1088,Z1088⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7805,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),(R (R Z4998 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2064 112),Z7018,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2882⟩,⟨⟨(R u68 Z574 68),Z4134,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1429,Z5312,Z1429,Z1429⟩,⟨Z2242,Z7235,Z2242,Z2242⟩,Z3098⟩,⟨⟨(R u114 Z897 114),Z4550,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1706 u113 113),Z5864,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2453 u79 79),Z7439,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4912 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1966,Z6823,Z1966,Z1966⟩,(R u117 Z2751 117)⟩,⟨⟨Z384,(R Z4002 u78 78),Z384,Z384⟩,⟨Z1310,(R (R Z5028 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7066,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4198,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u95 Z1475 95),Z5414,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u112 Z2287 112),Z7297,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z952,Z4718,Z952,Z952⟩,⟨Z1790,Z6309,Z1790,Z1790⟩,⟨(R (R u112 Z2506 112) u128 128),Z7486,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,Z4727,Z968,Z968⟩,⟨Z1815,Z6469,Z1815,Z1815⟩,⟨(R u114 Z2599 114),Z7518,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z175,Z3754,Z175,Z175⟩,⟨Z1129,(R (R Z4919 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1972,Z6833,Z1972,Z1972⟩,(R u53 Z2757 53)⟩,⟨⟨(R u65 Z415 65),(R Z4032 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R (R Z5035 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u121 Z2128 121),Z7077,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2927 57)⟩,⟨⟨Z654,Z4239,Z654,Z654⟩,⟨Z1498,Z5484,Z1498,Z1498⟩,⟨Z2318,Z7305,Z2318,Z2318⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4756 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z6732,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z7667,Z2658,Z2658⟩⟩,⟨⟨Z237,Z3805,Z237,Z237⟩,⟨(R u95 Z1175 95),(R (R Z4944 u15 15) u79 79),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2009,Z6874,Z2009,Z2009⟩,(R u53 Z2808 53)⟩,⟨⟨(R u106 Z476 106),(R (R Z4068 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1367 u31 31),Z5084,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2189,Z7124,Z2189,Z2189⟩,(R u57 Z3003 57)⟩,⟨⟨Z670,Z4354,Z670,Z670⟩,⟨(R u96 Z1537 96),Z5659,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2368,Z7357,Z2368,Z2368⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4845 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6768,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z7750,Z2700,Z2700⟩⟩,⟨⟨Z323,Z3861,Z323,Z323⟩,⟨Z1221,(R (R Z4970 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2029,Z6942,Z2029,Z2029⟩,(R u117 Z2846 117)⟩,⟨⟨Z546,(R (R Z4112 u15 15) u79 79),Z546,Z546⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2228,Z7190,Z2228,Z2228⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z843 65),Z4502,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5794,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7411,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3696,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z4899 u78 78),Z1100,Z1100⟩,⟨Z1945,Z6798,Z1945,Z1945⟩,⟨(R u53 Z2731 53),Z7827,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),(R (R Z5004 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2071 112),Z7042,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2898⟩,⟨⟨(R u68 Z586 68),Z4174,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1435,Z5339,Z1435,Z1435⟩,⟨(R Z2267 u48 48),Z7269,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u114 Z908 114),Z4614,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5981,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u112 Z2487 112),Z7449,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z6541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7592,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1153 u31 31),(R (R Z4926 u15 15) u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1976,Z6842,Z1976,Z1976⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u65 Z424 65),(R Z4046 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z5050 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u106 Z2167 106),Z7089,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2937 121)⟩,⟨⟨Z658,Z4250,Z658,Z658⟩,⟨Z1507,Z5507,Z1507,Z1507⟩,⟨Z2325,Z7332,Z2325,Z2325⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4766 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z6737,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2665 u113 113),Z7683,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z250,Z3823,Z250,Z250⟩,⟨Z1195,(R (R Z4950 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2014,Z6879,Z2014,Z2014⟩,(R u53 Z2818 53)⟩,⟨⟨Z509,(R (R Z4080 u15 15) u79 79),Z509,Z509⟩,⟨(R u95 Z1373 95),Z5111,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2204,Z7133,Z2204,Z2204⟩,(R u57 Z3013 57)⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5685,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u112 Z2377 112),Z7373,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4856 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),Z6775,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2705 114),Z7761,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R Z332 u79 79),Z3874,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1226 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2040,Z6976,Z2040,Z2040⟩,Z2869⟩,⟨⟨(R u4 Z555 4),(R (R Z4116 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5283,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2235,Z7198,Z2235,Z2235⟩,(R u64 Z3070 64)⟩,⟨⟨Z864,Z4510,Z864,Z864⟩,⟨(R (R u96 Z1658 96) u128 128),Z5830,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2432 112),Z7423,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R Z4903 u78 78),Z1110,Z1110⟩,⟨Z1949,Z6806,Z1949,Z1949⟩,⟨(R u117 Z2737 117),Z7840,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3970,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1282,(R (R Z5010 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z592 68),Z4182,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1444,Z5371,Z1444,Z1444⟩,⟨(R u112 Z2273 112),Z7280,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z926,Z4634,Z926,Z926⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6129,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u112 Z2495 112),Z7472,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z6556,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z7639,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3792,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u95 Z1160 95),(R (R Z4933 u15 15) u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1986,Z6846,Z1986,Z1986⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4056 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u122 122),(R (R Z5054 u15 15) u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2175 106),Z7107,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z662,Z4304,Z662,Z662⟩,⟨Z1517,Z5557,Z1517,Z1517⟩,⟨Z2344,Z7339,Z2344,Z2344⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4797 u78 78),Z1023,Z1023⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,⟨(R Z2689 u50 50),Z7692,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R Z275 u78 78),Z3830,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4955 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2021,Z6895,Z2021,Z2021⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z518 u15 15),(R (R Z4092 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1377,Z5136,Z1377,Z1377⟩,⟨Z2216,Z7161,Z2216,Z2216⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),Z4414,(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5705,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7388,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3680,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1070,(R Z4874 u78 78),Z1070,Z1070⟩,⟨Z1931,Z6781,Z1931,Z1931⟩,⟨Z2710,Z7797,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z339 4),Z3878,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z4993 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2058 112),Z7009,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z563 4),Z4122,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1425 96),Z5309,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2239,Z7224,Z2239,Z2239⟩,Z3086⟩,⟨⟨(R Z889 u50 50),Z4546,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u65 Z1689 65),Z5835,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z7430,Z2439,Z2439⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z4907 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1959,Z6818,Z1959,Z1959⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z377 68),(R Z3990 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R (R Z5025 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7063,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z621 u15 15),Z4193,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1471 u31 31),Z5396,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7290,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3158⟩,⟨⟨Z940,Z4698,Z940,Z940⟩,⟨Z1787,Z6272,Z1787,Z1787⟩,⟨(R (R u112 Z2503 112) u128 128),Z7481,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z6716,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z7649,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z219 65),Z3799,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z4938 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2003,Z6865,Z2003,Z2003⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z462 u42 42),(R (R Z4060 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1341,Z5074,Z1341,Z1341⟩,⟨(R (R u106 Z2185 106) u122 122),Z7116,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z2999⟩,⟨⟨Z666,Z4321,Z666,Z666⟩,⟨(R u96 Z1527 96),Z5583,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,Z7349,Z2348,Z2348⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4812 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),Z6760,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 Z2696 114),Z7724,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3837,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z4964 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2025,Z6920,Z2025,Z2025⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z541 u79 79),(R (R Z4106 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u95 Z1385 95),Z5188,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2223,Z7178,Z2223,Z2223⟩,(R u121 Z3037 121)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4482,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5730,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2413,Z7393,Z2413,Z2413⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z4881 u78 78),Z1090,Z1090⟩,⟨Z1939,Z6788,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z7812,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z4999 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2065 112),Z7023,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2891⟩,⟨⟨(R u68 Z577 68),Z4143,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1430,Z5325,Z1430,Z1430⟩,⟨(R (R Z2263 u42 42) u48 48),Z7238,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u114 Z899 114),Z4605,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z7440,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z4913 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1968,Z6825,Z1968,Z1968⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨Z387,(R Z4005 u78 78),Z387,Z387⟩,⟨Z1311,(R (R Z5031 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z7070,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4209,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u95 Z1476 95),Z5416,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2295,Z7301,Z2295,Z2295⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z958,Z4719,Z958,Z958⟩,⟨Z1797,Z6336,Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z1816,Z6471,Z1816,Z1816⟩,⟨(R u114 Z2602 114),Z7525,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z4920 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1973,Z6835,Z1973,Z1973⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z418 65),(R Z4034 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R (R Z5047 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u106 Z2163 106),Z7078,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z2928 57)⟩,⟨⟨Z655,Z4242,Z655,Z655⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨Z2319,Z7316,Z2319,Z2319⟩,(R u95 Z3256 95)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4760 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z6733,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2660 u113 113),Z7674,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z243,Z3806,Z243,Z243⟩,⟨Z1178,(R (R Z4947 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2010,Z6875,Z2010,Z2010⟩,(R u53 Z2809 53)⟩,⟨⟨(R u106 Z482 106),(R (R Z4076 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u95 Z1368 95),Z5086,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2194,Z7125,Z2194,Z2194⟩,(R u57 Z3010 57)⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨(R u96 Z1539 96),Z5661,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2370 u42 42) u48 48),Z7358,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4846 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z6769,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2701,Z7755,Z2701,Z2701⟩⟩,⟨⟨(R Z328 u79 79),Z3866,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2030,Z6944,Z2030,Z2030⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z548 4),(R (R Z4113 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,Z5255,Z1398,Z1398⟩,⟨Z2230,Z7191,Z2230,Z2230⟩,Z3050⟩,⟨⟨(R u65 Z845 65),Z4506,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1643 96),Z5795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z7412,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R Z4900 u78 78),Z1101,Z1101⟩,⟨Z1946,Z6800,Z1946,Z1946⟩,⟨(R u53 Z2732 53),Z7828,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3889,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),(R (R Z5007 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2073 112),Z7046,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2901⟩,⟨⟨(R u68 Z587 68),Z4175,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1436,Z5360,Z1436,Z1436⟩,⟨(R (R Z2268 u42 42) u48 48),Z7274,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨(R u106 Z1749 106),Z5989,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2489 112),Z7451,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z6545,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7593,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1155 u31 31),(R (R Z4928 u15 15) u79 79),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1977,Z6843,Z1977,Z1977⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z5051 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u106 Z2169 106),Z7096,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2938 121)⟩,⟨⟨Z659,Z4265,Z659,Z659⟩,⟨Z1508,Z5529,Z1508,Z1508⟩,⟨Z2334,Z7333,Z2334,Z2334⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4767 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z6738,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z7685,Z2666,Z2666⟩⟩,⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R Z1203 u32 32),(R (R Z4951 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2016,Z6886,Z2016,Z2016⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z514 u15 15),(R (R Z4085 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u95 Z1374 95),Z5113,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2207,Z7134,Z2207,Z2207⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4406,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5686,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u106 Z2379 106),Z7379,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3671,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z4857 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1919,Z6776,Z1919,Z1919⟩,⟨(R u114 Z2706 114),Z7763,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z333 u79 79),Z3875,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1228 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2052 u48 48),Z6980,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z2871⟩,⟨⟨(R u4 Z557 4),(R (R Z4117 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1421 96),Z5290,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2236,Z7199,Z2236,Z2236⟩,(R u64 Z3071 64)⟩,⟨⟨Z885,Z4537,Z885,Z885⟩,⟨(R u1 Z1663 1),Z5831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2433 112),Z7424,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R (R Z4904 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1950,Z6808,Z1950,Z1950⟩,⟨(R u117 Z2739 117),Z7843,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R (R Z5011 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z7057,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2908⟩,⟨⟨Z595,Z4185,Z595,Z595⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨(R u112 Z2274 112),Z7283,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z928,Z4642,Z928,Z928⟩,⟨Z1765,Z6193,Z1765,Z1765⟩,⟨(R u112 Z2498 112),Z7475,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z6557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z7644,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3793,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z4934 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1995,Z6859,Z1995,Z1995⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z436,(R (R Z4057 u15 15) u79 79),Z436,Z436⟩,⟨(R Z1338 u122 122),(R (R Z5055 u15 15) u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2177 106),Z7108,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z2947 57)⟩,⟨⟨Z663,Z4306,Z663,Z663⟩,⟨Z1518,Z5562,Z1518,Z1518⟩,⟨Z2345,Z7341,Z2345,Z2345⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4798 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z6745,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2690 u50 50),Z7693,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z276 u78 78),Z3832,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1211,(R (R Z4958 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2022,Z6897,Z2022,Z2022⟩,(R u117 Z2833 117)⟩,⟨⟨Z529,(R (R Z4101 u15 15) u79 79),Z529,Z529⟩,⟨(R u95 Z1379 95),Z5146,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2219,Z7167,Z2219,Z2219⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4418,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5706,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u106 Z2391 106),Z7389,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3682,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1076,(R Z4875 u78 78),Z1076,Z1076⟩,⟨Z1933,Z6782,Z1933,Z1933⟩,⟨Z2717,Z7799,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z340 4),Z3879,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R Z4994 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z7010,Z2059,Z2059⟩,Z2878⟩,⟨⟨(R u4 Z564 4),Z4126,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1426 96),Z5310,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2240,Z7232,Z2240,Z2240⟩,Z3087⟩,⟨⟨Z892,Z4548,Z892,Z892⟩,⟨(R u65 Z1698 65),Z5836,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z7432,Z2441,Z2441⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z4909 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1963,Z6819,Z1963,Z1963⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z378 68),(R Z3992 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R (R Z5026 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7064,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2916 57)⟩,⟨⟨Z644,Z4194,Z644,Z644⟩,⟨Z1472,Z5409,Z1472,Z1472⟩,⟨(R u106 Z2282 106),Z7295,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u64 Z3170 64)⟩,⟨⟨Z941,Z4714,Z941,Z941⟩,⟨Z1788,Z6280,Z1788,Z1788⟩,⟨(R (R u112 Z2504 112) u128 128),Z7483,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z6719,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,Z7650,Z2647,Z2647⟩⟩,⟨⟨Z225,Z3800,Z225,Z225⟩,⟨(R u95 Z1166 95),(R (R Z4940 u15 15) u79 79),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2004,Z6870,Z2004,Z2004⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z466 u42 42),(R (R Z4061 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1349,Z5076,Z1349,Z1349⟩,⟨(R (R u106 Z2186 106) u122 122),Z7118,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u57 Z3000 57)⟩,⟨⟨Z667,Z4322,Z667,Z667⟩,⟨(R u96 Z1528 96),Z5584,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2356,Z7350,Z2356,Z2356⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4818 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6761,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2697,Z7727,Z2697,Z2697⟩⟩,⟨⟨(R Z302 u15 15),Z3839,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1217 96),(R (R Z4965 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2026,Z6922,Z2026,Z2026⟩,(R u117 Z2843 117)⟩,⟨⟨Z543,(R (R Z4108 u15 15) u79 79),Z543,Z543⟩,⟨(R u95 Z1386 95),Z5190,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2224,Z7181,Z2224,Z2224⟩,(R u121 Z3038 121)⟩,⟨⟨Z811,Z4497,Z811,Z811⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5731,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2415,Z7399,Z2415,Z2415⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3690,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,(R Z4882 u78 78),Z1093,Z1093⟩,⟨Z1942,Z6789,Z1942,Z1942⟩,⟨(R u53 Z2726 53),Z7819,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z5000 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2066,Z7031,Z2066,Z2066⟩,Z2892⟩,⟨⟨(R u68 Z580 68),Z4145,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),Z5336,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7244,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z901,Z4606,Z901,Z901⟩,⟨(R Z1734 u42 42),Z5871,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2482 112),Z7441,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3739,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z4916 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1969,Z6826,Z1969,Z1969⟩,Z2753⟩,⟨⟨(R u1 Z389 1),(R Z4014 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,(R (R Z5032 u15 15) u79 79),Z1312,Z1312⟩,⟨(R u121 Z2123 121),Z7071,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4218,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1481,Z5417,Z1481,Z1481⟩,⟨Z2297,Z7302,Z2297,Z2297⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z964,Z4722,Z964,Z964⟩,⟨Z1808,Z6361,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7508,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26533 ok26533)
