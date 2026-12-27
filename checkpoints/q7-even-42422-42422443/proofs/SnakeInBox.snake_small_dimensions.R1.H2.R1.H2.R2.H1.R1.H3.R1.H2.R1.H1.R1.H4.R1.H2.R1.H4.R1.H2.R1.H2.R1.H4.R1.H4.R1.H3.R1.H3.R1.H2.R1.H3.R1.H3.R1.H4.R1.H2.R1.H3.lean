import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s29073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 999900278654730296) (lf 90117)) (node (lf 127005338427555) (lf 9371783753541599313964) (lf 127005338427555) (lf 127005338427555)) (node (lf 16175079633) (lf 9371954913417183887446) (lf 16175079633) (lf 16175079633)) (node (lf 8523735087) (lf 720654009731645454) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812045835) (lf 1135002772669693998) (lf 1812045835) (lf 1812045835)) (node (lf 3154436111) (lf 963865983540903982) (lf 3154436111) (lf 3154436111)) (node (lf 136903762043033) (lf 1130484879860072462) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817079) (lf 7674593213570546450452) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 123151745400837) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 8855419039062914973748) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 124804905271322) (lf 53332287299617) (lf 53332287299617)) (node (lf 16980582625) (lf 8191183113528157863958) (lf 16980582625) (lf 16980582625))) (node (node (lf 10738630796) (lf 1117018060974129252) (lf 10738630796) (lf 10738630796)) (node (lf 1035937878814244998) (lf 1026922976333381690) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 1022439175163199568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 972865486348320800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3539325) (lf 1044949469739221052) (lf 1597575)) (node (lf 7046897705) (lf 8486511174787770613804) (lf 7046897705) (lf 7046897705)) (node (lf 14698569875) (lf 9298276025712291807322) (lf 14698569875) (lf 14698569875)) (node (lf 16175177937) (lf 8560081961807954444302) (lf 16175177937) (lf 16175177937))) (node (node (lf 1155211) (lf 1116991672560844852) (lf 1155211) (lf 1155211)) (node (lf 11216124826914660876304) (lf 8855419035764380090414) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1126021967331868874) (lf 1022431474152505358) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 66527500640313) (lf 999880487445430292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517546404981246148614) (lf 1008923973201428566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9298239976024551850036) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 972859989058846742) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 1144046255808168048) (lf 778267) (lf 778267)) (node (lf 14027399367) (lf 8486511182484352008250) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 7969633027961332547596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211601) (lf 8560262115688654241824) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 981879285692973100) (lf 8191327260602071187536) (lf 1105927)) (node (lf 3154468875) (lf 9372080991117006307372) (lf 3154468875) (lf 3154468875)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 7969930266636251168782) (lf 2056437) (lf 2056437))) (node (node (lf 1140973581) (lf 125353251864630) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 9298194936729743179822) (lf 12550840499) (lf 12550840499)) (node (lf 6510338127) (lf 1022418280415428628) (lf 6510338127) (lf 6510338127)) (node (lf 16711884985) (lf 6051252714582900473878) (lf 16711884985) (lf 16711884985))) (node (node (lf 5973155865) (lf 1035947769988956250) (lf 5973155865) (lf 5973155865)) (node (lf 1515681) (lf 131948912164918) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229124) (lf 1022418282294476848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 8191183115727181119514) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 810742494550982700) (lf 2617548835) (lf 2617548835)) (node (lf 14027415693) (lf 9372026955618059157562) (lf 14027415693) (lf 14027415693)) (node (lf 1958115) (lf 8191183108030599725068) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 1044925280483508260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253511) (lf 810743599498428462) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 1026916379263418414) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191327264458147414166) (lf 1022399588180606988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 8191048004439824875540) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 837768491972378676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1144037465621479638) (lf 1022424877619511318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852565098911132447113276) (lf 8191093041535610290198) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 1080987064797626464) (lf 12550627475) (lf 12550627475)) (node (lf 15369543875) (lf 1035953265466703926) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 7969741125347505913888) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565667) (lf 1008900880973873196) (lf 125905692565667) (lf 125905692565667)) (node (lf 100949364644900102929465414) (lf 1135030259721961550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974509) (lf 675618013457858574) (lf 1974509) (lf 1974509)) (node (lf 3457383) (lf 8191183127821809025072) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 8191246182614638837816) (lf 155659)) (node (lf 1035923583082487942) (lf 1080958476085739564) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 720654011879129102) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 837768495663366196) (lf 10403045515) (lf 10403045515)) (node (lf 792729753094504590) (lf 1035923578652573742) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16711885001) (lf 1130488178395004942) (lf 16711885001) (lf 16711885001)) (node (lf 8523800679) (lf 7674638249566820237332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243022086067363844) (lf 125353386082382) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 136901614280857) (lf 8855446060660679245876) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738332016672) (lf 1022413883174158368) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2040049) (lf 82469546590230) (lf 2040049) (lf 2040049))) (node (node (lf 6375612443) (lf 1144039658738401380) (lf 6375612443) (lf 6375612443)) (node (lf 1646665) (lf 1135009369000886330) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1044959922616074328) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 7674728328156437577760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3441023) (lf 122052099670076) (lf 1335443)) (node (lf 15637749927) (lf 9371954890327439704108) (lf 15637749927) (lf 15637749927)) (node (lf 16443285653) (lf 9298185957018279116896) (lf 16443285653) (lf 16443285653)) (node (lf 16174948529) (lf 8560117990604973473806) (lf 16174948529) (lf 16174948529))) (node (node (lf 11611021453) (lf 1144013270325116980) (lf 11611021453) (lf 11611021453)) (node (lf 11879702673) (lf 8412724199592309817390) (lf 11879702673) (lf 11879702673)) (node (lf 9224371956382669815962) (lf 124804099964942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 8560226080294565445652) (lf 16712130793) (lf 16712130793))) (node (node (lf 117657945956486) (lf 1035945571099918422) (lf 117657945956486) (lf 117657945956486)) (node (lf 3959873583) (lf 9372080995515052818484) (lf 3959873583) (lf 3959873583)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 1044917583902113814) (lf 3195149) (lf 3195149))) (node (node (lf 778255) (lf 1144050653854679160) (lf 778255) (lf 778255)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 666609714691473420) (lf 893003) (lf 893003)) (node (lf 3359063) (lf 6789194542823244169252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 1026915279751708679) (lf 999917870841036888) (lf 581639)) (node (lf 11611234443) (lf 8043591159733843034158) (lf 11611234443) (lf 11611234443)) (node (lf 103367511432038389123694614) (lf 9298276031209849946212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 8191327224318187470862) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 136348502523958) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 9372026949020989390894) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 1022431474555158548) (lf 6376087639) (lf 6376087639)) (node (lf 1040507) (lf 720658407778156566) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 1117012562409111559) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1080981565829988406) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022431476434206768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 1044919782925107226) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 8043591158634331406380) (lf 11476967587) (lf 11476967587)) (node (lf 15906513037) (lf 981902372551442510) (lf 15906513037) (lf 15906513037)) (node (lf 1859755) (lf 8191327223218675843084) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 8560081975002093977638) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253509) (lf 95666437734446) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1135002771930923054) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 1022408384273760268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 6789122476433113088020) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 1035930175722176519) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 8412553066105004310580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139653010940118) (lf 1022435872735952918) (lf 139653010940118) (lf 139653010940118)) (node (lf 17114783967) (lf 7969741119849947774998) (lf 17114783967) (lf 17114783967))) (node (node (lf 14698373275) (lf 1117015861950873696) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 1144039658134208566) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022425980218163268) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 7674638256163890004000) (lf 3260721) (lf 3260721))) (node (node (lf 6641602578041397330052) (lf 1116987273641377836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 1135032458745249870) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 675618015605342222) (lf 15906676909) (lf 15906676909)) (node (lf 3309929) (lf 936845484885508144) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 8855401020266358947884) (lf 3288670247) (lf 3288670247)) (node (lf 1761491) (lf 8486529214475047567450) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 8191093037137563779086) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 963869285364187188) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082833550) (lf 1144009971320078382) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52233044189211) (lf 1022408384407977998) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 131950455947342) (lf 12147925139) (lf 12147925139)) (node (lf 4094124059) (lf 8486529193584326639668) (lf 4094124059) (lf 4094124059)) (node (lf 15101321425) (lf 1022425977802244128) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 7969885235038023893014) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 1135033558861054054) (lf 270351) (lf 270351)) (node (lf 7047028807) (lf 9150548933142830039098) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 5460875833932270125068) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 8191246169420499304480) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 117656804573189) (lf 7969930297422576746566) (lf 106501)) (node (lf 12416589993) (lf 9298185928430976794668) (lf 12416589993) (lf 12416589993)) (node (lf 1098997070428668052) (lf 9298240000213807661152) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958547) (lf 999877188910546958) (lf 958547) (lf 958547))) (node (node (lf 5301739535) (lf 9060335670) (lf 5301739535) (lf 5301739535)) (node (lf 16174686381) (lf 9371954891426951331886) (lf 16174686381) (lf 16174686381)) (node (lf 53332690034775) (lf 1044959917650018318) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775456441) (lf 5903651740395191353366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797335) (lf 1135024762768031830) (lf 2214797335) (lf 2214797335)) (node (lf 8523309103) (lf 1008908577555300406) (lf 8523309103) (lf 8523309103)) (node (lf 107598678076773038304280644) (lf 1022413883576811558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 6862972516317008347180) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 6124994649384040972300) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 7674674287159932289060) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 1080958476085460999) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 9150395804158429397038) (lf 12550758563) (lf 12550758563)) (node (lf 122610110881943) (lf 9298276032309361573990) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 6124994653782087483412) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 139647037456438) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 837768490630168628) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825364418639) (lf 1044959918052671508) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089211) (lf 7969714098252183502870) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 1144034160575987717) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 1080983764853276726) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1044959919931719728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 6789140497428692369440) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 8855247897879028072492) (lf 12013887651) (lf 12013887651)) (node (lf 1062963874826322060) (lf 1144031961552699470) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941613) (lf 6493920524759159963662) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 1008901983103090734) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 8043618181331607306286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691792317210438467608) (lf 1022424876948422668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712114357) (lf 7674566191972782178324) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 1116994971229945914) (lf 12013707411) (lf 12013707411)) (node (lf 3825655847) (lf 9297996781644673400884) (lf 3825655847) (lf 3825655847)) (node (lf 53332690051153) (lf 1022405086678351898) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114833137) (lf 6789194535126662774806) (lf 17114833137) (lf 17114833137))) (node (node (lf 10805797005) (lf 1144037459110920199) (lf 10805797005) (lf 10805797005)) (node (lf 56630687948871) (lf 1144040757645852726) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1022439174357893188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522869) (lf 8560081971703559094304) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113757855876) (lf 7896044227642150830124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 53331750412305) (lf 1135039055815114830) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 6493947546356924235790) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 1044931877553012784) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1044943972181000252) (lf 1597573)) (node (lf 3825541157) (lf 9150566939844758159404) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 9150621008329054142554) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 6789194530728616263694) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1206973497100812292) (lf 1026919680147488820) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695688721) (lf 9150548926545760272430) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 1022424877082640398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783975) (lf 8560117993903508357140) (lf 17114783975) (lf 17114783975))) (node (node (lf 1482901) (lf 138547525812302) (lf 1482901) (lf 1482901)) (node (lf 137451504287898) (lf 9371972909123995729972) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709622460577) (lf 1022439171941974048) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 7969930271034297679894) (lf 3383707) (lf 3383707))) (node (node (lf 221207) (lf 1117024658043895920) (lf 221207) (lf 221207)) (node (lf 5973352521) (lf 8855419042361449857082) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 6493893502061884063756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359055) (lf 8191291205416773091360) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 837764097751072812) (lf 8191327255104513048646) (lf 1155205)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 9372081019704308629600) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 7674737325460087685134) (lf 811091) (lf 811091))) (node (node (lf 79174434898054) (lf 119855827861558) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 9298185929530488422446) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 1022405086275698708) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905641238745) (lf 7969687076654419230742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410069) (lf 1008926172224684122) (lf 3825410069) (lf 3825410069)) (node (lf 1040439) (lf 1116994970222805046) (lf 1040439) (lf 1040439)) (node (lf 130307766132901) (lf 1022435873809694758) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293455) (lf 792718200839471130) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 8855220876281263800364) (lf 1319057) (lf 1319057)) (node (lf 1794251) (lf 9298194943326812946490) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 7674584201973245181964) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 90166127984676) (lf 3293529) (lf 3293529)))) (node (node (node (lf 598041) (lf 1135001673158066220) (lf 598041) (lf 598041)) (node (lf 33538393350187) (lf 95662746550318) (lf 33538393350187) (lf 33538393350187)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 981886982274367546) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 1080962874132054068) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123710025195735) (lf 1022408384944848918) (lf 123710025195735) (lf 123710025195735)) (node (lf 14020088513050675347548) (lf 6789140491931134230550) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1026943869269082208) (lf 1269787) (lf 1269787)) (node (lf 13490495683) (lf 1080987063388209206) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 1022435875017654328) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 8560027928508030550048) (lf 3260709) (lf 3260709))) (node (node (lf 88253503491431971867082756) (lf 837764092583657516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232238784583) (lf 1117012562409111630) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 5903633721598635327502) (lf 8389501029) (lf 8389501029)) (node (lf 3457381) (lf 8560226090190170095654) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646761) (lf 1080959577006932014) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 124803965747212) (lf 14564384969) (lf 14564384969)) (node (lf 2007269) (lf 7231862348601457147924) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 117656670355534) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1135006070466002996) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 1022424877887946778) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089209) (lf 828744798835245078) (lf 2089209) (lf 2089209))) (node (node (lf 87971266199692) (lf 1080989263820882020) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821735768226848774) (lf 1135043453861691446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 1022439174492110918) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 8191183119025716002848) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 8486340038001930223660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540187664) (lf 8855419057754612645974) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 693632414114856974) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 8191327243009885143088) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 1044936275599523896) (lf 90119)) (node (lf 783718705347707014) (lf 1008900880974069804) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15101206673) (lf 8855473100950141190230) (lf 15101206673) (lf 15101206673)) (node (lf 7449731119) (lf 7305631307199385174030) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 1144009971790233646) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 981880382318821422) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101272265) (lf 1022399588314824718) (lf 15101272265) (lf 15101272265)) (node (lf 8121147495) (lf 8560036929110215540756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243006692703223812) (lf 123154228576334) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416622761) (lf 9150566944242804670516) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517712) (lf 1044959918455324698) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072825) (lf 8560117995003019984918) (lf 2072825) (lf 2072825))) (node (node (lf 2214813719) (lf 1135032459349426276) (lf 2214813719) (lf 2214813719)) (node (lf 8486466154191170060422) (lf 1035930175722340410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1044959922079203408) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522875) (lf 87967104729120) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3359103) (lf 118753430536252) (lf 1204363)) (node (lf 11342766245) (lf 8855446056262632734764) (lf 11342766245) (lf 11342766245)) (node (lf 14564352197) (lf 8486529217773582450784) (lf 14564352197) (lf 14564352197)) (node (lf 16175145169) (lf 828740400788733966) (lf 16175145169) (lf 16175145169))) (node (node (lf 11610988683) (lf 1116991672695062580) (lf 11610988683) (lf 11610988683)) (node (lf 11879702701) (lf 9150566940944269787182) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967331868826) (lf 1130517865209397262) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466164312) (lf 1044916484390223892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118207768879251) (lf 1008923973335646294) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860085) (lf 9372026952319524274228) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 124805576097828) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 8191327228716233981974) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 1135043454465704056) (lf 188431) (lf 188431)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 8559928838321111941132) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244369) (lf 999887084515459104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 1008900883457245228) (lf 8560262142076933308496) (lf 122887)) (node (lf 11745468587) (lf 810743594062610478) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038939215151174) (lf 9150666049822886068324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 936826793993306126) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 125353386082358) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9371981913024715604014) (lf 12148170915) (lf 12148170915)) (node (lf 8523620447) (lf 124804502355988) (lf 8523620447) (lf 8523620447)) (node (lf 136904835801273) (lf 6125039690877872898070) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 1035947770123173978) (lf 10268893333) (lf 10268893333)) (node (lf 1450145) (lf 136347495546934) (lf 1450145) (lf 1450145)) (node (lf 9003074085041039229092) (lf 124806381404208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293461) (lf 8560117997202043240474) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 6862999537914772619308) (lf 2885984291) (lf 2885984291)) (node (lf 13624713357) (lf 9298276008120105762874) (lf 13624713357) (lf 13624713357)) (node (lf 1958091) (lf 8560117989505461846028) (lf 1958091) (lf 1958091)) (node (lf 3490139) (lf 6789194543922755797030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384583) (lf 95666437537838) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1035923578652377134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061571222) (lf 1022401787203895308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 8559982885914686996500) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 1026922978682372154) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 7896044232040197341236) (lf 134702322458773) (lf 134702322458773)) (node (lf 123160269373654) (lf 1022425977131155478) (lf 123160269373654) (lf 123160269373654)) (node (lf 139105000128748) (lf 8560027923010472411158) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14698111123) (lf 1080987063388209159) (lf 14698111123) (lf 14698111123)) (node (lf 1646789) (lf 1080989262411497526) (lf 1646789) (lf 1646789)) (node (lf 8781695141208057757862) (lf 124808529051708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457325) (lf 8191102054232423186464) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436579) (lf 1026915279751790636) (lf 125906229436579) (lf 125906229436579)) (node (lf 100949364644900102929465358) (lf 1144037459110920270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 7305586271203111387150) (lf 16175177901) (lf 16175177901)) (node (lf 3506535) (lf 8560118009296671146032) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 8560181064089500958776) (lf 286731)) (node (lf 1035923583015338118) (lf 1116987273641574444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 8191075022739054264334) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 837768495797583924) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082866342) (lf 1080959575597367342) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16711884953) (lf 1022405085873045518) (lf 16711884953) (lf 16711884953)) (node (lf 8523800663) (lf 7969786154746709934100) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 126452763508814) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 9150593965840568942644) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179345) (lf 1022418281220735008) (lf 123710025179345) (lf 123710025179345)) (node (lf 2040033) (lf 999881586957058070) (lf 2040033) (lf 2040033))) (node (node (lf 2214780943) (lf 1080990361923141639) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 1144016568389845050) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 124809468690524) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178821) (lf 8560172043696106668064) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3473791) (lf 127550328897596) (lf 1597587)) (node (lf 11879653541) (lf 8486529189186280128556) (lf 11879653541) (lf 11879653541)) (node (lf 134154915823812) (lf 8855473106447699329120) (lf 134154915823812) (lf 134154915823812)) (node (lf 8892402629997261095088) (lf 936826793187835918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1417357) (lf 1144013270459334708) (lf 1417357) (lf 1417357)) (node (lf 16174686383) (lf 8486511175887282241582) (lf 16174686383) (lf 16174686383)) (node (lf 68725987057755) (lf 137998239498254) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130777) (lf 8560262109091584475156) (lf 16712130777) (lf 16712130777))) (node (node (lf 117657878806662) (lf 1080981567239487574) (lf 117657878806662) (lf 117657878806662)) (node (lf 483383) (lf 102259816349750) (lf 483383) (lf 483383)) (node (lf 1859747) (lf 124805576359972) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 8560289131788860375062) (lf 3244301) (lf 3244301))) (node (node (lf 10551960966120767406094) (lf 1144052852743716988) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15638012101) (lf 8486529196882861523002) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 7674512144379207122956) (lf 892971) (lf 892971)) (node (lf 3408215) (lf 792723698397610020) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 1026915282100977708) (lf 1044953867785830488) (lf 1171591)) (node (lf 11745452195) (lf 8264952088618760306734) (lf 11745452195) (lf 11745452195)) (node (lf 122610110882003) (lf 9372063007504822370404) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 999877188910809102) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 138547391594550) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 9298276001523035996206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 7231844335302459260950) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 1117012563415990362) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1117010363385823286) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022435874480783408) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 8560226083593100328986) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 8264952087519248678956) (lf 12013838499) (lf 12013838499)) (node (lf 15906414733) (lf 1008923970718318670) (lf 15906414733) (lf 15906414733)) (node (lf 2056395) (lf 999876089399181324) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 828753594928267302) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384581) (lf 95666571952174) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 1144009971319881774) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 720657308266528788) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 1035930177937129530) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 8486340042399976734772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790294) (lf 124804636835862) (lf 139652943790294) (lf 139652943790294)) (node (lf 17114718431) (lf 747680007689912342) (lf 17114718431) (lf 17114718431))) (node (node (lf 120409073868939) (lf 1135030260326170720) (lf 120409073868939) (lf 120409073868939)) (node (lf 47834058006599) (lf 1080990361923141686) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 1022431477776384068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 7969786161343779700768) (lf 3309873) (lf 3309873))) (node (node (lf 8412490009117514285188) (lf 1135001672419295276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53331750412361) (lf 1080990361923141710) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072813) (lf 8191029986742780477454) (lf 2072813) (lf 2072813)) (node (lf 3359083) (lf 972874282441343024) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 999900278654992440) (lf 1138821)) (node (lf 3825541159) (lf 9298122878036193493036) (lf 3825541159) (lf 3825541159)) (node (lf 1794259) (lf 8855464095949909688410) (lf 1794259) (lf 1794259)) (node (lf 62129454063665) (lf 747675607495917582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 981883683739484212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 8043744282121173909550) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133398278171) (lf 1022413881966198798) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114800375) (lf 7674674278363839266836) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147957909) (lf 136348368306254) (lf 12147957909) (lf 12147957909)) (node (lf 94905178115550791936065562) (lf 8855464075059188760628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025113761) (lf 1022431475360464928) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 891795195766030358) (lf 3195139) (lf 3195139))) (node (node (lf 6375612431) (lf 1135033558995271782) (lf 6375612431) (lf 6375612431)) (node (lf 5436416069) (lf 9298122885732774887482) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 5534662810227242549260) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 8560181050895361425440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 172037) (lf 119855827861509) (lf 936857580318883910) (lf 172037)) (node (lf 15637815465) (lf 9371972904725949218860) (lf 15637815465) (lf 15637815465)) (node (lf 134154513055892) (lf 9372026976508780085344) (lf 134154513055892) (lf 134154513055892)) (node (lf 958515) (lf 1044913185855340558) (lf 958515) (lf 958515))) (node (node (lf 5301985295) (lf 117656670355510) (lf 5301985295) (lf 5301985295)) (node (lf 16174686377) (lf 8486529190285791756334) (lf 16174686377) (lf 16174686377)) (node (lf 53332690034767) (lf 1130531059349127182) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775325369) (lf 6493947550754970746902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410071) (lf 1135024762902249558) (lf 3825410071) (lf 3825410071)) (node (lf 1040443) (lf 1026922976333217846) (lf 1040443) (lf 1040443)) (node (lf 107598678076773038304280612) (lf 1022418281623388198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 7969714100451206758426) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455625232) (lf 8043564137036567134252) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8560262142083443769540) (lf 9371972912422530613306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 6493929530858903093260) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 828752497564123172) (lf 3211609) (lf 3211609)))) (node (node (node (lf 335889) (lf 1080958477629521964) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 9297969756748374245422) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415303) (lf 9372063008604333998182) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 102263507501114) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 98961281433652) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376054863) (lf 1022401787874983958) (lf 6376054863) (lf 6376054863)) (node (lf 2056411) (lf 720658409925640214) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 1144034161046044762) (lf 14563942553) (lf 14563942553)) (node (lf 1459205866317692932) (lf 1117012562409111606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563297027211302) (lf 124806918275128) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 738678303845810208) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 9150395803058917769260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129756332376204) (lf 1008926169741606990) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584194661) (lf 7674512145478718750734) (lf 7584194661) (lf 7584194661)) (node (lf 3375461) (lf 91265639612454) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 1026916381478387758) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907596) (lf 8264979110216524578862) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691900403601495359512) (lf 1022425976460066828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549861) (lf 8191075026037589147668) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 3825655831) (lf 9371783757939645825076) (lf 3825655831) (lf 3825655831)) (node (lf 53332690051105) (lf 1022407285701640218) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089213) (lf 792716001816215574) (lf 2089213) (lf 2089213))) (node (node (lf 10403094669) (lf 1144037459715145824) (lf 10403094669) (lf 10403094669)) (node (lf 98530627489893313900199942) (lf 1117024657037197366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1022431477910601798) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 828750296393383968) (lf 3178809) (lf 3178809))) (node (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 1144046255204073550) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 693632411967373326) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 7969930285327948841008) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 972891874627551292) (lf 1138823)) (node (lf 7046766629) (lf 9298140892434703007788) (lf 7046766629) (lf 7046766629)) (node (lf 14430134467) (lf 9150666044325327929434) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488242360368) (lf 792711603769704462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1206988890263601156) (lf 1035926879402246196) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695672337) (lf 9371909855430677545006) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584816600607743361050) (lf 1130511268139532302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 936830091722719252) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 139647037456462) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 8855473082258443518004) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101272225) (lf 1044959918857977888) (lf 15101272225) (lf 15101272225)) (node (lf 3178761) (lf 936831192039817238) (lf 3178761) (lf 3178761))) (node (node (lf 6375563287) (lf 1135039056419192944) (lf 6375563287) (lf 6375563287)) (node (lf 7047094345) (lf 9150566947541339553850) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 639588116927201292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440975) (lf 8560226086891635212320) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1220741) (lf 94566926106668) (lf 8560262136579375169606) (lf 1220741)) (node (lf 3154485291) (lf 9298239971626505338924) (lf 3154485291) (lf 3154485291)) (node (lf 52232775720983) (lf 8855473108646722584676) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 891790797719519246) (lf 679987) (lf 679987))) (node (node (lf 95667176464518) (lf 123154228576310) (lf 95667176464518) (lf 95667176464518)) (node (lf 3691421747) (lf 9371972905825460846638) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 1022407285298987028) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641107641) (lf 693636812161368086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5972893717) (lf 1008926172358901850) (lf 5972893717) (lf 5972893717)) (node (lf 1040431) (lf 1135009369000722486) (lf 1040431) (lf 1040431)) (node (lf 134705812644037) (lf 124805710577702) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 7674638252865355120666) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 9150368781461153497132) (lf 15100813457) (lf 15100813457)) (node (lf 1663115) (lf 9371981919621785370682) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 792710504258076684) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 1044925280483246116) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598057) (lf 1144008872278605868) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 963865983540707374) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804653068487) (lf 1022395190134030348) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 981886982408585274) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1116991671687888948) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140202833862875) (lf 1022413882503069718) (lf 140202833862875) (lf 140202833862875)) (node (lf 14020088513050675347516) (lf 738672806287671318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107127827) (lf 1026943869403299936) (lf 6107127827) (lf 6107127827)) (node (lf 13490495683) (lf 1117015860944044086) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 124806918537272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 6494001599448057430048) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 94563234922540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523106831) (lf 1144034160575987790) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 6124994650483552600078) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 999890383050342438) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7379454317793767374980) (lf 1080959577141149742) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719399) (lf 9150422825756193669166) (lf 3288719399) (lf 3288719399)) (node (lf 16711885015) (lf 1022439170599796748) (lf 16711885015) (lf 16711885015)) (node (lf 16443547829) (lf 7674584206371291693076) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 117656804573262) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 8855401024664405458996) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555800657) (lf 1022425977399590938) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089201) (lf 7674674279463350894614) (lf 2089201) (lf 2089201))) (node (node (lf 10738679956) (lf 1080989262411497479) (lf 10738679956) (lf 10738679956)) (node (lf 118210990497987) (lf 1144050653250650166) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 1044959921408114758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881))) (node (node (lf 88859811120682653817520134) (lf 8855274919476792344620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716473473078722576) (lf 9371927891819419615318) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7449927759) (lf 8191048001141289992206) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 999895880608481328) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 7674737348549831868472) (lf 155655)) (node (lf 8486285992611741450374) (lf 1026915279751987244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948497) (lf 9298239994716249522262) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 7674566188674247294990) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 1144009971924451374) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1008901980485697582) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711950553) (lf 1130485979371716622) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 6789194534027151147028) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 123154362794062) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 9298140896832749518900) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738600517664) (lf 1022407286104293408) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2072817) (lf 936831191234347030) (lf 2072817) (lf 2072817))) (node (node (lf 2214813711) (lf 1135032459483644004) (lf 2214813711) (lf 2214813711)) (node (lf 1035945575462789254) (lf 1080966172667134010) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205487591464) (lf 124809066020952) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244351) (lf 999887084515196960) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3383707) (lf 999917870841004092) (lf 1335435)) (node (lf 11879653543) (lf 9150593961442522431532) (lf 11879653543) (lf 11879653543)) (node (lf 16443449541) (lf 8855464099248444571744) (lf 16443449541) (lf 16443449541)) (node (lf 16175145137) (lf 7674674275065304383502) (lf 16175145137) (lf 16175145137))) (node (node (lf 11611021453) (lf 1135006071070359604) (lf 11611021453) (lf 11611021453)) (node (lf 132503030849709) (lf 9298140893534214635566) (lf 132503030849709) (lf 132503030849709)) (node (lf 1126021967331803290) (lf 1022435872199081998) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466164280) (lf 8191246162823429537812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83573018345606) (lf 1026938371710943318) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570860077) (lf 9298276004821570879540) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 1022425978070679588) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217))) (node (node (lf 6375530511) (lf 1135043454599921784) (lf 6375530511) (lf 6375530511)) (node (lf 15638012103) (lf 9150593969139103825978) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 5534689831825006821388) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293521) (lf 1044923081460252704) (lf 3293521) (lf 3293521)))) (node (node (node (lf 188423) (lf 1026915279751708677) (lf 999913472794525776) (lf 188423)) (node (lf 11611234467) (lf 6862999539014284247086) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8191291195521168441358) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 131950321729590) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 9150666020136072118318) (lf 12148170899) (lf 12148170899)) (node (lf 52232909938767) (lf 1022424877485293588) (lf 52232909938767) (lf 52232909938767)) (node (lf 9187586568371679461560) (lf 6493974572352735019030) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805780631) (lf 1080983766396960858) (lf 10805780631) (lf 10805780631)) (node (lf 12349472928) (lf 138546787237942) (lf 12349472928) (lf 12349472928)) (node (lf 8707908163813707907236) (lf 138000520937520) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 936833390257602586) (lf 3326229) (lf 3326229))) (node (node (lf 3422871587) (lf 810742496161595436) (lf 3422871587) (lf 3422871587)) (node (lf 15906513093) (lf 9372062984415078187066) (lf 15906513093) (lf 15906513093)) (node (lf 1958059) (lf 936825693676208140) (lf 1958059) (lf 1958059)) (node (lf 3195229) (lf 792724797909237798) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1646727) (lf 95666571755566) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1080959575597170734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076770979996205891734) (lf 1022405085738827788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 6051252713483388846100) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 1035930175722176517) (lf 14027202705) (lf 14027202705)) (node (lf 828761849185206420) (lf 8043618184630142189620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1144037465621479638) (lf 1022431474689376278) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 747680005542428694) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1080987064931844192) (lf 12550627467) (lf 12550627467)) (node (lf 15369576645) (lf 1117018059967332406) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 124809468690492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522861) (lf 8560036935707285307424) (lf 3522861) (lf 3522861))) (node (node (lf 99517413531813) (lf 1035922479140749356) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929432590) (lf 1035953265466703950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 7674521152677973508110) (lf 16980484325) (lf 16980484325)) (node (lf 3228009) (lf 882802288551755824) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 8560226100085774745656) (lf 548875)) (node (lf 1384489) (lf 8265105209906579554348) (lf 1384489) (lf 1384489)) (node (lf 6107586627) (lf 8855446081551400173658) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 8560009904213916385294) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 98964972617780) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1116988373153202222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9150593986187843141784) (lf 1022407284896333838) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800631) (lf 792714904452071444) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925139) (lf 126452897726542) (lf 12147925139) (lf 12147925139)) (node (lf 1116994424494424216) (lf 9298167918430513791028) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101321433) (lf 124805307662368) (lf 15101321433) (lf 15101321433)) (node (lf 1974497) (lf 1044917583901851670) (lf 1974497) (lf 1974497))) (node (node (lf 270359) (lf 1080990363466727526) (lf 270359) (lf 270359)) (node (lf 5436416071) (lf 8486466146488078221370) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 127558583386204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 7674737335355692335136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 94567060045829) (lf 1044957166320730172) (lf 1597603)) (node (lf 12416524453) (lf 8855464070661142249516) (lf 12416524453) (lf 12416524453)) (node (lf 118761350267028) (lf 9150621011627589025888) (lf 118761350267028) (lf 118761350267028)) (node (lf 974965) (lf 972855590743670798) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 102263641554998) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 9150593962542034059310) (lf 11879686313) (lf 11879686313)) (node (lf 191321466445914) (lf 999877189246369806) (lf 191321466445914) (lf 191321466445914)) (node (lf 16712130745) (lf 999880487445692436) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 8523309111) (lf 963872580610506806) (lf 8523309111) (lf 8523309111)) (node (lf 1876069) (lf 1022439172210409508) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 6493974574551758274586) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 8855464078357723643962) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 8191020978444014092300) (lf 909411) (lf 909411)) (node (lf 3424599) (lf 8560081973902582349860) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 1035922481221517356) (lf 1044957166320730204) (lf 1237127)) (node (lf 12550791339) (lf 8412526041208705155118) (lf 12550791339) (lf 12550791339)) (node (lf 122610110881991) (lf 9298240003512342544486) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 8560289127390813863950) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 138547525812278) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 9372062977818008420398) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 124804502618132) (lf 6376087631) (lf 6376087631)) (node (lf 1007675) (lf 7305631311597431685142) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1135026961791287386) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 1135024762163740726) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 124806381666352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359007) (lf 999883785980575770) (lf 3359007) (lf 3359007))) (node (node (lf 11476983971) (lf 8412526040109193527340) (lf 11476983971) (lf 11476983971)) (node (lf 129756332376260) (lf 1080981565829988430) (lf 129756332376260) (lf 129756332376260)) (node (lf 1663147) (lf 5534689832924518449166) (lf 1663147) (lf 1663147)) (node (lf 3440993) (lf 7674674288259443916838) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646725) (lf 963865986829303854) (lf 1646725) (lf 1646725)) (node (lf 792728653582860428) (lf 837765193437495342) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348809) (lf 1022418279878557708) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 7231844334202947633172) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 1080966174076698682) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 8855274923874838855732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 1022439171270885398) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 8191102048734865047574) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 981886983751221386) (lf 1135030260460388448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630151028807) (lf 1117019159478976566) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1022435875822960708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 792721501521838112) (lf 3424565) (lf 3424565))) (node (node (lf 8412526037914533249156) (lf 1144008871808253996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434569) (lf 1135033558256894030) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 8559964868217642598414) (lf 16980484269) (lf 16980484269)) (node (lf 3391851) (lf 96763197751344) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1044936275599786040) (lf 1204357)) (node (lf 7046766631) (lf 8412697176895033917484) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 9150612001129799385178) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 747675609643401230) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 1008905281503756340) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8265105211006091182126) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 1022418280012775438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 828743701471100948) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253525) (lf 136348502523982) (lf 1253525) (lf 1253525)) (node (lf 102816351084699) (lf 9150611980239078457396) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321377) (lf 1022435873407041568) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 8191246163922941165590) (lf 3416479) (lf 3416479))) (node (node (lf 778273) (lf 1144040758250029158) (lf 778273) (lf 778273)) (node (lf 5973286981) (lf 8265123232001670463546) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 5682236762817187397644) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211591) (lf 7969930276531855818784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 303109) (lf 136348502523909) (lf 8191291226307494019142) (lf 303109)) (node (lf 15637881001) (lf 8855473077860397006892) (lf 15637881001) (lf 15637881001)) (node (lf 134154915709076) (lf 9298276029010826690656) (lf 134154915709076) (lf 134154915709076)) (node (lf 974931) (lf 7674728318260832927758) (lf 974931) (lf 974931))) (node (node (lf 81605370723237347941498886) (lf 117656804573238) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 8855464071760653877294) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701915) (lf 1022399588717477908) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712114409) (lf 693636810013884438) (lf 16712114409) (lf 16712114409))) (node (node (lf 5972893719) (lf 1144031962022789206) (lf 5972893719) (lf 5972893719)) (node (lf 450607) (lf 1035930175722176566) (lf 450607) (lf 450607)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211535) (lf 720660608948895770) (lf 3211535) (lf 3211535))) (node (node (lf 1319065) (lf 8264925065921484406828) (lf 1319065) (lf 1319065)) (node (lf 6107553867) (lf 8855473085556978401338) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 720652910220017676) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227993) (lf 8560118002699601379364) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598033) (lf 1116987274648551468) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 9371756733043346669614) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441649815) (lf 9298276037806919712880) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 102263641718842) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 1008905279020384308) (lf 33538661720085) (lf 33538661720085)) (node (lf 8523604055) (lf 1022405086409916438) (lf 8523604055) (lf 8523604055)) (node (lf 2056379) (lf 8191075027137100775446) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 1144034160575987719) (lf 14564139161) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 1144034160575987766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 1022425979412856888) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 7305649331493499338784) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 129755929673868) (lf 1035947767908483150) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389533805) (lf 8191020979543525720078) (lf 8389533805) (lf 8389533805)) (node (lf 3391845) (lf 8560181054193896308774) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384601) (lf 1026916381612605486) (lf 1384601) (lf 1384601)) (node (lf 1062944631225090188) (lf 8412553062806469427246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987383320) (lf 1022431474018287628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072821) (lf 8560009907512451268628) (lf 2072821) (lf 2072821))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 1080962874132250676) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018385) (lf 1022413882771505178) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114800369) (lf 7674638250666331865110) (lf 17114800369) (lf 17114800369))) (node (node (lf 10805747853) (lf 1035953267547095140) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 1135039055815114806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1022435875957178438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 7305739403486046912544) (lf 3211577) (lf 3211577))) (node (node (lf 56628540203047) (lf 8264979109117012951084) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192777) (lf 1135043453861691470) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 7305604285601620901902) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 936845485690978352) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 114355383959612) (lf 1204359)) (node (lf 3825606697) (lf 9371927868729675431980) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 9298239996915272777818) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1206988890464952324) (lf 1080962875541815348) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11215841098488869093392) (lf 8265123225404600696878) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 1022425976594284558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 972858889278554132) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 981902375437156438) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 9150620987438333214772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101206689) (lf 1022408385884373028) (lf 15101206689) (lf 15101206689)) (node (lf 3211529) (lf 8191291199919214952470) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1135039056553410672) (lf 221199) (lf 221199)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 7231763265011608305676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457359) (lf 972865486616985632) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1351813) (lf 94567060324396) (lf 999907975236386886) (lf 1351813)) (node (lf 3959791659) (lf 9372026947921477763116) (lf 3959791659) (lf 3959791659)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 8191246159524894654478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95667109314694) (lf 123151745204231) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959857203) (lf 8855473078959908634670) (lf 3959857203) (lf 3959857203)) (node (lf 6510338135) (lf 1022408384810631188) (lf 6510338135) (lf 6510338135)) (node (lf 16712016089) (lf 8191048005539336503318) (lf 16712016089) (lf 16712016089))) (node (node (lf 3825475609) (lf 1026940570734198874) (lf 3825475609) (lf 3825475609)) (node (lf 1432213954629124142) (lf 1144016568389681206) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 134705812644005) (lf 1022439172344627238) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 828746997858500634) (lf 3195157) (lf 3195157))) (node (node (lf 1843361) (lf 9297942734051098345516) (lf 1843361) (lf 1843361)) (node (lf 14698504387) (lf 9150666026733141884986) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 7674728330355460833316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014184452) (lf 1144008872412823596) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 981880382318624814) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 1130481581190922252) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8559964871516177481748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1008908580038639674) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 1135006070465806388) (lf 101716973740197) (lf 101716973740197)) (node (lf 140202833862871) (lf 1022418280549646358) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675216444) (lf 7674584207470803320854) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6107127819) (lf 1035951068523839584) (lf 6107127819) (lf 6107127819)) (node (lf 1614019) (lf 1135030259721961526) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 1044959920468590648) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 963864884029079596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232238784527) (lf 1080987063388209230) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973)) (node (lf 3408231) (lf 828759092486406192) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 1116988374160179246) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384921) (lf 1044959917515800588) (lf 14564384921) (lf 14564384921)) (node (lf 2007221) (lf 738671708923527188) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 119855693643854) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 9150548929844295155764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800609) (lf 1022431474957811738) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089185) (lf 7969822184643240591382) (lf 2089185) (lf 2089185))) (node (node (lf 10738679948) (lf 1080989263955099748) (lf 10738679948) (lf 10738679948)) (node (lf 127008023044291) (lf 1144052852273938486) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 1022435876628267088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 891800691847692320) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553286) (lf 9150422824656682041388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206729) (lf 8855446079352376918102) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 6493974567954688507918) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 936849882932019256) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548871) (lf 3408249) (lf 7969885253729721565240) (lf 548871)) (node (lf 1035920284480454790) (lf 1035922479140945964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 9372026971011221946454) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114734831) (lf 7969714093854136991758) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403029131) (lf 98965106638900) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 1026916379263615022) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101272217) (lf 1022401787338113038) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 792714902304587796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022085866012676) (lf 125353251864654) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16711622837) (lf 8486511179185817124916) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600452128) (lf 1022408385615937568) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2072801) (lf 972859988790181910) (lf 2072801) (lf 2072801))) (node (node (lf 270363) (lf 1144039658604183652) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 1116994970222968890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404901) (lf 1022439175700070488) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 1044923081459990560) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1044953867785797692) (lf 1597579)) (node (lf 12416524455) (lf 9298167914032467279916) (lf 12416524455) (lf 12416524455)) (node (lf 14564237461) (lf 9150612004428334268512) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 8191183109130111352846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187981) (lf 1135006071204577332) (lf 1187981) (lf 1187981)) (node (lf 11879702697) (lf 9371927869829187059758) (lf 11879702697) (lf 11879702697)) (node (lf 1126020317460381850) (lf 1130522263255973902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466033208) (lf 8191291198819703324692) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963853893275631750) (lf 1026938371845161046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 9372062981116543303732) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 1022431475628900388) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 999881586957320214) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 1144050653720461432) (lf 778263) (lf 778263)) (node (lf 14027399365) (lf 9298167921729048674362) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 8560289137286418513952) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1026915281966759980) (lf 1044949469739319376) (lf 319495)) (node (lf 12550774955) (lf 810743595673223214) (lf 12550774955) (lf 12550774955)) (node (lf 103367511432038939215052822) (lf 9372026978707803340900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 8560226076996030562318) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 131950455947318) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 9298239972726016966702) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 1022425976996937748) (lf 69825364451415) (lf 69825364451415)) (node (lf 1024123) (lf 6789122477532624715798) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 1117012563281772634) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1035945568885194806) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1022425978875985968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 999883785980313626) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 14027366541) (lf 9372080998813587701818) (lf 14027366541) (lf 14027366541)) (node (lf 1859787) (lf 1044912086343712780) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 792724800056721446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 837765197128482862) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 1116988373153005614) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061472918) (lf 1022407284762116108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 6493974571253223391252) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 1035930177802911802) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 8264979113515059462196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139653010940122) (lf 1130517865746268182) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902529118) (lf 7674593214670058078230) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111115) (lf 1117015861816655968) (lf 14698111115) (lf 14698111115)) (node (lf 1876165) (lf 1135032458745249846) (lf 1876165) (lf 1876165)) (node (lf 9076870067985174806694) (lf 127558583386172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 792721499374354464) (lf 3211569) (lf 3211569))) (node (node (lf 125906229502117) (lf 1080958476085542956) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644899552838074382) (lf 1117018059967332430) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941733) (lf 7969669057857863204878) (lf 1941733) (lf 1941733)) (node (lf 3260777) (lf 891809487940714544) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 8191327247407931654200) (lf 548899)) (node (lf 2751782949) (lf 8412679162496524402732) (lf 2751782949) (lf 2751782949)) (node (lf 6107586579) (lf 9371954915616207143002) (lf 6107586579) (lf 6107586579)) (node (lf 17114718383) (lf 7674584203072756809742) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 98965106835508) (lf 11476885643) (lf 11476885643)) (node (lf 1071953480082866318) (lf 1135002771931119662) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1794139) (lf 1130493675953225742) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 8191147083631627206676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220755) (lf 131950321729614) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 1022424878290599968) (lf 123710025179297) (lf 123710025179297)) (node (lf 1144052860462170336) (lf 7674737329858134196246) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 6375612439) (lf 1117019160485757030) (lf 6375612439) (lf 6375612439)) (node (lf 5973286983) (lf 8855401027962940342330) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 1044959923018727518) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260741) (lf 891800693324169248) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 9060335621) (lf 999906875724759108) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 9150611975841031946284) (lf 15637749925) (lf 15637749925)) (node (lf 134154915823764) (lf 9150666047623862812768) (lf 134154915823764) (lf 134154915823764)) (node (lf 958563) (lf 78071500079118) (lf 958563) (lf 958563))) (node (node (lf 3154255887) (lf 8926117942) (lf 3154255887) (lf 3154255887)) (node (lf 11879686289) (lf 9298167915131978907694) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 1022439170734014478) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 1044916484390486036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910037) (lf 1117010364392734806) (lf 1677910037) (lf 1677910037)) (node (lf 483375) (lf 981886979388424246) (lf 483375) (lf 483375)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 720660606801412122) (lf 3293453) (lf 3293453))) (node (node (lf 6509830169) (lf 783720896786710572) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 9150611983537613340730) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 8559955859918876213260) (lf 909387) (lf 909387)) (node (lf 3473751) (lf 828752495416639524) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 1035922481355735084) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 8855247898978539700270) (lf 11745452171) (lf 11745452171)) (node (lf 135804653084887) (lf 9372026979807314968678) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 139646903238710) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 9372080992216517935150) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523604059) (lf 1022439171136667668) (lf 8523604059) (lf 8523604059)) (node (lf 2072827) (lf 7674566193072293806102) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 1135026961925505114) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 1026940568519524406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1022439173015715888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 6493992592248802672672) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 8486313016404165951532) (lf 12013854883) (lf 12013854883)) (node (lf 114362766885004) (lf 1135024762163740750) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224444023323630321834) (lf 5903624714399380570126) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490145) (lf 828753597075750950) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253521) (lf 981880385338818606) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907620) (lf 7896044228741662457902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 124803965485068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040053) (lf 7305631310497920057364) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1080966174210916410) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 9150422829054728552500) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690051161) (lf 1044959918186889238) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114833145) (lf 8560036930209727168534) (lf 17114833145) (lf 17114833145))) (node (node (lf 10805797013) (lf 1144037459580928096) (lf 10805797013) (lf 10805797013)) (node (lf 56630687899719) (lf 1135033558256894006) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 124807723843652) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473717) (lf 8191147090228696973344) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113556504708) (lf 837764093925867564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 1117024657037197390) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941677) (lf 5903651735997144842254) (lf 1941677) (lf 1941677)) (node (lf 3457387) (lf 999895880608219184) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 936857579513495612) (lf 1335429)) (node (lf 3288670245) (lf 8855419034664868462636) (lf 3288670245) (lf 3288670245)) (node (lf 1728659) (lf 9298185953719744233562) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 8191102044336818536462) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 8855401021365870575662) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357961242) (lf 124804099702798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 8191183112428646236180) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147957909) (lf 138547391594574) (lf 12147957909) (lf 12147957909)) (node (lf 137451504287914) (lf 9298185932829023305780) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101272273) (lf 124805307924512) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 8560181045397803286550) (lf 3514795) (lf 3514795))) (node (node (lf 1812127759) (lf 1117024657909678192) (lf 1812127759) (lf 1812127759)) (node (lf 7047028805) (lf 8486484160886587736122) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 6051171644292049518604) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227975) (lf 936836689597956128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 565253) (lf 810742499986800684) (lf 8560226107782356140102) (lf 565253)) (node (lf 8560118009301034123428) (lf 9298194935630231552044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 8560172033800502018062) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 119855693643830) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 9150611976940543574062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510338139) (lf 1022401787740766228) (lf 6510338139) (lf 6510338139)) (node (lf 16712114361) (lf 7305604289999667413014) (lf 16712114361) (lf 16712114361))) (node (node (lf 2214797333) (lf 1144031962157006934) (lf 2214797333) (lf 2214797333)) (node (lf 8523276335) (lf 1080966172666970166) (lf 8523276335) (lf 8523276335)) (node (lf 130307766132933) (lf 1022431475763118118) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 8191075029336124031002) (lf 3244303) (lf 3244303))) (node (node (lf 15100813465) (lf 8412499018511429255212) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 9150620990736868098106) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 8191075021639542636556) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 936838887815741476) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335897) (lf 1135001673023848492) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 837765192095285294) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 9372063014101892137072) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 675621311992741908) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 963872583899070522) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1026919677798301748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523604047) (lf 1022407285433204758) (lf 8523604047) (lf 8523604047)) (node (lf 2072701) (lf 8560009908611962896406) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 1144034161180262490) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1459221259681832964) (lf 1026943867054456886) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 135805324288199) (lf 1022431476971077688) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195173) (lf 8191093047033168429088) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 9371756731943835041836) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332327052) (lf 1080983764853276750) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584194605) (lf 5682272792713718054926) (lf 7584194605) (lf 7584194605)) (node (lf 3424613) (lf 7969930279830390702118) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646745) (lf 1035923580867362862) (lf 1646745) (lf 1646745)) (node (lf 1062946280693858444) (lf 8486340039101441851438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272279) (lf 1022435872064864268) (lf 15101272279) (lf 15101272279)) (node (lf 16980549813) (lf 738671706776043540) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 1144016568994218042) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 1116991671688085556) (lf 3691307031) (lf 3691307031)) (node (lf 53332690018337) (lf 124804905009178) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114800353) (lf 7969786155846221561878) (lf 17114800353) (lf 17114800353))) (node (node (lf 87971266199692) (lf 1035953267681312868) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821732469624815622) (lf 1144046255204073526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 124807858061382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 7674674284960909033504) (lf 3227961) (lf 3227961))) (node (node (lf 88858040197222780681601030) (lf 8412553061706957799468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502259728) (lf 8265123247394833252438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584210991) (lf 7674539167076483022862) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 972874282710007856) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 999913472794427452) (lf 1335431)) (node (lf 7046832169) (lf 8412724198492798189612) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 16175194321) (lf 792711605917188110) (lf 16175194321) (lf 16175194321))) (node (node (lf 11610988683) (lf 1080962875676033076) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914795094032) (lf 8486484154289517969454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245001371) (lf 1130512367651176462) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 81370034962452) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 981902375571374166) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 9150666023434607001652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 1022413883442593828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227913) (lf 8560226081394077073430) (lf 3227913) (lf 3227913))) (node (node (lf 6375563279) (lf 1144046255673950320) (lf 6375563279) (lf 6375563279)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 7674485122781442850828) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490127) (lf 8191327234213792120864) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1613957) (lf 963864887317676076) (lf 972891874896052304) (lf 1613957)) (node (lf 3959808043) (lf 9298276000423524368428) (lf 3959808043) (lf 3959808043)) (node (lf 47834326425623) (lf 9298194966416557129828) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 8560181040999756775438) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 123154362794038) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9150620984139798331438) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 1022413882368851988) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712016057) (lf 8559982887014198624278) (lf 16712016057) (lf 16712016057))) (node (node (lf 5972959257) (lf 1026940570868416602) (lf 5972959257) (lf 5972959257)) (node (lf 1515697) (lf 125351037091894) (lf 1515697) (lf 1515697)) (node (lf 128108474179749) (lf 1044959919260631078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 7674674281662374150170) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 9371729710346070769708) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 8560081960708442816524) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 8560226089090658467876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187975) (lf 810743599364210734) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 1008901980485500974) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 1022398488668962828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 7674539170375017906196) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1008908580172857402) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 1144013269854765108) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612375) (lf 124804636573718) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050138345532) (lf 7969732112650693017622) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107389979) (lf 1035951068658057312) (lf 6107389979) (lf 6107389979)) (node (lf 15369543875) (lf 1144037459110920246) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 124807723647036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 7674593220167616217120) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 981879282806997036) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232104501263) (lf 1117015860944044110) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 6789077437138304417806) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 7674674293757002055728) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1006739467) (lf 1135002772535476270) (lf 1006739467) (lf 1006739467)) (node (lf 3288719375) (lf 9371783754641110941742) (lf 3288719375) (lf 3288719375)) (node (lf 136903762043081) (lf 1022398488803180558) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 119855827861582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 9298122882434240004148) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555735073) (lf 1022435873004388378) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980582641) (lf 828744800982728726) (lf 16980582641) (lf 16980582641))) (node (node (lf 10335977612) (lf 1117018060839911524) (lf 10335977612) (lf 10335977612)) (node (lf 963880284776317062) (lf 981886979388588090) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642313) (lf 124808529150032) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 936836688792485920) (lf 3473723) (lf 3473723))) (node (node (lf 127005338443943) (lf 9297996777246626889772) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948553) (lf 9150593984532266614870) (lf 16174948553) (lf 16174948553)) (node (lf 8523735119) (lf 6789122473134578204686) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 101161244262456) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p29073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee23a90d180ba43443db50dda1ba1c7a876c399027e140423a83fb21cf1ed486ec8030f4541ae4c3898900f5417e06d807aa0ab055403d504f856a0acc03d46cf8c120a3a21ac6cf20a910b621686450869107e8a084a70b9e108420f82490fc30914017434d869a0d2421547bd85920b1c88447ad90161eb23cfc41309411e0e3e8879e8e2b1e243c1446785460a3a18dc7fb0fc10c5e87583170de62c9218bc31b16060c5c57786cd0ba216f42dd85ef0826274c2538325047a056487d8815104a1df482f8ada8637119c18b8aef06361bcc5928715102a20943de90ed07791c5636685d10db21b7c3338325162a17a44e945eb881612c424a43bd8d9a057c25b849886371bf458584ab21cd0c5e2df85bd062e0ef45928b03063612ac233431b8b7e0ef45818af7076a16f418b8b250d8e43742e8831b09321ef441288150db2199c2f38b14863716fc2dd815906350c5e2f58715164e448436a86eb0b9e196418b43bda242228c45083bd20d52bf640c87ca893f05a489643bd893e0c7218fc6d50c1e173c24f83bf077a441c18f47bf902a1e6641287988aa7148c2a9471595ee17fc57e87bf0e2a209c8274afd95fa44328a2c6890bf21b9a8a1c173079d441e1639106a283171c32b84a6a0c70dc42a746358f9e18d257ec15920c62c9419d8a51049a1b2486e86d5114622840b0816902ca2c0c8768499093a12ac204840b16162bf423b8317227f191c163842b227b0d7401750638676294436a824d20c60c5a89dc0d90171443619d912d14a141ae36a906aa1cf17ac5925053875601ea827d0dd21cd0c7636a904f063a414c16382c9221944e6868805ca09f1b542e6825104a6413a3bbc75110061dda89bc22f0b4544d63dc877b8f8e1dea222c40b088944ce2ad85a0a26317cc88f47ef8be61b9a2dac7ef0b69442e36a865b058e0b2488584a8a0a31b540b484a509461734828512f8e2a205a38cc719102a1b6a896c6d5049a0c6a895c24d0b9d44a61b383cca23f1b2c3e7911f0c69449e323865b085d449636a824d0c1e0c5c32786eca0e317bc8385123848e41c288fc7bd0dce1c6431688150db1208e41287bc8c6b1b2c24c84970b5e18d23e7c6c71046209c38c8715102a1efc88f47178e2e1f3a890d12114a20cd456d51218daa093418b864f15b60ce4593860f0dd9447e24c84970b5218c436c511d81ea04aa88dc415082e00ba86ed0dd15fa134c57b50dd895e1b5488d8b03083243742e181690951437686e8b270d3612bc36a86eca237133457b44678dfa2c2a230c4670c9a118288cc5270a5608123f5c7190fd616d288bc5b5102a20943f547c38e2e1f0a88ac6d50639441636a9104a227132c36491110db2205438c87bd1046420a888c4cb076a17fc364862d0c621b9c8478494a21f20643df510d877e442e1de802ea2130eec1db802ea11f423c3df50e38bde438a883c2c9005d44160b0831ca20743a441451018daa0c6a31ac6350dcd43fe294852b005d43ee2f585e7164a43ec58a50fd8d16134437350e7a1ce1b9a87dc6670db543e640b88190fe943de82d87f2a16717bc85950f5839e082a879c24d051d43c629285e9216543ae8758b26a1df02ac13850d9a1b2208a876c3b515ed43ae19c8adaa1d3202c3ef47ed8fda16d22a9c3710aa51ebe3f087fb0f5d439e3468adaa1cb16d43e087fb0fdd438e0558274a1c3052409246e78d921b9a86fc5c50b6e41c286ec4d715ed436e3de90d9904a205286bc2030c1a081a86ac04f0406183484d50d385fe01743bc90d18fe21c82867c34907010bbe01e8223038e07b2172c2e50c8e0bba866c73d2197204c3a750c98832128a079c0f301e21972863c2c1062d112e225844f0cb943168628fa107363e52862c39d07323e6a861c03b029a01ea2aec5270aba173a860c1c703d542fe17482e50ce219ec11785a0a17b19f417450b980a242e285bd0b71f160e4c7cd50bb9a220e3468950b986960dfa85bc39b072e3e2285ac39f07420f32859c6d5048e173a858c211043e3d92853c04f214d3d3e10f821b1e9d42be027822700f542b610e82fc9cd705cc73550ab893e173a854c2430bde1d5e1dc85ce8003085c005800104b607643ab829ca14f081c0168382a14b0e8420350a380a20e9403d50a18a4e1b4434c865ca13f05d4176509d875e1afc31185a28eaf1d9c4098756a133013c84c509b8446013c0e38206a133081c00b807a8f2720443c9509787fa01ea84ac6c70efa1e0438c8717102a1f0c24b84990c6216a43705093875e01ea848c8250ef941fe83f8502a11f1c54413459d8b3a12a2833c6d520cd42360d682f9068941d6290866b0bb641d2845c2c105d942262928540a10f104c839c6d320e5421608c817aa1071b242ff83b50dce18d424a5081860e0ba283fd05b0f9141f60f3852506ce152283dc6690bba0c9c36d5079989e0ce45b546e38d9e1b8a83bc52120eb075c29a50738772129a838c0ab04e541be33b90618d9e4182836c6d5062d41ae0b49052a0d31b243de87bf0e321c5440a88270db2169c3735067848e0c6a626cc4d20cb1b3c2f59054a0c71b5432390618bd61b8a3f6c8190fd9417e15f8312a0bb0b1c103505b904a208a82cc30720af046417450558cea1b8a829c4a720a3196c18e504f894e167620f8421005d166e2cd80790b39) (ReplayFast.packedGroup 6 0x11e403c807700e6166c85183ab0cf2473a8e9c5690d45474604480b6a39f10c423280ed024947368978806a39703d48e4c1470249471e11a859ea38b198c2b686a4a387091c88a47e38b8a44023c1c3b508161f743f1910f0f061ec424e83e7032e11228e0c28f0522092c10351bf8ed61c728decfa1031a3c928ddc089017943b62f390eca3730ef424c8b3702b244028dbc24d20d91fc611082130fe146d62098367085546ce20c91aaa3630d9c20884770cf210aa894c5e7225146be044913aa35b022405c51ab877212828d4c169166d469e2b4856d16c644fe2f3913ea34b436c36c51a381b602ea8d0c79d0f81467e0c28506a337113424651918e2e140a8bdc2330b3d45b61da8494855b0abc156807aa2bb00ac092514f81ea049289fc67921db0d9c844508386ce19e42a4506388c2117c20e81248c8311bc35145458a4a42242a286410cf608ac2e7826703d11e6e3cd8e6b8f5a110a412c0d9017520661a4838290271fb43ee48118ada1a8a405c2c9227d2026018914e883f1b4c20f431f849a0c7a401c04b23351ebe29187ae8b3b1b4c2ce480181a243b23fdc68f20c51fe626590828fe3148c8c847e98da645ea3f3c52322b91f962f1916c8bd71b2c2f547db82e239aa298c5210a61153e291854e83b700d40ed41dd806a07720ecc03503b10d4e01b835286ab00dc1aa409b8062026a04bc031012d02660188098813b00c404e4121808a0482082c033020902d602180b483f3011c0fc41fb808e07ea0fbc04703ed0426019810886af00dc1ab41fd808e07f2083c033020d040e019810286eb01241ba437780920dda1b9c04906e50de602483788aa3148c2a847d590321f523ebc8250fb51ea641287a88e9b20943a6478f8fe21e3a3acc7f10eb11cb63f8872c8fa31fc43f347698fe21da23cbc8030fc91d7e401875e8e7f200c39f478990061e5a3b8c7890ee11d963c487648f631f443d845b58ff616d23e3c7fb0ff11f1640588088edb202c3b6479190161f5a3c3c7870f211eee3c387ba8f4f1e1c3d3478d8f8e1fa23b5c7c70ed51d863e387608eb71f1c3ad4011902600423aec8130f891c96409878c8e232044388472390221d7231ec8010c790176392805c8e3b1c8c02e471b8e3a0172389c71b00b90046389801086271b3418946d98d8e1b62370c6c70dc11b7e36386de89331b2c24c449d8d96127224ac6cb0929125e365849689371b2c24d45338a4214ca29ac5210a69463e028918ea2fb14a48be50e1809a438289dc04b2275458e2939162a24717bc89151738bc245ca87ac04f21e9435611190d4a1af013c86b50cf80a2433a88ec04d223943f62ff90fca1931b4c86450c78daa431a860c2232181427611a909c8407013c1014205809e0812103c04f040d082e027820a870701441c1438780a20e1a1c0c05107010dfe028837e870b01441c246ed8da21bb2104c04f041107ae01e81eaa0bb013c82e44a58da61292251c6d3094512a636984a889431b4c25044a78da6129a3cfc6d30f3d074e29581d2869f14a41a740bd809602f22b3c5270acd049e0268126825701340954129809a04a205dc04b017502de02580b68173012c05c4125809a04922a1c5250a85151e29285468acb149c2b245638a4e158a2b0c5270ac1157e293855e83d300f40f441f1807a07c20f6c03d03d907be01e81ee86331b5418c507b8d8e41ea2a2c5250a8915262928548a31b012c8c651898d8e4622753c03d1d4d15062ef8540854b178c15251418da6450288cc04f22311c463888010a33b033c0698f76a33702dc045808d811a173a8ccc65d01fe024a8cbc5c904a6094432e91958836107401740938b92171c04990fea3273f147ee82f51de546462fc8550a31b036c8c6518f86960e028c6c08d0171462e025804f0519462636586cd1739461e2ed81d704c546160288460a30714842918c3ea30311ec230517f882210c28afc66f22bd45f61d183a9069d45ee33784130cb939be7388dcf07b639ba753c063003e07b2752cea71baa0f6c7524f359e6a3b4c0cb8e088e331b1c38c5179a0b61f4a57ec3310652233a40bcafd102d45d601d803f22e945de33385d90db71b1c36d47638ff61d8a8bac485085945ce01c803f08020f5a8b8c2f905c91b7636386dc8f3b1fec3ce477d898e1b9a38cc7190ef945be165865ca2db0ac413b5169807600f48b4516b807600f484542a5807200f4152824304e145a618382e4a2cf075c6915165841e34fa8a7c05d229e02728b1c6050ac145864a687df882610ca2a0c5250a8116463ef880b0f35150633685910a81172e2e583d48fb31fec3ec515f890a10c28aec5f90a9d1c7e401871f00b9437686e805ca2b71f5c405881a8e8f20443a347fd90321ff431e51598956444a41bc323064a20da8abc8eb0646226a390c72100b945563d9873d90261cf28a9c32313e945464eb83231401453e890871c8f6b1ed4401914d8ea206ca8a5d14b096212cc25a8bd0a297452c5f184c51801452e26384cb17952fde5e984d117ed45265fd84b917b5432e25d84bf17911ca686587288fff202c3ff863ca28f200c3da473390221cca3d7c68f08861ebc2a747a18f424486409872890b30c8442c510d81c601ea052c0a504e524fe49f893d00f5441e4ac895b00f51dbe18d876e8e431c8408187f10e81)) (q (ReplayFast.packedGroup 6 0xf242e752b5846a0ec436185a4a56704ec074843d02414ac6246866f0d2a1972957c423084a1972956c2c506194aae28b848ca55303ec32e52a781d2040a171c22f005203cc171853d8a7a07b2952c53f0b494a8e22a8126a543155c2d0529f8d860c323adc75b0e5d4a760758102a53711741bf52998e7a040a94bc623080d4a5603f80b4a527448404c5291810a035405c528f84e609d4946c22b03d94a2e33e811905d20bb411681eaa0a700fc82952898832118a73bce871cee09746d452878f8a1a92942c4b515254a0e812901b09f23e02940c67d223610c293fd15b0a6149f606280c31ed149ee06880c71bf939e60198037006a39e293cc21103f949de1cc8d82a4eb083c1fc4f6d9eda3fdc2808ff4a4e7465423152718c9e196c2314819873e2062937c7c5105149b60e081d884d309a40f5526b807e00e41e85269a1b21b7a933c1450251499606b80baa4c7086c89c52618cc21b7292fc72d0e81497607a8126a4b719f432e52598762169292bc1d70cd614ca92ac2bb0ffd494e121828ea4a3090c2e7524f81920272926c15f0625492e0eb82d6a49317642ee8a2ca32f0b048cb90c6a48f046485e52458a5a0d52921c60b0acd416633782c120b14906293869d0cb948fe33d9088a47b16c424a522d8cd21774916523b810a00ba91cc60f0dd948de2ee86d8a46b079c1725233a0d218d2918c143024948be0f38542a45b0c9c370522b85820c62914c32b1781489e33e8119086148961299100a44702b4147507d8cf241f2910c24d218d487e05585ef04860a8c139521d8256447407b8318a43706e403d508188d6047c22246718ce2420290bc5cd04e5478e08f8691088947660a48128a3730cd41958a78a34f12648a1c3b517dd03c683280f0a09b19f408c842e966f10442174a65a1b61262078c0f10dfa2ddc46388c506660cec59b8a65236e44b4323865b05920b1c3de8165005e202c1ae8517228610ca5b5c35d08552d26128906c8f9f02ac29ac119030103c6078879f16b22dd45a884b709562d245bb870f23c60ccc19d8b3714ca14d43e74b4996a22dd45ac84ab096e03c437c8b73169218fc33c86ed0c162dac2cd91a720992d265ac84b716ea12ac07886f916e619848dc867f0d361a645a4921716d611bc8d386a30a0a1c5c40751b98df22dcc25b8b7501e21bb43058b6b168247648dc8b48a4330b0417447e38fc61bb290bc187031a3d3488e8f26a3c33c8c0c58e48a353051409250798e7a1c6a078d0790e0e03c483c870b16e613645a484db16ee2d0487e8827225e14345ba86612352104c46388c5085e478436d811915b20c8c18e8b36a4270ee49045079a0f2484c33786750e1d484e83c80f10dd61bcc909521582d241ca909c65f0c861b4c5ba83b90cf219f48438b6315b205642ec8169166e0c8c15e86db102a42441898239047a173c2f789e6a3e708f415e8312a0f341e48308b74a0f303c483c8b77210e05a41998b36a3cf11ec274416b8826421c0b5880aa3c317648da8b62a1bb0b0432e50798da6231c46286e90dd60ee4209908723c205a40b3816302b22cdc87f865d05721be45b98661227a2b64165832303a21b6c2e788150bde42444f3823d062503c607890dd20f2144425786fd16ee2d043378b730d0219f456c867916c6197c2ff86e7104e44bc8f3907b06c6279c2f780ab07ad43760788b5116b2437425591f2a1bb03c486e91f2a3c719bc38750dd81e22d448f18b5887f343741fc51e38cbe191c2578b41076a484c3e1881f23c5484e24c83bd02b20c6459b453582b244b2078cb5101e21bf45bb84af168213ac3858b7320f217fc34086e7105619848d88534a0f31c1c5ba45358a6a2d8a078c0f109cd1f3e5bb86350f9e1f0c8a2881f20f2482c5b192118bb2199c36c40f181e21bcc5ba51e18ba217642ee8b6313ce0d9c05583d481e31be45a88b59168203c427151cf811602f2078c4af09562dcc33083b508221bac37486d1118e23148dc90a101e21b6440a882309320ef40ac8b37225a44048f08253101503c646388c50ba217642ee8b6313ce0d9c05584330a920f5407881e1221146e62558b730cc20ed43658b6b0a4617ec8e786d9103a20542da8823047246e28e7c8c50ba217645b190ed06ce473c2d1822f0a91483e12882532235483635e811908591e7e1dc879ea417162487652098bde02ac1e95207a0d212542d485af0db2436437352058f961f24897905b24071b642d386e6a4031f6429851ff8ad20da42af51a9895e197c2ff866f0cf219f45b98b6315b21a042ec86e7104e44bc36d83232352421a285c3b90bce0d9c8da850b079947f623586a2a3f7104c21551f9a1b21b6a8fbc60d0abd47d60e581e8863b05a418e51f38cea2dd28f8c34906fd47be20991b521da0d9c1d8848d029e10ca89ec119058644f421951ed8c161a641d183b10abd47ae30586990ace157c8f4c2290b49479e89788c7118a176436d867d15b241ec19189e7166e448c05581bd055a04540c045358a421f642ff83b50d9617642da8239082211dc215842f06a2046429a8ad903aa075c87189e6a3cb104421551e38db2176433c8b62a3c3149c226844b0abe159c0e791df8452080a8eed10f0929476e1a9878700b947661b885fb0d1e148c8d387830ff5475e3fd86a323ab1f5c40251cf8822) (ReplayFast.packedGroup 6 0x4acc3a58354a83b054c9de453da7e614f416290bc8a7b007400a80290046446c9f98fdd04423fc410c8fab041a07b429e853f08651ece23992990f654ab61d58d4502aa1b0ca098425253e4ab4176933d283714fc2d05419831e3d9a9f9d3f31de60d040c68f668f6f1edc238529f82aa4a7aa0bc55b040d50560c78feea82705541d893e1a7c212329f8c023031a068c9f88f66a8233fa41d0837ea81f07a49aa81eca81b0e941bf540b886e04a2a04c6bb25d94fce07a8f3927e6061c7b353f380464fbc07a93f31e71501e1a08f66a80b02e470d540381f200a497682e10a7950061038fc4a7ff386c9fec18b030a3bcc07a8f38a7ef1a849fb53fb819a02629fcc08101314fde1a08fdca7eb104c25353f3833a386a9f8ce1b27df035c05c53eda35a386a9f5d2911c354fa60aa90aea7c34f842868feea7cf1d3c0d953e581da049a9f0c4770a364f847b353e386fe3f9a9f0c189031e3bcc9e08f38a7bf0eb428c848ca7bb012495c53db802a007403d53d983960b2a009c013003601ea170c2e105ba19729ebc38d07b20fda9eac13905a242b49e9d2e102114f461d693cf889a0dfa8edc049068e476a9e6c2350b414a7609b929ca79711449e053c9806606cc3a787510e7a001638f8005020544d623a913506014f1e06880c71bfd4d3e111934e8e4300cc39053c5806604ec1cc8720a7870d1c2a68374a783052492e53bf882211a29dec03901ba01ea9ddc3530e4a1e529dcc6610db54ede07592c0a4db1cec081475b81361d6c93653b581d60b4c08253b380ea01dc2ad85a2a54b0eac95253b18292114409353af8ef60bf238ec0470722153438e876103f54eb607591558276040c8aa8470a75703d487053a984320bcc17e4431882211ec3378430a74f101c9d2c5e107a947c61cf91f0a127039484953a3806e0e5489c539f811243fa6a9c5c9273d330e6618d211aa60b5466053a1818632829cfc275251a09ca9cec6131a254e6e2f693998c861b8a9cbc5250a4e2c4458a8571162545969cb91651a5d332e09f813719954e2606a9390a51b1494295928c9a474e2458e4cc39a46330c1678cba9a470b441698d22a72f086c10a8d1ca7274e4c38d53958192034463a53938e7a042216fc2df26d14e4604280b6a71f4e346a882111a7d4e3610f82151a614dde1d193768eff16d43bf8312a71709f465853898ad62c7a9b4c5250a564da29c3d387184615dc61553878ada15c461253858a5e343a3a5c78f0e954e0e024804519c54e0632586570a4e14a41c084649b0b4e0428084ff1b094e066bf84fd1af94dfe292852b045e07b29bec4b126f7102c24b53798f1a1c729bbc5270a5211341c153759a5e33441698d5ca6e701743c38356a6e31494293806500c6167a9b7c20705154db68df829ca6d7135c5e55369845a07b25fbc6e522962fda9b3cd0b1a0a0b4c65c4d879af2361c21e8ceca6cb0ebc313936381ca101a9b0c6730dc54d7e0b38163005d48be33d922ea2670e9489950d1a1a211c29aec2ff226a11ca9adc5b70b7e0a3a9acc1cf05954d5e177934f26ab17a484452a382924a8a899c22922651ede3c787b6a6a74bb40925351844e081a9a7c1c703d14d361408fc4a69719a43338a4c96930b1c5a451df8ace477c2af53498a9208bc84453478bce0d7c2a453038cc64c0a9a2c62906894d0e26b84c315094d061dc84a4877f196c1df459d8b9a0944129859ca67f102c24e533d8a4e1a7492dc41124b54cee345840b240d47e68fc86e6a66b102c99a52078956481a3fdc5230ff54ce60d18e00a66f0514093533589564cce36c90db22d94cc634284ab08de473636c91cd0d45467e1f783b50bea175425586d9103a205440f879d10461c5c1f1919f09314cbe26f86eca3af17d4291857123ad4cb60a381288faf1f5c40a510b903a1f1c30a43bf89520efc885477d8d161df2995d12f0db5453638f914ca65315dc3515327859e14ca992c8290f8a1a8a864c4d921914c8e26c91aaa643032c14e80970ecf44843b3531fa6021a8a98ec6a323aa153a98dc6a526331f143fb53178d3a157a31ec5b50c794c5611781f0a6270dc487e84d110561e741f05311895645b43e1881f0dbd4c3e14a8616a61b0d9c2a0530b8ad244fa83ec5ef20f94c261ae834e8fab1f543fa5287a50e20a2983c5770a664c0435250ed86ce43b4216843307624c16208848ca60715dc29853018faa201a900d20110194bfe162810d05d1165e2f383cd07aa422407085990b2e01ea97ec41320994bee2b58530a5f319a419186daa1ef43dc37352f782d2421a97ac36708654bce0b492f1883241ca917c5e9245d465e36a9196a5df03dc07c86af8d721abc32e41d985a60762976c0f901ee1972975c0c701321cac3c483db06e54ba696d871287af03a408243cf87ae16f41e752e7858e094488a52e5820a4b8e17e92e18ef61d0a960c38b068e040c9608352a5bf15340fc52dd844e0c3296dc72303ee09e405b52d98aae114c1c152d7819200c402280e90e414b562df85cd07a54b4e1a38352a5a3182c37652cf86a61e1c39852cd8b464b2e03a848ca59301bc24652c781c2101a1c2c3a507094b1631f864d085d4b0e2db85c307a549462f79250a5831e1c3a252bf82a6123295ec07900e2101a95dc6c30b454ae61c8871e8cef19dc37152b78782))) (q (q (ReplayFast.packedGroup 6 0xe743d984710d4206c4a038fdc83fb152c2a6940082a3031c70d40dd81ba3d9c0a88fe7074600ac1bf8455089a505477940b1805602c20a8c0dd1ece05447f4802327fa155c70d415180b200347f88e8705c603747b380d1072201240a840dd80b23a1c00e801502a603747f3921b01ce0ea49608fe482a3039c39040dd81ba3bcc0a9801d002a00ac6a18d45074601ec06b8e1b032e3ce407e80fb02a206947f741518746054c226850f25620e0a06ec153003a00540158d431a8a03e407b80dd1fce0e8c22a807b070606ec95840dd81ea3ce40068ff102a60164743803305c6007400a80dd1fca0ea49de807b1b7602fc04093dd0e56026206ec0f5276e3ce202cce87025a016409b812f027604e47b38ef31fd63f7407a8f3901ba36ec04081fd1fca09dc7f3834702a23fa41d6830884ef350c6a283a308aa07eca0493e083fb03dc6a18d4507524abc0fdc6b308ae4f820a8d2cf27f50376743813b1fd604dc7b38059025a00347f88023003a00a406e93bd07460ea41d68fe71fca3fa41a380af27760d1c9e183751f8a152c10340af87b65012006ce87003a0034057813702763d9c29e8fea815f00340578fab1d0e007400a81511fd60ec429e8f6703f601ec06a93fe83f7039c0a481551de63f7416981050e861dec9d4415183fa00349408e8705c6039c00a81030e761d04391878f07ae09dc7f2839527464b4c1ab83531fce14b400783a5214644cc2d08fc50a9607e40fd82790a7605140a891928a773d9c06193911c350f5e17180e7017e03849e28fe884ef039c08187450f764a04171801d078e3fb47f493c5073213ec05f80d108e2414c7b38437028a3bcc21e91f11fcd07f6057869f0d7e039c74381030e861dec7d582e31fba0b4c180400d801a1ad474392811b7600340fe8feb02761ae407382e300560f5c29d82770e420e3c9f146b985c6039c1c483af0e921c8229dc4371b76039c743800d03fa3fac09d81030e761d1c32386450c7e0f5c9ed81231de603fc0908465005246b4a0b8e1b23264ff40a88f6687af039c09d81030e824a0417180bf278a4e8c7f48fe50a7610142d241fda5020b8c073801d002a0ec435c84251fca1d2c779812f03fa01ec9f080bf0e420e2c1c98fe71fd211341eb41fd825e0b8c0a981fd1ece3f9c1c592d68e970ec494082e301ce007400a814900f602fc3a5872107163f9c3c3c45527c11d2e07a8f39010200541d8801d029201ec02c813702723d9c7ee830901ae504c7f48e1b086e11547f3834725d500367438d431a8a0034097813b02723bcc7f58fdd25de4a6c976400d9b76003405f82778182386c01180b8801b36ec743928101ce0b8c390838902061d0439680230056350c6a28099001a020403f8f391c3603d407e80fb1de6197413b8feb25b23f9c1c68fe90aaf036c05c427781ce0b8c3908389020600cc01582771fce155c1c045598ef60c0229ec3b1283909de1c7855884db09b42df8276815f3a1c0578ef325424a043c38f67028a1d2c17180e7002a14f43908fe5017e428c9608fe6a543350c6a2813b02723fac7ee92ef28064a6e22b9412a50300a4940453d815e3bcc3c38f67028a1d2c74382e301ce00746a18d450a7a414c7f380bf00921c823c3ce87026e1d2c17180e7004600a43c39281255a1c82940c049008e3f9ca0b8fc4a17f034409b82e301ce008c3c5c721008650123c3ce87015e3bcc07a8f39026e1d2c17180e7005601cc05f8721009206247f3929b1fdd1d2e0578ef30056350c6a283890e963f9c29e8fe5072a14e67f580b188aa0dfa057c02b1a8635140588fe7074a14f47f280af072a0e4c7f58fe927a20f5e7f794190613054c07193da83fb054c7b383a50056063c9e78fee815f3a1c097804505c6039c0118029015e14e40fe81e906121c840558dbb04e6030412180b71c350c26097804505c6039c05f872083fb02bc2968e871a8a350c0588fe70a7a3f9409782cd07ae1d043c78356815f02c47f383a51d0e04bc022811b00660b8c01481ed059a0b141eb873b0e821c8c89c80bf061242fc174854b0ab619147e2919301fe07f405793ec8613005405f90a3005207b41d2802b1a86351418485a10aae0b8420e837e8d63008c00e801500524a0229ec3a50046007400a80290a7e446c0f682c50cfa42f432e86b1254102c67438023003a0054014874b0a7a3fac0588fe50a7e446c0f6867d085d1d260668fe8816310f4097804500660b8c0118029068e15641eb82cd03da14b41aa878b0e4a1e4c058871a8ab310f402282e300461cec3a08793227202c61b980bf0162501229ec74b0a7a3a1c01483b10ab23f9495987870e9207b2959c01d002a02fc03d8155248b0bcc7ee47878a5a0d1c097804500660b8c02e878706a91d2e1c7838b1fd615647f2453d9d0e04bc022803305c614f47f583b10ab23f941a392b300ba1e1c92280290e9607b2959c023003a005405f807b02a63d9c956c0c328091d2e743853d1fd61d2616283b10046007400a80291a86351488d867d0d5e0ba4a09933d0b411566014853f03da0b1495690bc8a7b04bc073802925661d2439e853d1fca14fc0f682cd020914f695987490e7a04bc3a583d70a5a0b340f642e3a7e63f741108ff104323eac1098fc5041a00a46a18d450a7a0b8c2ac8206a83f065c70d474b868e) (ReplayFast.packedGroup 6 0x185a3b2c32704760a5c83d91870eca208294cc2fb0d0e1a9294ac137279144d60a09134901705049ae45978cda165a1cac65b10150d4e1ca8352a50308649d751db8716476a3adc20f0eb51c7610a871ca4fb12cc988527b82724b928ebc68f23ad43b633c90ec8f0713343c1478b873a1e2a057c681015d49b609892d6a49317fc989523f87624b328cfc4c1233d47be33c91ee9c4f182c7134e878d363a1a3a5c39d0e951d1609c87448d9f0ec4367453d809a14f290dc1392769482e09b8102a38b085496f41d9843207628dac2352575464e34191c48f7708bc3dd513382a64f7a358c1110d6144360a193e4a20b08bc95250dd846a4a7a86ac229282d433e2e993029aa716e46a947fb8bf61fea860c0c1252909a61158268a17f031c93e509381a649ea3f8c6890fe1420e336920aa0ab17549244fe78cf246d23f3c6890fcd3f9634c92d09fbb071c86a4fc5873e433a7d5c03d2181389e34c91de8fc3062c0c78e268d5f0b14357467ba2121ef4882441f815614941dc841f07aa173c0b1816706be1f820f3c67b03ce438c9a38249048a00bc162810d05d93ce615891229d0f182c968845d0acd392611890549b7718342b14d45845607a26a1c3af0c4e08cc2d248038cf2151a3ddc3ab28351ede34e85648f67011409a871e8f2b07a491f81ea850f093c143808c8f27036c8d6478b84421e1e0a0871e8e97050435084748e9303648e8474585a60422394c72903651c4e8f5859a8d9f188c35e85a48d7708cc84940918122023c2e746b983263782359c3c50b9d1abe161802e8aaf17842e7453d828a44321a9c7b706a514ee36a90dc8a73036440144a587420e02148c07325910a2614885c505110f5e2f2936087271294253841909d10dde307824d06860a3a1bace49087a38f21b9c5d325f50c2606b91ac85c7106426f84a083f70aac36741518baa4be2057c66123f10056724904107b640e2008c3710ada1eba007c12f254d001e00793f11de6001c03a940a801f07ec9f88ef301da3a1c019800705c6039c015800f1fce00540578ff1045208bc11a80111f8a3eac7ee8feb008e0b4c08287410e8a44e43dd83d708e23fbc27684f51fd2188c95e40af815e3fac0078fe7002a07ec9f88ef301da3a1c019800705c6039c01581030f661d043a286a10f763f7423882271f8a011c89c83d71fde13bc7f640af801e3f9c9f88ef3000e01e40584015a7e23bcc0038079005600547f8839d0a71005601593f11de603e407b80151fd201540fd80ed1d0e03d479c800701ce08bc11a8fab1fba0b4c0088feb020a1d0439693f9072a36ec1e38fe480234fc477980f701f2001c03a80791a8635143578786801f4fc477980f701f2001c03a80791a863514007838f07160e447f58fe51fe21abc21293e108ae4bb2007d3f11de603b4743800700223f141138fdd04463eac16982291fe207ec07a8f3901ee01d41718d431a8a4ed439d87410e8a1e4c3ac87bb015e3fbc0a8837906e6003c1a381dd1fca15b423981291fd6115c9574151800e01c401183df280902be9f88ef301da3a1c01982e3009207ec00380111f8a088c7d582271fba03d479c93b50e8244e4038802302a23d9c1ba80af06123fa21bad3f11de603b474382e303f61d043a1877b0eb21cec3c9800700223f141138fdd04463eac16982291fe20de41b9800f03ba15b41804011800e01c40119405000e01c40118011015e0f7c7f48fef06124ff47b34309a7e23bcc07c80f5000e144c95e907304ef1bec2734011a7e23bcc0fd80ed1d0e039c008800f06e64a643ca4011809207ec9f88ef301da3a1c01980f51e72001c171801106f20dcc2a683471fe23f9411782351f563f7413b91390e824ed213bc0c7018209da008d3f11de603d479c8083009207ec0768e8700660b8c07387950f2600443898347018e03047f282779fd20f1c6dd41fba7e23bcc0768e8701ea3ce4003807500e201e40118d431a8a04ec09c8feb1fba07ec97686bb27c211447f780b9033e386a0fec0fd2551003603f800c824703046dd40dd8bce420a006c0c10131001e00380ef01da3ce4779800d03063d9a02cc3a300f500561c4839b071a3fc47f38d431a8a0e4c1cc8fe500b23faa006c0070296003400a93da80b3109496c865c802b03bc79c80ed1de6035ca0f400d800e03b4779807301de3ce401181972809001e13b81fd028a048c0068ff101ba3fac1ce80591d0e0b8c073801d002a1c8408180490086001c3a08fe71c361e3c06b807b073e0d4c7f241fd824600347f880dd1fd60e7402c8e8705c63d9c0fe8fe90a024f220fec27701ea05dc7438123001a3fc406e8feb073a016417180e7004603843c54123817e09dc00e8015024601ec0a28f6702a3030c0648308824700347f880dd1fd60e7402c8e8701ce048c7f480d11ece3fb427d81030e8a1eec9fb8474824701dc0918fe7001a3fc406e8feb073a016474380e700520e9c7f2834724da1e4c0a881fd06ed0546a058276824702fc13b802306ea048c9ed83a11fd202e40a84375817e00347f880dd1fd60e74743802b06ea3d9c85f941086eb09dc05f814506ea4f6a1ebc45d07ad09de0068ff101ba3fac1ce80591d0e0b8c073802b1de601143908277086e10f47f383d786fe0dd61d08fe9019a031c184d3eb1b7509de08187450f76)) (q (ReplayFast.packedGroup 6 0x12ac24a8fa3293a392c0c2818b1e9a3c9c07a8125022a5072a4ed3ed174212dc8328bb9092a12ac7d1920d102a208ca4e8f4d02f6060c08a810f024a3c9aa4ec48f02b2022431a849702da2eec20580ef171a060434d92392711526e07a948b811205b224ad3ed174212dc255920d102a208c82d948b0c6218b43308495176e16bc37c86e71775522e9f68ba1091e09dc5da919f170550f608a842ca41b48445d5913f06ce483436c92370baa27e45da80ab0c460f3a906c6610cd22edc9068aeaa7db23a447284ed0e0e1bf4385870d17722eec5db8bb50baa17cc34086612936509c41588290f8e1f140de943d2916185435186a50c2e4fb41cc821d0282034ca4b90d0a87b1c1c5dc870d176a1c2c5db86fd1776526ca138827225e5274575907b13f250f43cf549d88264bf428691aaa9371bf45dd84d7170552661b1842ca92f10dc2755495878e10b283bc35106ce41dc5d554938cf20d9c1e79349212d52460598deaa91715a42bb948aa91f12eca46c68b0fdd522e89f8baaa9130fbc2ea8503102e1b62a40c81d10361f643e29480a90f1a04373548589564842a41c1d105955206a2691fd17550a0e208847b08c5073611281cd0506080aa3fc129024a1a5c976547d875200fc02580d91c9148068c9856d240151ee1649114a8f30ee493554778f3e14948f7844b1fcd51d62f7824721c602ac1b381e10cf60f52a39c67d05d950d6916832703ae50d440d54718232486633e9218a8df102c262916ca8db0d440808432a8d703a439054218bb65082854c6d321514ef62f393bc8eaf1b4c3ab533b896a4cea8f7d1ef0a1719e4285526ba2e649aa92bc5db24ad46d61d891b4a5d3011c974513d8c8e44f22f6c5ed08694c062ed856d24ae4c048c954698ada311a9ffc69927fd29061908a40a8cf073410544db89b646aa589c5710ada2c4aa32d10f0bd54ff62f293fc883f4d74369841ea8c71f1ca3053198ba615dc994931928c317d41f78614a8bf17c430a53b58bea0fbc9da5235823248d2a2ec3ef0c31516e2f98614a8b3097c99047678ece0a72a2bc367253d51563e291fd8cf244fc1b3856923fa10aaa29c0ab02fd512633e842b085e0d8ca245451837a1f3aa27c3912299142e285879ea533199494c544da19e4ca41a8846b08554ca63319328a8970ea421940a5855a0292a24c11700f5511e1a88432a88b104423b904ca88715c43fd54418d3a18342b0426b80e201bc186426784ce09ac2e7543f8c0a158aa1ec51124254fb6351861508d64fb21ddc0a107760f4aa1dd12f28351f9e2b887e6a873183498b45878c0a1a742c3855ea86f05a49d7c3b90725437e2bb93ae883f437c20f44218256447421054358eda0b5a935c5e124d54b0e2db92c288cf183c23354338baa1b62961d2c307aa50c61d38406a85f08c4861542d80de0adaa15c03f00720f52a08c6d5236e1964a08523d903620543ff8823247950a619c8b30a63f15dc98f90cea84f1a043f7508fa11e1df29f0c5f30ef91f4e18990910fa52c3e1da93e0945328a41938b0ea84b0aac1444e6b9cd620a2a11c5ff09ae1b9a2f1c5e304e5494e15182732522494a3f5c5230fd550862b69256984715dc611541f8ba616d2a0ec17b0302021c0b6541ba0aa1b62a0cc69b0cb9463e23483a3231d12a620c84df0951505e01e803b05d95056307932f8d364cba9b5c4d526d5504e20290ae97a7504c26b84cf17a5504e60784cd17c55046304912aa817118c230841b07015026368860f2255501e0b4922aa80b0ee4171526b80da00fc01c8067274e49aa7f9c4ff1fe5477e95d91dea80728b42b68a34a8034e441ea53ff8c16157a9fec03f007a15229fdc69b08bd10862109072a7ef1a847c353f387720f4a9f8c5230bf60ed42da47718ee220829f6c3e90a3d4fae2f383d08cdb19b495253e587361c7a9f1c6950abd4f8630185b4a7bf013c02885668b3b17c42ce47a18f420fda2a8c5f10ae21a0c2a853dba35a0a3a864c16921914f462b886830d494f3e2fa8616a2df00ac016916ea79302ac96a9070a787106432e47eb8bf61faa9dec02d27770d7c95253b58ba615dc30a53afa19e1f563ea8614a753182c34c85608f070dc43c187faa7473e9c70681a51dad4e462de85cd04e94d86948817ca6bb00f401c826ca68f3f942cd532382da03bc0c0531b805605b298ac1fd02d94c4e05383ce8eaf17843ab52558d0e4952988c1df04e94c1e76881a51c0d4c0e7008ec9034a3e1297dce091da606947d146b9a5f61ae478552fb831e062c71847e18fc23de476381a51bfd1f863f08f010326377a977c0ab030139ce7278e73034a373a8eac1f523a916762b88616877f16741df9114a5d715dc62852e587860f2c2e752df835a060296cc5d3260d4b5e2db85c307994b462fb8616a59f1a542b052cd9c5e3e0c0c58f0880bb01743d383f6a59315a40ea8542a57701441be802ea567089c102500fa35a0a22803d00f1dfa11048034c418ae23102958c60d0402074c98a8560a55b2fcc60f84c5180d44ee145913b05254aa69a485a32111475634185f10ae215448ea86a4a54f0f3c1e9803f22114a962a4934903d147763be840b098e477441352a18bb2199c299529f877202ac2f783d4a3870b048e150978806425a3bfc6cd0efd4a6e20c9322a51f17bc9475187a636) (ReplayFast.packedGroup 6 0x1a5435e85648f5f17648a2856b28c620aa377c50d0f5e23dc23588df11c62edc0ad86f10dde23bc90688f08f5f238c257846b0e0623c45dc870511dd00462058b7311ee2edc0ad83710bf600443d7930b11c52ede305869927bd2dce33086850816014402785ff0efa20a43d687c508861a8c1b8856902b650fc89f88ef1772238a58fc3db1bd116362c693e281630e8c05892a2961f0134028846894732444487802e86bf28e4587835f09aa135c5e6435f895e26844cf835e961f28e45e08ac589ae2e1251ccac514710d6e0b4835a958b12bc8284a398dfa2e142608ba2933303b4918405980a201624cbc5cd0b7e50aa254c0d704d60d121dfc3390676299a0f3cb73177a079c83e8c1a86bf05a41df435b8952170c9974147828e49720f3c1e70cea41840f3d0f103ce12cc5f741e798aa079c58f8ac51472309c33490f109562c3c1918bbd048e44040ac914309321f0c40f8997048e440483680fb02ca26645a4802f0cb6191c87884ab0db248442e88c4306b60d7c055867b069e0f441d092a8961f43c42558b0f177a091c8808159228630b424c4b0f865e2ffa562c1e7163e315487884ab0bba2edc87884ab245a20548488823064e2b145de823d21dd2b165878ac521e212ac9168815104644b489286e917bd2c3e87884ab245a207419385dd04762fbc365927d0c722c3a0f3d0f109da26644cb81e716e62ef461382c1063205840b28b49005e431c2e485bf0cfa0464a38928b241e422c18183610a7642843ca92270d3648fa613cc2718ad2dce1958b7283cf079c0ac91c302be2ef25dbcbb718ad079e62a8c3521e212ac4cc899703ce310c33391a721e212ac8d250f196e60ce48785117827a4532878cc5721b71bf40524d3d8a56082c69e4c359332265c2ec8c34985b436c616507d9332265c18e4c37864e47e261ac1e7188530b636f8c2d0db90f9e1da946f23420f9a617c0b723a24892616c669163e199c62185dd20fa28e2613c33916e52ffe90f8ac497bf056430786ed095e05a460d84ab234d0c7e347831e974b133424c4b5b8a42507a585c0a107a92ab629085d9222e45da38cc7190625289629385250b4125a62ea86da92cf159c2b0834b2819029605293151749154e11781ea888f0d84219431f8bf6154a052c0a51616488492940a5986e02945ef416ba47a48b2052c6fb26f22d6c19a8aad0c1e0294149913b01124402052d0f1186a30bc5ad8335155a25a44b381f32786193c32d82c7059248e4052912d02ca00bc1ae87bd072a11341a740a5814a2894327907b10361eb440e831b0fb248e425786590bea25a44b38bff09c61a4408f8553063e30b40b5836927fe15a492b85e7184d05ae4b48967088e11ac0b553c3a0da4de61269253955a0cd45ad50f18de630de61b833916b502960528c2712d2259ca3a435b969217a4123860b21e2494c1a58e26814b14b405580a5048e077e5a4928e814b17bc4b48967238605940b082c10cfa091ca38811905da077c0f2802f223610cc826835b02aa029403d5329810e00ba98ec6d327854c561958b5aa5bf19f401e803b05d545268a59148a50f3eac5c6c567171a1582937ce0703463b42008c5fb002148363419318a1df057c926863b092d41de2f79400a02717bc8774c498d0a0dc42fd8c488c831a143204ffb8bc210041dc83cc9d5b17341e64dcb877213a42504c498ada4c725f2c2650196098a5ddc5170a363e623bbc13d03661ddc17e4bb98d02509c937932894cb0564532423f847e2c3a5dbd11317dd2ed60b983d2975715ac3fd47838d1e1e0a5d0c56b28bd2e5e3048756971b0e9411785a49707431c2e286ec966b0fbc5f24aeb8d0617542b891cc94ef0eb49b149f981ae02da475c5ff09961b9a473c681250e509a472c5f50bee2a423c2c1bd068919fe2b8856b1891197e9bc8584889f0e8c1c144298d2e1b120adcb83089e19bc5db842917761a040ad8b970f3e12bc33a8bb90cf22eac2ec867d15d6197c2ff91f9064e27e490f88e48853056c5cb844f0f3e12bc33a8bb927da2e843378bb70cfa2bac32f84df171a11bc342867f100e203c897871720f627e4909929f01560fa421492df0a1119fe35382fb1669113e0ad8b970826239c475844f13f219fc12285cd094e4d7c3a6c35d253d19fe22789f90f0a056c5cb93ed24264a7c8388363055e101a227c15b172e104c36988e711d6421c0b3816321fe1e145da85d720ca2ee49f68a770cba19fc3cf874d15d64bf408c844f086619c41748363060a12323a6c15b172e1e7c25784130cd241ec40a948120b62edc3f7874c94ef056c5cb908702ce058c1dc841311ce23ac15c913d15d619a483d8327103a206c3ec876d20ee10cc080817305b60f540eb85e7175523a615890708f0b1bec5dd878511cb0cec53b45e38562178a3c2c15b172e239c47586090826421c1dc85e102c6059c87f875704964d7c1ae83d502e610ca3a6c6f917751256334919e867b024498a41aba4be003a0aec023024d056e9f68ba120ca2ee425584b711d2239424a920d102a207c411874d0e2e52740d68341068606e4282850720263fec1cc821d0282034c38f872b0f0a527c72581ab1e9a05740ad8099278a372c0ba8eac835705648e88635035609e4179833ca93f06740068f4d02e2372aa4ec48f27da2e8425b90651772)))) (q (q (q (ReplayFast.packedGroup 6 0x12c91652df8a5614a488cc03926510a16112828522314a8e10f93dca5434a440c28c98a0af03ac82b527785aa0412918c101244b195c32184328f5f08d436187aea4170ec49e6438788ba0e1a8d0c047042a1c6a8b3c6590c860ba49464d6782de03b46b3507d8b8e16e41e65061846618942cf5057826e04126b3c04d0125315e10982f503ed2dde06180cf1925275e01d8c568bfb15b42b581e684df48c40c181851905027e04f907d20ae17242dc832b066a29fc5bb85fd054609ba2fed05720fa027c19a832b14fe2ddc293815b15e614948308d671402275c0eb82fb244a17f2830c32b176534fe2e085c917ff012c027829296ef17042e4852721364a341454b7184ba4c824ebca010a4a2ecc6b3852b03de482c57945fd9a4234bc17891511a39027e6b386590c86027c2fe939b13da2fbc83e82e713ae2cf41908ade8bfb2df404f907d167a17f45bb82b113da2fbc19289d68bfb027c83e852716e22ffc53585fd0a4a2da45be85d9052a359c32c86430ad6185c3fb87f50f2244bc950917703aa0b9c8d04bff813e359c32c8643054627b45f7907d05ce46844ebc52516d2359c32c864305ce459a04fc52716e214945b489d716fa34fc5bb870916f615b45ff809e9a7f275c5be852716e214945b4856b20c2027e04f8d510b8217241458d3f04f629aa830c52717ff426c83049d7813e359c2e085c90a4e4e6c382870313da2ddc5ff8d51052e29ac145909b13ad027e2928527013e2df438287030b35027e04f90618a4a2da46b385c90cb216e43219060a2cf459c56f409f91a2359c04f937ea0c309bc17389ed20c22b7a929c5270a5608941035079821201241c89078a46333540cb8c8aa45b00ec2958529011203bc01751518a4e14ac594c229040d29068a88bc714822ca282bc6431ace196482b520b83ae348283ec5c90cb241b26b3d07d245a0ca46b385c1067e17248d3828b0a4a149c9058ac315761c242b68acca45b359c32c85c920da14942938bb302b615b4912c56b178a1c245e0507d9ace14942938b6916e215b42b58b7b0e122dda6b3c6590b9241b42e0833f234e0a2c83e8d3f1ace354413d8a7f14d60c4417b8d03241b472c677520b8a4a149c5618ac90ad62aea8e9d1d31ae5470e8e18d1097ff2ffc292852703ce51a462751e7a3ce0e741cd8d7ca3cf49dc6c451dd87220e3c6c451d39b06153469b51c39a0e153468d51a78a4e14ac9a851a5a0be346a8d0cb7d15be0c8c59e507d8d7e149c11a85250b42465c1d8907c97df14942958beea2a34544193832515e5465e2928527046a0eac2d05191854a216a8c0cc651a120974682517184e607aa4ebc5b90b9209bc4eb8d50a287086410e8d1e93af190c32c82e71aba34bc6b382cf04b6275a5d2c3b517490a8610e80cf0541444e6bb84ff1ae50e0e293852908aa0e0a878c4ab1b1541f632b8643085541861939166a0bf4e146824c5782ea05bc049409f8cb24b7c2e485250b7214ac32182e725fe154c87f809f04e5315635e842e98a7196432182e89617171c2dc8b0a983714ac2948c1a9897033c3bb4c4381aa01ea620c2bd06460b5a61ac5b9273130b61149118984f1494293807300e2167a5ffc52717fd306e9af914097ff2ffc2bb856b18a52ffe29285271882312a5f7c22b03d52f7e68d939d1a112dce1d383d295d7002490548e381ea4e7a408d38b1a7d203e16882d31f711f361d684068f5f0ebc51246ef8cfa505c8cb45e5875a417a2c3c5d52225004600885870e0e237a008c58711be11dc46a88f508d6235c2f288db098a1bbc00888f08de3411472583db20791bbe2c3848511bd1b3e3308aea8b0f161c83288f48b0f161c46d85e58bca1e7a316c69b08322c3a2c3c587096623522c3c8d5095613b42f28051009a11ac1da862d0a060fbc477869511ee17fc8ee91132222235c2ec88e30b0e056c8a2868910521f148c0913f23a623c234ac06100ca1bd424686778d361044587462d876a014402687cb0f92443c82d916d0bd61fe420488d711ee1a6c23445e591aa1a5428688df095e11ac2f287af11ea1b3c318862d08f61bbc46b86f10a061f343e487ad20b6110c87e83710ced1ebe38185e48d9f179434a850d0d9e1bc62f388df00be019425588db07724c341b3840707991b3e257846b0a1a237c2f286950d9e207c38b85030ddf0fbc98688ee8d9f1b642ea870911dd19de47b8bb702b5179647886950d9e198433288f51116179433b46cf91e21a54257846b227e15a436788f70d024c945de46cf80c601945db86fb0b451a5628684af00be0144027806300ca11ac4718695080e1bbc47a86f10d9e1bfc47b943f11e2056c3318681177a15b499246ef91c6199c2578051009e11ac37788f7101e1ebc4788681177a20a43e286a30ad215b43db815a901f143427446ef91c6017c28680650d2a101c1f486f5176e056c333850d11be12bc030806508d623c424686830ada137c35188db101e12ac8c8469591c6143446f84af00c2019423586ef11ea199c34a88f1091a2dcc40d88150f8a416c5de88f7176e056c3418810977b17fca434b7391c6199c00f8063242212ac46d84df242623dc41c81eb0d02508c83d882911161f1408c91710d4d1a5634a86f50f5f14348f3469591c61bbc47a850d11be12bc028804f11de1be447b87af02b6) (ReplayFast.packedGroup 6 0xa3c2738d3d0c4e333c6b28d2d00fe098416a875a8e67054c1e3914f02fd1c9e25f8bd28c4f31cc1ef8c7a85bf0c441e380ad007e359c18884270a4e3f141e382df0a3a10e42e386570942192c23280ad0a4a14ac4eb811900c6248c48f89271aa607b444884b3107e075c69642df884e149c7e286570c9611942e3851302de129c27140b58a4e3f1468883db07be344c68c83c718ca0034395873f0cae190c05a8cb9085e05e400793cb19a902d68a383c718ca030401883a7007e14942958427023234541c780b519aa10f43d98135041a11cc0f6869f1a0a289410d8d1a816b043c08a80ad009a453c04940018622149c00080b51f8a344205ac31105be0e9c1e38cf918e6030403f800d0e4e1ccc05a80ad0cae190c39a8ce3009a275c3134735801a1cac39f8197001e33ec0b78cc687f3014432586570cb219443218093021e10bc1c1919885bf0c442938fc506220b7c2e385250b9219642958643010648246b58cc70aa605c461a8d25213e358488a8af885bf020c16f85c70cae172432c85250a4e33e46bd8cc71ad605c40558c35094e33ec6b091150ade0fe45f6815b064a281a2b7cbe9140a0c945c043f980660e6c06380430ad615bc1fc812f0276338c6ba819f1af2143c68742df8a4e08167e28d7280030c4467b800105bd020e0ba8d6a8003000404183690b8202b42e48527040a494c8e98d3705260a0454442059b0602b42e085c90a4a16e4293862b1a920a3c13f8a87151215ac54540838cae190c1d38083001a1c9c39990c1040a189e21780e30a320cec04f86fb080d0816102819d02de0d0c67a4205810600343938733218209e4395873f224203040188043015a149c295827d0e6a20441028227044608346ae8d2f0c4e1d146c4842719a11cd61e386570a4e14ac3218391043e1c6c39a81010a7a04e4217817f275633649598cdc8e6b0f1c01f85270a561ce439a804d012603b41058cbc8e6b0f1c01f8735084e043c049804f1a7204d466c4739825a453c0b787358a4e14ac65e8cb5040a089c0998cc081070f1c0218c7d07220d0c63580c5043e020c39a8737828a453a39ac3c718c205bc62f853d825e51aa041c3a7078e00fc6318083032e3182041cc630106087c062839101c6010c056804d0a7a051404980e701da317c390813918da42bc1168c6918ce09f40e080b5238a1d8439c40018756000406080c50f120f1c1bc8c6a800314941d586570b9216e429586430e6a1cac39b800d0f120f1c1bc8c6b0f0e02d40418c6302de10bc1398c6f0f5e154c661800118cd1e1e13c827d185a31a239ac73f0a4a195c2e485b90a56190c3c58735001201fc0418789078e318c0b7842f18be09cc3d781070aa6330a39ac787008602d439a912101321e241e386230e7e14941d585270b3e471c106822f18da319c01a87450c4e317c2138c768f1331d42e385c90cb214942958643241205c461a81750aa61e223c5c5250756171c2e486590a56190c1bc8d6b241205c461a817504d21e2688a82ed1ac6332457c8d268f0f09e46168787050234da3c3c3ab0f0e0de6292852706f11e1e1408279185a09fc6984627871e1e1a16fc5250a4e344c1d383c718ca00c403f80c101321cac3938733016a09e416f8c2d1a0e09f468483798c4e45ea16fc73f0f12010c68d839105be34542138cb9001e33541bc8d0b0272088438f4379a34e346c1c8836923860de421b932c85bf0e4402186570c8611ac3c5842f1a160b7c682821b0f66266466a46e1864a1b8267bc5c707d2172432c85250a5606746b48d6b02e230d40ba911519ee32dc904928b03de33cc57cc2d5138b2b8457c83251389275e08789d69ad333c46b483e91ad7171c2dc83d29ad331c40d18cd49a1f11442714cf98a4e3f12670c5f923f1331604f864b0cae149c7e2846922962fde8658bf6888336041ed8d788873361c22084390876338a220cd75088233a264cc14524b931c602680f525bd1cc635e859a8923195c321842e870f0f741ef8d72862348c4662938719f20c440b78d0e86230c446b8849103263262188d38719f2124464c83870622143c9e58d0f03163382248c49119c2012c9188cc5245a35ba248cd6d1ad6012c9188cc5070e0c44276803b01da124487f8d7100fa021463880cd01321cc43d393d71ad20e8c1c14d6d870e145c1884387a16a343c1c38cf9254235b26b7ccf9216a060c6874d6da16a05f41c3c387216a343c1889231198a4c2c64c81930a2235c21c3cd6d216a343c18884ed2462331429385291ad6147c1cc80d1270e33e49858173193231c400687310f4e0fdc1ed8d6f1ad20e1c6705387a16a343c950815902fa42d60de8311a462331485a80ed270e0c449cc938aa16b4e1c188864b0b8e195c2dc8465216a4e029ccc64b0cae4ca6026805108c90c469c3831108a233849188cc52652171c2dc9378a71700ec58590fe9abf357c0525387a46233148868ce1270e45040b79328a70f138c18853859286257c2558992a6f305d41ea53299ade343a91dc04b24754c860a79315875a12326b7d231198a060c0c58cf9261632626afc5250a4e4e1a5cac0ed21fd124607693b08623171c2dc83d51ae235bc98a8cf90922171c32b84a1246233142e4865902ea343c6af911509e60c445ca5315a46233149858c991ae205bc0c98d0ea617)) (q (ReplayFast.packedGroup 6 0x190c8a0935f02d2325c371804f00a2324464e854d0682314c8ab8992810700fc2dc8643010605bc8a08175074e147437189d707f202d204dc0810136053404189d70c464dc20a6c3110002026c24883ab020e324c0858c950a4a149c21386bd18fe16841148c91192e041617893d481370c441d58107010217042e385c90b72012c06b809b020a054c1e99053010a08a414580b6820b020403f809b8102035c18883ab0a3a4a5a040c0010622195c3218c8b01020eac04d810702160414287842e82171afc8cb41078a4a149c830410586220004645809b01020eac32b8643020a315451241059a16342410e8d1301a632e409c80330a520eac025803f0b8e16e42958229045e341c6829367008e041c68a83d3010a00bc07381050e821d0c89c928121760bd41c18cd4820f11ac248409b8a520204025803f0b8e16e429584271a2a026c68983d307320354042802f01da042c0888cd520a64dfc09a820d046a08a41198d051a16341c684803505ea070406992e88137149404084271a2a0eac29383c70c463f1484e837918ca167c6888d0b1a12129c1068049071e050423940818096041c1d380db01020534a1784271a2a149c7e28081050a470c28c8d051a36192c29286431a161b14350809b187a075c08c8b1c829b041c0408629074e036c32b8643085e145c2034081878e146468286570c86460404081d9085d02061e38c651a12032c28c91811a36149c7e283a701b6341410d803f084e4c2c04d8cf11a1602040a68099215e1cac68391c30ebe07040fc82792345041e68d85191a0a086c01a804b007e344c1cd8107084e34541388d0917be034c2c287b319aa03b487f85b90775161606984271a2a1e8c68b84fb07f509c608384271a2a344c68d804b007e192c293852b0a52190c1428d0704e203346328085005e03b466a833f1a161b1435082f516da3f148e142718a3234141428d070382036408384271a2a4c2c68d8d130736086c01a804b007e14ac294827118ca021401780ed19aa04d42c242719a0e011c6788d1b1a260e6c682821b006a020413892930e3509c62138d1502820cfc68541079a36344c1cd8cb9020e319406682710c4e04e409d8d0b28fa3452313c5191a0a0a1468381c1008e346c10d8035007e1c6c890862727f233c2313c2851a0e0364025808911c633542c2c2f725d109c6689810718ca033465c8d1b07361464682821b009600fc2e085c90b722f7c315918104e221440bc88e319aa04bc40441079972344c025803f0b8216e4295852901aa021401780e70b0a04b409c812f0276342c66a8d15075251f43608d171a122f7c315810709da13c424684511a31161602585290a5600fc042802f01ce32e46898d1b0a32341410d86570c86189c0698d09050a341c0e0938904f2197c39381050e761c8c8e285851a211c9e19f93668cbf34141428d070382039c04280d51972335417b92db1a1a1cec93b46279a361464682821b1a260e6c313804b0a5214ac01f8085005e039c3908cb88c4f195c3218049008a344466a8585873e0e0c21745199a36012c01f85c10b8e14942dc85270a5614a428c8d130736161468582210e4e32e48b38033027234245ef862b07a6034c06a8085005e039c3998d150c4e1a7c390898b0bfa25ea313c3a91a2634240698bdf1a360e6c01f85270c4e11ec245881900f6344411180492386197a399cd0b1a36192c321846b0d421b1431347278b0a342c68d85190c9614942958643084e4c2c68a86c50d42189c134817c8c4f17042dc8bdf0c56079a2c2cd1b0a321494295822d03d6171c9044519809600fc32b83a701b61464116936900f60554a244519878e319428c825717de342412f8d0c8a33342c11085271f8a34441c88049078e319404d84271972459c09c8d0908e7032c404409b878e319468b86570c863454217839d02821a849858cf1210e020404d872b228e1d2c23984ed09de10dc2718d1883b3109c65c8c65007e14643a0872d0eb2027404d80cb001634240ec947d1a15146665c804b001e335447181788a1f0f1c1d38379094e319468480cb084e1ebc65c8d0b02720274395873f02120b349bf9366894f149429582570aa64602083cd131a360e6c2e385250a4e034c10f83fb0f461cfc3cb81070206003c096813919aa01ec6858383044e08b48e18d05187616140eb9209280511062938d23272d0e1e27d93ac80ff171c32b85b90c8601fc21742df817202ec03e82790df6027c273872718f634b45b88d4e816b149c025804f193a32c46548c910a9a4e1203fc17507a50006188800100fe02d2130c5f70ba6437a03fc31100fe020c32b8643085e149c7e28387088200fc2e385b907a605c432b86590a1e171c2538d0f01fe16e42e485250a5614a41dd9209005e4a2c88a80110a56018c29281ed0a1e054c271847b1a7e0c34661832f10c101fe188803f0cae190c1d380e305be10bc28c840700fe098460d407f8cae190c2178733074e038c28c840702a6149c7e2864b00fe12bc66284690dea123203fc6570c8610bc1d380e30a32101c1e3807f01c6195c321842f0a32101c130c6fb013e0d0469f80630b921964292852b0c8641b400882e903da330c198886080ff195c321842f02a614942938fc5007e172432c852b209e23a494581ef015a17042e485270df6) (ReplayFast.packedGroup 6 0xcc2dc831100fe171c04d83d301ca0ea401f8391088214f438d87210e7a00240848099059a3184946804d18ce39243a28c6c888316e4188807f0b8e026c1e980e5075200fc110821b042a110463693e918d11106188807f075216e42e3809b07a60de4000800d249e095c5f79165050a32321fcc137020e1ca21fbccf90621052e064929d24be4fe2083c4ed0b720c4403f85c701360f4c07283a90c52101a04dc0df0a5614941348311078e01fc1d48427000200fc32c864305da0fdc04d947d1c92052c0268051020e11041fc8ce31906335c66f83db05aa223a1fcc001026e0fe4007444188820002083c051009e010402680010296444c08384419942062c6724107800213fc1c68d2b19d634ec107853c813700041fb8137062201fc213852b0a4a09a404d8cc302121d043a1877b088211c408384ff09f234ac6ad8d8b04324ddc6bb80490a1f0e3489c410780020fdc09b852b0a4a09a4188807f084e330c08487430ef61104238874101360f1c1d48d7f1aae349c27982191b024ddc083925308e635cc6c18491872244e2238c311078e11c40004441862201fc1fb8001026e14ac2928269084e330c08487430ef60f1c220847180a603440a58d57050a0bf41788d3688830c4403f83f7000204dc295852504d2109c661843982120fe639e93e687ef0c4403f84270a561494134809b01be0f1c1d48001007e333466484ff01a20fdc02681490706392403d8cc719820834024838d222d0fde000831100fe109c1e38cc901a2333427f852b0a4a09a465d8cb507ee330c6609253043232f417a877687ef0004188807f084e51f40c58c7e85431494295938f04d2459213bc5c90a4a16e429591711a3d09d623284e281d703ac3904271880a309a049c04d172902061cc83f721ce11c203fc001062200fc32b85250a4e190c04083ab085e413408a937f01260f1c0b980a7087201fc512859f214601340258041009e1a7c3088441029609c46be8d291aea329469c838d006a0f6c93a4271900233f40c18ce48127020432b8311209a4dfc321842f021e04541d580010b8e16e41e9827506f2129c0498d4b1a9a347c09f84fd22a209c41078d3084e30eac1bc8d4b0a4e45440928d312702336c023881904e2351a049c6570c8610bc0878115024a0c4401f80810756195c321842f022a41349bf85b90b8e0f4c1fc809300020de425382750a4e4e04220881904ee33a4694825d013a1cbc3b584911ab20a8414e86110316060c13c8c27194a474467f44918a4e42721fcc3790a4a149c1069143042e08442cf8d212826347213bd38304ee09746958cd71a4a13f41384277a706202404e838f224235dc3a784fd0365024e00080810b72171c1e98657209a31dc63c84fd012509c61c7827081270c441d5837918d64dfc633821704ea000409f831107560de425385271f8a31cc024838f2299020632b8643085e045408781250622020432b904d0a4a0f1c2e4852b012609dc94781ee84ef0004061852706220e9c9c08819092211049c183c704ea09dc63e8c7718f231846398c6709fa10f410d90d084ef0c441e382750002030c293852b001a1cac38f820d040e4592049c527062202041d393811032195c321842f021e045482683c7000214942958093261609dc6a981ee8127000418883c7074e195c321842f0a4e4e0440c84910a1e00fc29283f904ee3a9c04943f980020324018852706220e9c9c08819270614a41e3803f0a56012c06d802f00f601f410683f88a1f316c630930b05bd129e06780c918d50fe622083f8892347746ba839d1af5110609f813119d10fe638d91210132318416fc18318c509de13a9383196232946548c8d18b6320c64e839d027e13f410d80c904e310f4868408180020c446c291e708720b7c220814b092202046528c8d07f209da040c001062200fc2dc852b0a52020409f8ccb026233a4076804d077600ba040c49100020c4421c82df0882052c04091e704e2129c10d821f067e347a253c31108720b7c2538043000236148a644a7806a026c13a817319e512460008441010232c41388d030316483213bc13f006a09da239c049008e34d2220c5c70b724a441e942358cc64802040c31108720b7c04082348873018c03f42df8b8e1494295920903d508d6000814b05be479c6c28311046a32c464a8c8d044200d48a683f9808201fa16fc13f027a356211ac4910002171c2dc8271176a08d213bc21b229909d601a803118cd09c60c28000846b062c4cc8cd2829703449d0409b806600d465d40818622012c03fc03f0cae16e4321842f0776043c87f40018622149c040809b00020d047e2804b01ae08d4138814b02ea09d42dc86430c96171c292852b0d8a0fe40f7834316e606f42dc86430dc605d40a5803f0096306c06b864b0b82195c03f807b04ee0834376845f0e1e443416f8439198a2f2c5e790f1179109d601f85c70b9216e4139827504562dcc03d43f98cae413213bc277080d09c6248823581ae109c0ecc085017102d6677839119c50216042808902fd020e2939397088217f42bb8b1a8003026c04080010622020c32b8643016a146c21740b5810632c405a8ca918fe172429285b90a56190c1a1834118a6325c3718c9320e232540f782d1191a096c4ea814d939212ac4e540b5807e16e4293852b0a52))) (q (q (ReplayFast.packedGroup 6 0x362c0c98ca8816b00140bc8d8d016a042c63c8057000249b40c78391020d05e603f810b0b72171c10283d2816b01fc00480051a9a16e42e3810b07a607040bc87af1b190016000831100fe109c08585b90b8e0f4c0028057026e0024292852b09e6041c05a820d038209c4395873f02120b340f6820522ca469c9ba41c1841a087c10d8276820f042c02b807f0002041c0a58c7b26ee31ca083c001021616e42e383d30cbe062c188807f0752041c6bc838319d9041e9bb8ce3279633ea05ac001000a13cc03f810b020e16e42e383d300ae04dc019804906d21c6c1c881c1029609c4395873f001e08146818d8f279602d2138c00100fe015c2dc85c707a607040a5800d0b0a0816292852705d50706292852705d631f2085c00509da000402b813700120c4403f83a9078e042c0a4838318e2444c1028049020e4a743ba8741038213fc2798d491b02114414f848d1aae1a7c10e827106010706188807f00ae00041e3810b18e2081494e8741000a0ea41c19113009205240268137006600fc6bf838d030a44e4654820d1885042e18883c7000a000402b81370066002403f81c10e820fdc6bf8d4d19d613e40228d8b26ee444c1c69139043e08746c6810b1ab50fde18883c7000a000427f818d19c90a7e0008057026e00cc188810b1b060fe4248427185a2358a0e0c00500ae00040e084ff001e33920e0c057001e33aa083c31100ae000439e929d000a07040078107078e08146388ce509fe33aa102c005000233f427f8d00820f001403f800118f2318c63084f3279631ea002c00100ae04dc0198009062200141e384a7040a0fdc083874f0ea2070463592a318e5041e0008311000a0f1c00484a7020d08160008311000a0f1c00484a700ae04dc1388205053e4f9a175c6230e610a7e0008009094e015c09b873d0382042463682cd05a64dfc633420580020c4400283c70012129c02b8137040909c6000831100fe00141e38009094e015c09b87af040b31f49f381c1a2421cf4575809882f30834188807f075208741088d5d1a6609c4512804f0916414a002c0090b8e16e41e9809b02f200141028d831aa2070410e8d5c840b00140048205053e088410f8d40840b0c44293839b0722081214fc09b00ae4a5400040058b7205e404d85c707a60a7c1fc800503830bac024838d03810fe600485270a560834103938e8383000402b813701d614f46818c7119dd001614f81c1071a012403f81550b7200240bc809b0622171c1e9800100ae04dc1d4803f014e42bc15080eb0a7a001467a8c7119b5070614f81c100fe05542e085b9001205e4315809b0622171c1e9800100ae04dc1d4803f0a4e0bac05390af1abe4e3400284771032351a175c31100fe0ea40008d7b26ee0e0c28c400580660e6c30983fb0f461cfc002429f838201fc0aa85c10b7200240bc862b0622171c1e983a9007e149c6a48d83043e029c8578d37008e0a7c1c88d73103211dc6af429f8002026c2dc85c707a6015c09b80eb0a7a33f46388ce483831b0403f417980fe0c440bc86c3232d05e604d800100ae04dc019831100fe0ea429285270d7a1eec2d0820d04523f1423981790e7e1c7c0e0838d1aae1d1469341c180ae34943a28d5482f31d4404d8001020f015c09b81b28137002400080d1019e3522041c0cf0365015e18885271f8a0c4403f84270002002465f80cf198e020c664838d199a13fc04d83fb0f4e1d4c3d2876b0b72171c1e981b300ae04c414f8cb504f231c465b8185271231fa04dc009062201fc2138cbf0a4a149c30886130e623342041c00100120c4403f8427197e033c292852b078e317c0418cd10f5e330409e809b03661d3c890809d04ae09742a98cba81370c4403f8271075213b494b4083862201fc21383c718be00c40008049001232fc06785c10b92149c10f8391013633048d38083197a036c201854d051a31fc006827d0e562aac0d7871e81370024188807f084e32fc10f83c718be00c400080cf027a4f74395800d27f231fc3c98cb681070e44004831100fe109c65f821f078e317c0008049019e06b401f8155010631fc02585e5045a32ec12e880902f204c44718cb481070c4403f84270752055401f90af197a153462f8009197e17042e48527015a003413e828d0e5621dc3af807b238a08b40e08cba80130c4403f8427075200fc2e385b901360f4c0728379001233441fb8cc70106088410a8cc127d232f2041c00100120c4403f84270106330409e809b18be032401883a90b72171c1e9837919a2041c024944e8107000404d831100fe109c0048c5f019200c41d485b90b8e0f4c1bc8cd101ca00fca3e8e4918fe01340208051001a32d4663872b02624ae2004c107062201fc1d485b9084e171c04d83d306f2000432c85270c86002406480c318fa316c7e2828528fa31cc634916705d631b42a68c6705a62c1c20084850105002600483f900010026188809b0a4e189c23880091f8a31ca004c62708e211040008137062201fc1d485b90b8e026c1e98379007e052c006809900fa000c00487210cbe063c393804d070643fc07a8cfa8e4f149c7e280b48cbf01fc18885270cbe3f143c98cfa8cbf32749bb8cae8c4f0c4403f83a90b72171c04d83d306f2000463e814b001a16166818793196114666c7818f19dd11c60248001026e) (ReplayFast.packedGroup 6 0x1ac03686e7050a027c346832d0dce00fc138803b086215041af820486ff09c401f865f0a8223b4910889c854b09c404f803f225e0cb483d87270a82197a00bc019002e0a9216fc0450a790a9604f803d065a037432f4017813e17cc2ee82570d1a00fc138803b08621b940348067007a01ac03682cd20f60c9c334881d23f20cb43e38017054a200c14242a5813e17cc2b48617052a0a9200bc271002e00fc2df824d0cda2382152c271013e1b940348067002e00fc035806d054a19b414242a584e2027c372806900ce005c035806d0b6e0a2c1038589050b0a1449240198ce619d4138809f007600fc218866f003222cc45d868b097610cc2048413116e16144658667240d006601f8271007610c400c8921013e1a34337842d086611ac20484130dc60a943d5882708861c7c37383690c1a16342f98960854b00fc01d82710cde10cc32d8409013e1a3429086c9054a25ac33387fd0576505c44a42a58b0a09c200cc09f0d1a00fc138803b086219bc36482df003220a441387ad054a1c0c138866f007600fc8b0803f04e200ec2188931013e1a3401d803f210210b2152c521007600fc3339211095610cc204865b08261ff4a0b82bb1125006604f803f04e200ec21882df0e3e183404f868d04e200fc01d8431003201b419686e70fde17fc15286ff06fe1c9e476899b244241ec44e46ff8e0609c233ac27122ea027c33a868d04e219bc01f803b0862205482d871f0dfe1c9c2f986e70fbe1b8a393c09f102a416c49590fd121d1c7e04f82df013e1a3437391450bfe242a371c6e3124212d448e46ff807e01b400c8271007610c4304837f86fe1632371c4bb098e24e233ac271007e00ec218881520b6027c45990fd115d197e44b922111c1189e2f985d523f10f8e14790d7051109be137884684e319cc1f142058dca081413845a185f60aec16b45198d02508a152c90f054a20ea238c4b5284d110625f8bbc87c7027c3728067007200f401f806d01ba197c38782ab0c120a942f0838308e215a431583e312b2260c28c893d07724e9a1f1c5690bc20a9401e80dd013e15b41f183110882242c4ae884d097e17fc8ac80af12820c941dc941102b51106152803d01ba15a42b683e30622178415586090c560fa404f85270b42110419688bb116e45644574441813e0a7c22088fd108223642ff9221015e0c9c4494441813e0a7c313890311ba17fc9108441015d189e331809f0d0212ac9039159240a140c31d883b11a61a84a1a922111190f8e2f082ab0c1218ac1f4809f12d6245c4c884bf0bfe2ef4293882b0b42232c3ce894d065a0ed447983e3049a488a28cc09f120e45642ea85188707197c4d1803d01ba25fc2ec80a500ce00e401f806d122645641c1894688e3197c01e80dd08e20c4433a8903108617fc31389970c8619f43ab8895053e0c9c0574675807a037432f803f08e20c443308681007619d4351846b085919d63308807100a44bc82d86d90956189c4cb86430eae0a7c5de88fc88e31a0401d803f12d6260c42b89170cc612fc5de882b10521f643e292570d461904452846b126219f48bf437980da019c0b5c039007e0de204fc47102d6027c32f870f0ce700ec01c803f085a145c1e7465f80d200ec01c803f00da19d42168433079e104495545c99d320b54801409f88e2182432f867d0cea22a44d585c9013e16848b98953095625ba32fc16b0c4f01a401d803f00da10b4219917326091726238816b134e16cc4c386632322233c15d82fb286916ce01e803f0cf2177c2a445a1932e1d5a0b5c03b007e19bc3ef816a8b0b019c01c803f00da16120b5c47112a605ac4674585879e1bfc203416b88e200f406e89870e0626ac333917512de12ac01f803b086224d434884b108161b2c90f916910b622a415d816a8a330c441528978894f00ec01f87de88e7175436f4471807e019c01c806d0dfa1bec1bc4441912a09bc1938842877b0ef42d990ee833f067c0cb8ed48337382c0cd8dd887f73d4416a8f7287f3196c21943f78c7e1934219438387724e9c1e74379880e0f3a188c5d90bba211a175c66126610b7e16f88f90976240a16fc4bf09a2248214fc29f127212fc47e429f896a132c4814285a0d613444834277926a00fc10288f9123a12fc7fd892084e3247426888fc84df0a8c9ae4205899e132449a41c18ce64ff20bcc4d509ae23ea085c4cf09ae23fa083c00d07b61e8205ac27d0539015e1698ea2801315dc2f985d90d021fbc41580af11ce1f64993400580020d442e385b9079a001405a814b02ea05e40b9810b0a561494134800106a205d400491a50cb205cc2e491151a1a16e432186e30a4e0a140838057238604340ad8b11064630fa0bcc0b5029600140ba8d09018a322c0878106829700041a89224821709bc6784107807214ac294923a816b00041a8807f8b8e16e41ea40058192030c03f939518b60014630879305bd0016064807f000a4e540048c7d0186316c1428c6900ae31cc2a681070096238c05a410780021494293803d12ea14bc63340b5819201fc0c38c62813700041a8907c80ff030c948807f18e2061c643407f831a320a02bc5270a521292004c3af06f10016253929116ed000618880010012001425383c701350016002831100fe000402b810b18f2052c680803f016a33ac02693cb11c6)) (q (ReplayFast.packedGroup 6 0x1ebe27e850120651e9e2f386d50b9e42cc12993bd005d1e962ea9269291d1e8e053807a8f430784051842a8f371fec88190fc89b7104c26d479785a249ea049c68f06e217ec26283b508161e6c1f04017802e024a2f2c0170bc9016600b80588f17005ca494789802e51d23c3c01728911e0e00b91de8f03005c95d4777802e425a33dc0170cf51abe00b86ae863b005c18e476b802e4d7a35dc0170d751d8600b920e8b2f005c2cb475f802e49ca3adc01723291d4e00b913c855b005c1564751802e413a1cac01707291ce600b91088e6b005c88d4733802e43fa398c017215d1cbe00b90a2805f005c017407b802e01ea394c25f04b636e2393c657288e000238fc6d1283112a6258933481b3036425444a78092129a377c2c10ddd0f9e26283e68e2b1b1c556470189da452237fc66318911b8e33c9476847f1b2c11f416b809205aa370c5dd0dc119d62e189668ce717ec3c1466d8992478a335c5f311c914ee33e853a8cbf19f497f44438822110a316c4df0c59107e2f3841e8c8b170c96145c98d9648f22c8c24b25611636331931e8aaf199492a453d8cc64b6201bc03723b5143e25a920688cf090c23344a781a2143a051c01706ce105c88d910901460f5224dc1851bd10fc634e93de87d7509c8bc90ce841f104423d82708217083c2c8810a841f0d54107810b009e012c1dc839302d223dc197942511090d56832870e841f0dfc2ab849b02160144027801f00c616341f883ef07d60ee483283930c8a172432f84a709f619ac1ed8f5d242607ac7aa820f02160ee41c980510082012c2c8853d0e1e39bc2f083548cd7012c703816906660042253c04b094d197e1bf85570b1a042c1f783b9072619140c685c98b9213fc2ed464582e205a49f985e10c2f0ccc47745db80a2012c0268dd907b63b322e4c0510096013458f8f12894f129c704458d8b1a042c1dc839320ca01342c8870f0bc24fcc0b885ac8b6723d419688cc8b5b06440d18ece8b23104c8d5844309d116362ab837f097e042c0258e4509d21064832907308861c3c2f093f3009601346f28171031a38122c4c12f258102d610891bf0169161631f864508c9155e0858413242a153e19988d48a830ce419988ac894f014402684a707b6068c78944a7809a068c78d449b82160ee4894444380a2013423d869708c90e2e340932528450dfe19c88be86ab05cc9f94311887a0052085c4e706aa042c188890506fe0e2c1bc44319e2a0f6c78e438b809601341c1c191031a37aa1bfc04f00960d0c144833b10e10c460858311067222c2188c04f00960c441bf837906860a2419c833b10c90dfe025804d09fe39140c58f1c86f301440258f991c160f6c7c8435f89f63e621aac4e712e6255c48d84b3062212ac83289ac8623014402586f085db11448ec42e9a31a02ec05c8407011618242ab416b872205aa173c5d30baa2d9a16bc34707160d52152c6d505824cf214fc07300e2168a139c54f0b220f82138c66f085d098e70f827b1c2903ae190823d057a075c33585db103a206c40a87d90ec61db4848907504c62f9462082db06260e5c10e813901d507b600b86550f7a44aa035c2bb05f601aa0e0c67d05cd05ae01a9262813f19f416282ec80db1e0438a87c31042126c2d486de80cf09b413981c903d900fe7bb8dff07b63dd201dc017023219f417492ff0cb644f200bc0170cfa00ec01f83f9282d005e00b806700da19cc0b5403d832200e60d18ec4802f027c00b86fb1151005e37d8039007a1f9404f885b013e005c4d583270b66261c0eb8017013e26ac01e917328f225bc7dc84ab12a5005e379801680d719ac92540178382027c4c38703134e198c382899f0aee174c00b88830bee01ac03685a5007609c4454829f10b64d7414a833f0c2e1fdc3c8853300af015c2e4429f802e019c01e806b04ae0a5c0eb82b71f5909c60e0809f130e1c0c4d386630e0a267c2bb85d3002e220c2fb803b007a09c4172885b05f2233c14b8687230d0a160fa831e84ef0b4473f409f8676027a138c03b007a4d7419f82e4813f005c04f906510fd015e1678056813f19cc04f861106f109be34584bb23f1027e04f827104ee20ec2d9917328f20c441374277807200f49c8926a84e3005c43c8337118909be42091591085027e00b826f04e221e4198809f11d909c633e8017013e09c4433832d10c509c62ee86e522e6129c57e88dd11a6456446c426f802e09bc138833710f109c63848017007a00fc1388277050a41ec15d82fb064e206c3b687c505ae4a6419b81d70ad2200c4394277a2e60e0a137c26f118a0a148b9907b102a416c3728383054a43f45de8277095e46cc14f42a5802e0cec43442858bba005c42f8331111222348b9889522b24bdc44942718cc219a4450426f8e122312102c67d2115027e33e916a80d31fbc00cd0d92865005e138801900d2005c380858480d300f406e88c0802f01a401f8271007610c43378019013e019c01e806b00da005c4988983100615042a485690b12266c2db85bf0ba242642f9828b052a185c3f9905b0efa129c4a640178032005c137803d01b9005e00c809f002e0a94413832d013e08142ff85ad0d1a00fc138803b08621b2401e837f20f60aec334881b0ffe10248af871f120e16244014205813e1a3401f8271007610c4372806900ce) (ReplayFast.packedGroup 6 0xbdc13d81f70332002c7a181711b86097c06581aa8423041414a80ed059a0844109c2f30405084608c8105052a03b41668e831d4604cc17a90ad0ee61c8c13d8c5700160664731817128b236ba082c119020a39740a2c1450cbe0492101c13925c60422082c1b50cbe04947778f03020a3c320a4ce7505be3b5a093c3a308aa052424640ed81da049c10f82111fa1049e0768fc3042a3f8a076c213044208747e440b184424f9202ac2f301860324068805500a602fc11282070a96080c86b81cd24a6013c05882691b3e364c0768d91024e01dc0a48da1068e0d4c6d186a104cd0d4e62e804f26ca13b439c85cf24a2179c7d58d431b2e1a7c43f434781ea061c6ca4127844a080c103804f0d760f22076c225009e050c07686bb024d09a605882f3018603441348de51c720d1c8a78352868f030c06882f31bca04f411290d7039a494c1a34353830e37da1a3c0d10186052472081431ba6328c9728e351c860d1c9db83531bee10dc88e42698162030c05f813d044a435c0e69253009e09a42a2807b02860f1c1e092b70ca6327c6408c9b069e4edc9608c8901ce44622a2c2250406081c03b83af079350e4094426985e6030c11290d7039a494c13440b185e6030c06480d1044a435c0e692530162364c6f28269990a4ada058d0d501860324068805500a602fc11282070a96435c0e69253009e02c41348d9f1b42368c1d086a100f6050c6c882678792365c13382d11b35099e112804f00f6050c6c88c5d027a0c043ba87790e7a1f4482b85831b2a14b407a82668793317409e82d306021dd43bc873d0fa2486c2c18d950a5e03d46ce87390d6509a605890d50186034411282070a96435c0e692530792391c72086a101a2030c651805500a64b9471a8e4309fa1d2c3dc878d0b0614b429782691c1d0f2605890d5044a030c02a8053017e435c0e69253009e0e8403d8143078e0f241e092b70a8a32ac6598ca7190209a427e86a1191e21fe169913490f30894101466d88de19b20d2c69d08c9067e0ce8187033237620c4c19b033e060c0c48dea833706940cf819a834b37bc75881a51e6d18be0d28f628c0704c40978e66835706ac04b45b586ba00ba11dc5dd04761b1c1da86030c5e16d43e0881d22da18c491b462f8c7218bc99947bf87de17d41da84ab07c21efca1948778b360e947e292a890e70d842a344c9818638aa24bc40b0992125a434d18f0ebd07b632c81ec90cf41ec075886712e20cb445e40eb903a1f64075925690cf41ec40e87d924ae1bec37c80a50aee258c0754715876a17d438a45e580961792431c6470cb610aa047c089011e0a3a093c20721ae4c5c0934861875e4a5a133cfab0e72099a42fc0f105f6079a0cfc185033d216e03a942c859700941654857839e081a428c9e1023e283208dc11b1e6a060c0c58df8909b38147af827d1ed10afe15e82bf15bd212e54a84c71539212634686890d162d1a23ac39908e90b2e01182ca8453013c114807a9087072c0f747298e52210a423c5f70bea17c4544484186662102422c07300f20ada141c6970505210e7db825d1b8921064208b5e8e03130c380484186562ea241dc5bf0b6e2ffa410c3390676290a40bc81717522d7c1948ab0902f205c53983371661205e198832d14bd204619a832f06762cf23d1ca7f0672295a3aaca43135e0c8452b4711a69e07c4153828a8d9306b428245b1898212f45e8455789864daa171d14b17ee1c0460741db967a0aec57941c38eaa0b8c51989e31096070c50a831d065a27da0e1c1c305c628cc4f1868d1096076c25584b5145e1c2451690550be61fbc88f882702b244bca0d8669139a0c1c08c803b014205fa0e1c2e31466278c34686c91096287c385870d145e28b4196866113ee0c7450a81c3141e131c205948d05b220a441389cd0f8a155c88782fb0d4e16c424e846b0e21070e50f870b145e212c4f182e314660cb44fb831d142a1a3423b9445139a281426588eb076a209c0e1910f093a1c460ac83192202094c1ca4635858607aa0edc9e305c628cc3d184b50d1a1984834863502b20b8c519832d13ee44b40ed42e385c61bf450f42e38df61bcc51886f9145e1984171941b103a1f1c82a8a2d0e22283c50294610ae228ac305932f233e2852388c6fb0de628c437c8a2f0cc20b8c516846f0d9e28ac7f284af102d0b8e40889f70de628c437c8a2f0cc21bec82a8a2d109612ac3888a1520e60ee43cf816702c6281417184af0dd61ba4507868508de475c5159287104205444e681190ea651ca410c5f507de207440d881f0f8e1f1438b86190d4e142414a908c9023204497b8a14902f522450248118de628c437c8a2f0cc21bec516919f14091e8e2558755a0ca28c2388c4ab08262852207c21d2299103628388170dbd0b661608b49251509061b187a283b70cdc4db41c38816283c207840d0c7618e433088290f8a1db441586810d8e287c23b89e305f64a6450286a70bfe0ed41ce915505b2086c0e185b50e1a41520e1c84b108a21240e181db0eaa1c4403e8241072a46dc4db48098cba10ac1a880008d4b198c3c887c50a661a940ea82f90381200617d86870d4d1ff640692988fcb196c33847df93920c9457240198032523a3ded44b085d0d4e27e813f06a51eee14b92d08f6702ac9c892088f5f1ebc7c784fb1f19))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d02180ce6703223742120d04d0cb604642168181060209041a3c01f227e4a2a180d04d0cb60c14923412182321844090820f060202ac0c0817f068e1b0c1d88485091651c491a82e5248e197c117865b0b3e06e4009807b02da2edc6e5434782321f948264301860204820ddc1b7037601ea180c1190cfa0c1c33882e50cb60b0c219853f0aa507e630e85a70c35051e2ea866106021872090c1470232184418281f907620d1c208848d037a04840c0434783f24ad408c867d25e9051e3088146860343e436d4147823219f492382e50cb6051a17ac781069d0b86255840c85af45dc333927e853339c472c818b1ba5051e88284328007000c0a386bf0532046430882e1256a055416b90ec85c3184400181470d7e07e216bc51b03010a3609c93d306010236127808d05190a660a386110242000a111c0c51c09048635f81f907624ad48da815501ba04840f1864d0822123428b851b210a021c39a93df0b8644a20fcc119209a10b432d910528e507de162865b01421d4a0d5c5a3176e01ea0a3c0030232184492382e50cb6048608c867d209a10cc35e910481070e3481d400b80a20e7c03d400385ea421429a814700061b040aa800b0232021c04181ab0c2639c40fb83471d9e04bc074800f0e761d1c0fc848d086e048476785ad05ee38141708f5e83f3184c738800f0e821e3c39d8723043e19f4032838907460ea43de82df1f1a3e2420a84170e6a0a6416b8223037e15ac0fc8f5e868f4eac0a341f78006002c0a380830356184ca22850d177607dc0d38ece83ef000c0a3815524b906ae08c86c102aa39d49d58ed7025e03a4007873b0e821d1c3c781ab03ee123421b812103460bdc7068f6505c3035439841f787120e8c1d48f9325a63e2a0d5c50d034e3e9a041c14700061b040aa800b059a020c30981ab05c20f241a9818d0cfa04643938ce71e1e07dc1d1848d08a6496a170c1190871071e33e872702aa013c0e387350f7a0b84246869d213506ae8e580028107000c00582cd239606ac1a3808309fe0634794435389da020a1a3c18d1e3d06ae08c8346813b097c04e41478a6a421408c8087209a105420b82230356184c82684110232002c0018147258a10b48f88565059a129c248835307923b3c7af8f950a9a10f417b8b46879300cc10f80cf026e41e21a9c7af206106ae0058353209a104408c842d23e2000c1668147079206aa28ec51d09fe1404825451da08e13f482143c9879246f428084fd208d129e24880831d9e3e348628f9501d210f48aa44919ce210e60c68e588793020c1a34223809e088a1a9c0cf01a63e6a1a3ce75031a397217ec39105bd0bd61a08002853b064c0c58f2a84471abc01781c728e508460c9818b1cb506ae8588fa11f260e3c0a44105831a37b2005c6110016038c08287cd028b04640719431085904160de800b800604640c080e100160eb40aa82110cb644fc0559473251608b400f807a8093002c0aa83ad0a2e1b04982821080170464a4a81808007002c3098003020a046402480c51c4a012c042803a8093012408c800b0c26000c0828e93043e05140d58efb1f9a003c16f82f704f61cec2b9872324f1012608c800b0c26000c0828e930066087c1668f77233a04dc0848741009240140fb92468093012424841058446038c30881050f9a0bf48264083826e04248668082820b0a7417a810505fb196c92342f58232002c30980031d2613b41668f77233a09a214ec51d044509a609b843884cf0e5c16f4223a48e196c108400380160b3410f82690406491c32d8613052a046433e86110f7a0a7400180bf080e0d140a281ab05e6025e1788ee68007002c1118269248e196c08c867d08660b3410f813902121d0c3bd83010afe1d04396873d0066184c13391392342012400182f504220f1c0a281ab1b623b9412f809685eb491c17a814503563b9a17ac1f71f190a7614a878484d3002c3098223248e196c08c867d08660f2417a83530232002c309821f248e196c11182690cfa10cc1e482f5030205140d5834702660b3417982fd0ef21da42538dab1d0209ec14e825f1d35129e08c8181037219f4923865b0f7a1156308840687930464923865b0cfa10cc0bd817f028a0f1c1e0ce590332397a1a9c0c501963644025808900750d1e6d28e571ca2097c04e827b0ecd0bd60b883c71ce109a6923865b023206f473885172099099e08482df0e8615fc2ac4223835a0a541a24211823219f40c083c70865002e0058119059a491c32f865b04223dec74c80cf026e042439e874f0366088c781818303163d0c7148793201a13fc80a4223823219f41114211a48e002c10882670266087432d81190cfa0b340c0843303ee0f1c13480330406003c17a87411eca3f542538fd884d339d47548eaf09fe08747418e7505ea312a133c00b210a002c29a82cd043a002c133813902121d0401992470cb6046433e904d086607dc9d58ed71e2e129c1e38f1e83ef01440fb4267a48e196c32f81190cfa3974111d0e1085d084600592470c9e0464172804f1fba426c2af81f7823206040fb817a8257117409541f78cb6046433e808708660d24357400b801606ae0278119037206d492382e52136193c32d8fdd0446157c03d8059073e489a082c51b2099002e082829501da04641088e991fa2400c007873b0e46) (ReplayFast.packedGroup 6 0x5ae0c6855280ab15e416f4053a69e014c06880c3020606c414c8e0f1c4a164416a8055040505260b983f9236e000c9a782fd0c2203742d290b7094205cc73c85ad0da203048f590b90aba0c5c0b581490b3e16047bd41498e36114c0a487251cda15dc1ab416b84d2014c2af93c7018e080c1798dd881831844001934f01ba169485380c0807f4a4437c86fd0c3a1c8c1a2809f0de605ac05586110796037c0b983f9108a0adc1fd90ed0b5a160c361820d0456501422691eb20da0c04a0e80e7007e01240d8839f02121c8439e874f03660fd40c881f6807f42dc01f416b8c221be437e861d07961c8c1a280df013e05cc1fc86eb0de6000c15191b7054e01641a990ed0b5a4ffc388829321320e24060c1731cf24ffc001803f009206c41cf81090e7a1d3c0d9816b0426030416fc1911c8d084e38d82df092105ae084874107de13fc966853f0b4e0b444e2403f82e6000c17e857b02d62714737803f028a129c10983f31d9d1cae9c480128e4f10cc20984e28e474a4400946cf969e2d9c5b0819f16c9025e36780971df51b3e17982f71f9919c617982f71f9d067e25586ce8027004c0cf461d8dfa027c308861d02e60fdc1e592d70dd90fe632383f88c3b4a440cd461b89920e022d6c5bf1d5915ee308859b0b3e03047bd419b8026066a264c52922dd0fee422885b09190f2e1d692c685fb05cc17e431583323cba084c00f02110c06022861a83a316b46f2409f815602841a880010da2027c37592e5084a108c374865d03a2109c18a825500060f2c1e186d10cba0fec30e41cd819e0c0204fc3a908461be404f8155026e1bf4246409f8dfa027a081c0d10991027e21381cd00921e7c1e583c3078e029c055836706a200041d484230df2184409b848d00ea16947f29291073e0d1415b9409283a039c081873d0e9e06c40d98191013d06c606880c303620d1c723433d8c1e47020e6c0a10da20d44000842508460734374865d0dd64b9421383150a1a0d741e583a90df215ec2469405067a4a440cf457b83a2109c030802f07f703ec0bd4315862a05ea0cfc19f1bde068c75841cd8dfa0732102c57b040905ae3ed8f7f1f0e38047a98f7d028a0fec0b541cd884604dc05380ab06ce0d4400083a9084e1be436880030c22123403a81550b4a07c494887e10b3e0d1415b860f25ca073473983fb0426080c1788ec284270fec109457b84460c0217ec3fb0af5081617e82048213154c08441378d363f943384049826e0122338cfc508d10bf63388f8d1d9e39c417e8f9a8ce3184c338422381a6088a361c23303551aee10f8217043a14bc7da46b38a5e0e5a338c149071a3e4a32fc091005d194e42181ef0a561972297c20d26ae03b21cbc21904423eb2133cedd1f7e099c7de428d85a20a3201ac0350a5e0e5c9b9461d8da21974a0494830b9d186e02380431bb5180e2cf8f7b04363d422d3cfb3043640522cfc21904423d62250c0450941160e027822500f5154e2a98ed905aa3be21fdc3fb05a20b4c7a9457b8fb639a41678e648abf031c0688dce8ab33c0c0c58e288aa70b441698eda8a8b06346ef453f806644e416f80431bd114d60ce81a31d65129e16f84530943010c6ec449180863792229c033272508560c68eb8840b399c7ad8f71042a08121a9c3b10d7a06ac387434788720292161c025005205b20fbc18d1bc9051609c8137025e3b1a060c5810af615d461e400d8e821cb40064013833e06440c68dd68007046400180c1209a02ac32d8013030103063088145075a03040de81d98372101a0e3c32b14d5051600180c102430d0c9e440c182324bbc001403983ca0c0c17240038072000c06b811903b1000e01c8611037a000c0a280b1837206f43e64003807207dc1a18003209a196c009c341248d000e08c817f2756000c0dc81bd036a046433e834128e2491c32f865b0f7a01ec009810b02da1be4a0292be800704840018119059a083418182c301820d1c06080b11c3a38840e38ddc818303040668e1c868f02c46e842dd832e3bd2058c03100860034395873f05ba394c7448e911d0a04cc05842dd801e042409c8ef08587369c6cc8dbf1b7a36cc06381c683ef00e409081f706820b0a01cc11900720602134c5ad1c0900e60fb803884830bcc7ef41f780c607dc1a94039823200e40c042059ed23dc476281c787360b7a04fc09f09f213fc725409f9bca063c7224049827a04c472a40398242046433e82c3060a00e402580d508a601ec89f928b0f7a00a420993892442507201cc241007204640bd8087040a048416183070232090400182cd067e01241a386d1060209a4180809f05ba37f47628f691ee2010c30180e907ea1c847a78215038e3d6a134c26901490c0685f90931c3909a624885810afe0c0413482df1d8912467b882691d2110e62b88c22868f1844183906f0e1d0b7601e8e1d09fe387a102c119017f4eac0bd409f9d1a3a2427f8e668073048408c817b0586090400182cd09da5114241848724ba027c16e834700f602fc06f80d5060209a401c8dfc813f0464120867d28e6027c102865b087210ca229c04b03ed05ae063816a88731434a0e83c309410b0e08c82e5248e0b0c89f81ea87930f247f98ff68793140427e8ff4873f06440c68dcc8483413432d824106a70c0c9234241824209020b5c10902d6)) (q (ReplayFast.packedGroup 6 0xf7c7214263875a0f3a0e4d10d0025027e990809e829b0724191814c839327d425589f2833f08bc8fa411b833e046c24d8f34824304840e48262848306340c88de084273b4c0d18e08840f066479642039c660f6c80c41f181ba44a49a7867483a7074c85e41dd8e7216d416941d38c6a0b920e4c2811f8d067e08d8eba828f051c35d8fa904363f8a0a2c155061904de03c92ca824309fc131408b844a215a03ac5bd242d0126024814480af08f43bf403f839207ba006c03f068200fc0068175084e146c30881b903610036045847b007e146c0a98611001a43b403a9346805b19e4223400d8c2200fc28d808b08f2054c103847b0372101ca0286f306861a6c20886d108d6000c0908209001a00b40bf929105ba015c9a780ed012e0a2407f820300061d54876829706ae077417e40578c2206e420386f3000607dc0e983c1009e01ec10681f121da15cc10c82130796274c57b8b151606015c1bb8aee80af08f41928714805b1844203815308d6000c0b8805703ee074c027807b041a00b439489d5139e272c4e4819f13a500b612082de801b048401f851b011606e4001800d026e00b4101c319227e210a016c03f02a6146c103808b08f611e41a18121000600349a786f3037204dc0bf929105120754104940508d643b40f7829d005a0e0410182a304ee1a1c17d83fb1c52402c29e83db0add09de29f83f507de1b3c52c876513b504de001861108f2101c34d847b0822054c368817100af43b41e784250ca50036045803f02a6146c103847b08f20824090940503721bcc1a1841108d6000c0068057063244b4880864707f243d42df854306a204dc11b829d095e01ec17686870b1a070c49f910710ea24244c284ab0475015e045803f02a6146c103847b08d6048410486f30686501400190ed00ae080e2a9832b0921003630881b9080e1bcc1a1800302e246b41018b4906ee082c11b807b05da43b41e7829d05460d44343800d0b1a070c44c83271309080e8d68611080e080a104c55d27fd080ea0281090d360e049df86eb04064b541474203800643b414e82a3001a09dc4e283ef06a500367dd8e331b8e3a8c801800d0e89048601f851b01160d0c09041f184063bec71281971e7d074e11b8097110e01ea090d4530c2211e40dc84070296000c0b8826d22460f3c34d86d1084a4abc0fe93d881171be404540ff9e0a068c715408b807e146c14892bf00f247b41a180ff0242183c05c8025804a022c9b74121807e146c14880bb01fd015e09081d300ae3b8c1798fb483a7086430984a706460c9c1a389fc82430fd436780df00ae0e7c7dd40ff807e146c1a192bf075244cc090820701fe06fe0ba83ce81ff4afc8f683a9074601e403291330c2206fc19e800303e20fe410485ad079e074c0b880a10e6a03fc39c82d2837f19e439381be8ae740341798f1e8abf184c81541218df200fc899812085bb3cec16e8e1c8abb11347f2455395a60fbc56a453f96ba0fbc5a2424184823bd2253d2451de5124657083ef15cd0fee77c82f71f950fd65ab8b3113c2219c5ae42ed917e0fbc458420785da081a1e5c611162615dc588439f80ae39fc7da93d51f590d1e10c85710646056a103c03f0a36499c22b86ed0b8616dc23c81530c220d1c212820686af0b7c1098ea9201a4f54810435394960cbc57341dd85be077436785771d524f5480643478dda1704368935285fb28fc19189fc85bf3a247f48fdf05a2080a169c02f0e6a0d3a151c3470aee15c459a429d814a0fbc5fa8a0b151a2bdc3b28be6817f44340bd403f807e266405f803e83ef0a740fb8e9b05a63eda14ec1f705a20b3c73d427784ee0d1c10c83ef05330c8c19389ee84ef015c13b8fb484cf17548858204843319fc9758c3e8427084c14b81c30aee274a109ca4d0aee2942103c3d5258e0f32102c66912d107de7d88e9305aa3ff20eec34715aa2cc45ae8323204107361d89136816f02dc00941bf8cf23f941fb84330dda10442db923f211105160a28e4f026639a2060c187031a3aca03ac3b10b4a1c4c03a805480a7137c0b6403f807e1be406080530dfa1844001826b03631f341e7416b853a065472640c18dfa03020a4c20d041203b20a3c6bb0d65030630880c114ee0d12084c0272635030601f80c081bf15ac2bb8b6c8183060404fc427079d014e2138180807f1be4001803f02aa014c116830c80a71be401f815500064b74029405b9c1a068c76b40538c2200fc06e86f90dfa187404f83cb0b5a0cfc375828b2712014c0b9801280ab0e8c8cd40538602184495a93a902aa000c1fc906d061a01e4106848d265e1134a0e820501ce07340298055073d014e1a3805b073e06bc390403fa52200fc23e812d00ea01dc30e86e9013e1c8c37586fd0df202ac1a280df0c22101c02940558322015202dc5790afe15cc61e40559bda38fc2c48e3680a705cc1fc8611068a037c15b91b7052a1bcc00185ad05264d3c06e85a50292014c3088003269e03742d281731cf216b4368805b23d642e42ae839f02121cf43a781b300aa030427f82df0442063477d40c18b4e08641108fc080ab042439e874101820fd402a81c302d60c5c58b8ae90afe0c940a340c18a7e13fc109405b82e61844001934f01ba169410380c1037e016c1cf81090e821cf43ac874f03660fd4133805503ba) (ReplayFast.packedGroup 6 0x36d412e8f668ae709fc70941cb9086072c2b9471b89661efa38cc5710aee2aca140cfd3050238ba30dc39921a113de1d2861a89eb13dc27a8f7e808f03140234715882610ba380d34d1c3504ee09d8e5680cf17bc03346e3847a1b343f546cf88de2002320c571286643e420a45a9a03e14047c242eb8c820bac40385a928c91b2e2b4836927fe056a364c46b0d91172620584b10b911b0e33288008d7744fc0e146b981ba2eca1a9c5d306a513be20584ee8d671acc26584c717991ace5eb84d117f119fe33786c4815b131436585fb0159195e242851e8bd319bc24280dd06ce1e821b9c35106e5163e0ff858f259d0f9e33086a2815b0dc4291840b22da0f9c32b87c1015a08e418d85e9052519ee06e91fd03c2028e2f780a28ca3179c328453ba18e1d8429d4657876a4394a37465186ce19e4952464b8aee495a2f4c1f3063d16f68bb86db0bba070a2cbc3670b2d088e2628bdc81db088c0768fb5042e3f8a114c1a1034e3ac210fc3a5276608a2076c21f01d900ce7a281991e0900c601980311b5108b611681e884bf01dc12f4215842a3ccc0cc8ed08b2b06740cc8dea8b2716542c9807a8a8716f42e1862a8713150c1c445e39e9a066479345c1a5ce440412981dc8b770eac11445b18b7649ba2abc187032237ea2a1c187031a065475e4215830e0852108c2111ba90e5632c86430cae19443258808817f41942a180bf063a0b8a19bc73516d600ba05fc54309d202fc896817b02fa44349c4819a83bf091c2f140bf8b6204642a18165017e0e548db40bf817e13a42d8910d03be46ec24d85c10aae17a41938a4b066e2b522f4c9b510a2524450145c1945230e20efc5b102e6150c123878903bd16c62a1816502c210b41ae8b49005d155e61c8b5d066e2aba2a1c0bf09e113f62ab8c0109a62f8a17cc6630aee17cca1388e710560be43e3930f0689084e2a1821288eb1ed423a42a38bd20a8a278c84128522ea2202c2db0ee21b6a1e5c40507960c9c8a94405961a2b9c19289ca8797289c1908ba6879319a415e871884bf01bc20340bfa0ca02fa077c13502823b1a05fc25f01de02fa12fc0ef02fa4a4412f43899e6e066476a425f81de1acc0cd414d879219ec27f84fb1c0e09f47b040ef8d6603bc88e835f0f260f2a077c6b90302443435c81810d660d7c20285c109f20b8c33f80ef04be1aec314833f26ca4d8c387838907421a7c2d884fd1ef23b547c88fa705e610f4110880a81df03bc08c84f1029a2902278c16516921ce401784f106ba4e9438744f18e6a13c235dcff909fa3dba0a6c14d066627fa35cc6b3078e0d7a35ace111dc2062c7ab467f9b6e13f46e445c189f202ac90f81810cfe1acc3808749221a17042bf467f8156060407791230cfe41c2359c4f909c11aa6326842a8b6b17bc03a907107aa092412285b48cff09240b6465f874e0f521e4c3c91eda197c7b4461d8b9e187233dc84d079213f47eb827d1c81197e27d8f6a8ca71ad4354865c8c6b104c138462193da0cac500461da45203c22e7c33901e1172e4fd832715d90e461c890308a3b14747cd8fa509f63e822e0c54309fa16ea176c2df05d916ee0c681911bcd16c67cf818d1e45169e79382f71fb5071e0e387a2878f0f1c2cfc173085907ee12681fa869f0e9c1d0834e8a671774299458386660ce459d44f989d21e7a277c5f3211e12721afc35f09dd13ce2c184f2880b101427c425d84ba3d4a2c4c1d71dbd160633791fa8497092c5cb44f9a0463e0c27b902889e7408c7c18501203913be27784f309ee13e481f44ef9f3a3e8c27a8f9686bf13bc1af44058b1216021ffc40507fe01ea2c1c58309fa13fc80d4591848a00ba279d0450a024122251c4e9094513c63378b6a86bf16441af8f9e89df13bc27984f11f29164627e84ff20811636888933a8b1313bc2798f808b073e0427d8f7e8b033e1427e90248aff382c0d18ed48aa7187c2a9457b800200d401b8d248af34a4417483ce8ae7179c952456f80020d44055807e8abb41d4a3682da85d3036c17445538c42173a2a6c2c3021203d432f43bb8bc20eec1de45498bba08f438c4543831a06446f442638752098a29ec16d033514d625b84c117ad14ce2ec81c28a5f12d42558502897f175489843cba5f60f2c793818b1c950fd629a83f4894f1e049df438d8c224af20c2c1851c063b340cb8f30830b06146fa818b1d6d06160c281831bc503b610d822101da0bbc7d440cd871a033224dc6b9260506260ac818889231b2c9f842d78bb20b5a15fc4c30b61076e15f81da888f175c3dd44158baa51821cbc6d30dc500b620a802c844708741cb40cf819e088a05ac67910e5011e02380b4877b196c3a942738bf609ca083c4b70779033606681068013199400444258d3a1e0a1fdc5cd0cf50fd66ee81991be100f601e8ddd031a37f21efc33b06661e8a1e5c18f032637a21cfc39f17a5041602d819102090f062dd85ca874719844b441478a5e051a1cfc39f097e12d4541439f954e12cc54843779e2a3cac2a68eec86af0bcc1788eea86a71f54299434780a200bc39a83490865034633c92f4818703440618e44867b3fbc8168613203d032606180c91b350b3e74f8e95059e39f2176c5f310920b9687b861885bf174c2eb81c285bb036c8e8427784ee40ca151c1e10a910a760b593a284ef))) (q (q (ReplayFast.packedGroup 6 0x4b5c05585630ca216920e2c04b00a201342a789ad099608ac085873f1266062e26583b500a2012c02690fd0816209c887849d0312065c28d8374823b419408e879f129d047608e865308ee042a08ec10b20ca153c3638051009e012c026879f12ae20cc48f90fd0d161344414822b023a047c0de851f06f211ac24280c30316252c6568e171c7a19841c5843f0e3a07143ff47478bce4fca2a7c91b12321d1c482874b0a9e23fa3a6c70d1471153e9a081690a9d1d2e48d870d12221d2439f88fa8e93007c9f08827000644bc447907b02a220f446a80ab048e0f3c1b3928e8e8f13b40854745925a18b44a242f98ba60be23a1c669186d1cfe23b8652830b0144025804d03091bc62b8804f009a07d48ea82f31ddd1abe41b8859114d1a462fa945c84ef09dc37846358ad6056a130ca4315b62b641308ad68307060c40f45c98cca198c0018b168a4b19f435783c8886b1a4425585c8883f17642b6858e863b181c2924317817e05bc31a41c9839205ea108c9c1064a2b720f6d213253e0e9c05592bd26c6107c033411b9146046c4e9873f03762bba08dc11b03ce0c7458187050e1a1bec59280a5164e17748ac8af6823743ac39f8aef062e228c08d860f03da46da08dca51063a2c0c08d80a5096e10d43798b2504762bda08dc6fd086a2c9c39f8aef063a2c0c3838b25042205640de912d023510d618e8b03062e1d0c255843516491d0e05286fd21d50c76451831d15de1cfe1958ada84d3121ca1e41d184d206340e8473ba7ea19c60b7842c88b701cc03b807908b50a8615081c688af19c422b91d88e670d3423245938cf200bc1b085928e6348640b7922a8d5318fc354443b871e45521c9c39309cd10c621d9006845710c46f541bb96921cc20dbc24721c6448c11580ab0e6606dc0dd877706c70d8c1e74733848e438c891822b01564bbc08a8777079e0d8c1564731848e02ac3c4928e8e5f0ab42da4729a42a13aa393cb2926a21b1222dc12508b515ce08a85728c5f062c3174723986211bc0f3471f85f63bf2241c48709061d42388c0f528391b3600189d28ce3113c870465da3de29d22b5c5710ad62eba32cc6590fbe0c9c19189f28cb32e7450d83211609194e026918487db0fcc1f690fa8a571a5c295463d86ce4792249c5fb0a460ed436685dd047a015c371863d102a124c3704643900e4a62083c4ab020d18a62719124823705f40bd93891332046a282c6970cde10441e444458ae219ca0c1c7c30e2e1ec49be8505030611122fec5dd0db517a6345877d098e102c735405d819e01722e3d07b22b6192a2dcc003001229122c8c5910bfa2af42bb8abe8b232adc38c8ab48493421c0b1874d0492164221dc43d087640222c7c66123990e26113900e838f20440e3422984520e22252c33b07790e8683183a1094a4574a05458d899a2a422bdc41127f5000600086708a77000429d424b8002092a2bcc0010ca5154e00085528adf00042bc454d80021532046c0010119155e00087a685d30004174453980021c7a295c001263914a6000947e812300040484527800242a2292c0010ead0a1e000828689df000429c41fd800207f225fc00124b5113e00092ec889700043f440f3800203ca1efc00108950f26000865c877b0ce452e4395823e447476a4211899e12fa0c9c2111ce5063e1ca93070326063c6f34395a3c23e7a150c6e507bd08a60ca82288397072c0d08195035237ba0e5c5571e6e067470541c1898e13ba0d7c3230791052e2f785e8828f12ac2c6413d8c8e072a072c60d0b1d026e5878868804b00948e0407f807e1c4200bc5e70f15001616283bc8003001400083510b8e16e49bc814a800b005c00083510a4a149c29580e500c6013c0288723000a470c68d897720be15bc0f5400581ca013400280170e460144027804100c6026c00083510a4a16e4293852b027a1c9403f856f05421e540d7857a827b005c0728723009a012c677818b19610396000835116161ccc087814a81370e5428b809a806f017c0328406802f171c00083510b720f5400b81750295005e1ca870b002e026c07286290f99005e32c8727002e42f40e0800106a21494295856f161604340f580630e65005e292852b0e5200041a8814b072a1c9c32186bd028e2c2c00b813d000a0004293852908f600dc2278d7b270615ea394c56f03dd1c9e36083948d1f1a3c6704725814a256c2b6895e8e4701940318a24827b04f4685813319a904f6098813d19b91906330864082af055c3974701a37203c2103c13d040d19fe39a842e8ce31b4c85545938bbe4a92103c13302823b42060c0c1040e3b12071c0e3214915662ac8f7a862b164c18a8ec88b5301dc03c830c829b05340904593831a061c75a44f789ee3fb2041c39b0732020a2b9c47d02ad085e10e82171f5d157e09b814489ef157c80e427b84f61c0222dc411277e0164231445988b6116427b421b8d2e11ec33f4035843600d2219c41108650d5e33883571dfd156e2c9913e853f1a04346829e87bb1044232427b84f615ca069c0c501a638aa09cc13907b913d694184f50b510f760998e5687b31184028875e804f009c1c0429f8d122db213bc27707b20f7471d40db81b6429210fc21f0ab60a7a077c13f01dd129e34e84a6890337f43098e0c88ff120423f807a808b01140218de084bb) (ReplayFast.packedGroup 6 0x26743878bb70356264c02385711fb23c7c17b88cc819f1bec085405d80ba020601086f3021501764d286f90081011e1f789188083042c010c02100821c1c386899c8083008400a804701de1c2c25781c500061c1c2b8914510521f1445392991199008600a804701de008404084af0e16033c2ea914510521f1441587c70636145428684ed0082012c02681850cc2510c3f393d10ae21674417836f040e1fc402e945a830b10dc38584af228a20ac18d891512962eac8f78980819f451441487ad10560c6c2fc868909da01042058749076a1e6c1b89443249215d42f48449106a04d41f64081802a011c077870b0042145428684af0102018c023854b002a03bc3858065004218442d185d5095e451441487c510561f1c18d86890a2a14342768041009601340fa86610fce4f442b8859d040e1a8ca2d8295019e06141c784d911f620c41ed840f09010616020804b106623fc1b6840f07b63832040d14510561f6427680810006046c334892f00a201342c28411236210ac1b98980810345142ea88290f8a20ac3e3831b0bf21a24020804b009a19849e885710b3a02bc10387f10d46516c14a80cf01024f2430d849104b220b2010c185003a006c00f80210e990616023801501de1b940c2848f292e1c2c115870d03cd08ae00a804701de12bc8a2870b10521f14386892d236251144be889f10be464a0c2c5150e1a06120fac94b09b224ba0c2c94509b224b41b8818502d2185a077c70b0dfa018c023854b002a1c3403285a30a2a01844d089a90ae2000c455830d01de054617d88d081df012c0268558808f1c343858047121a2edc48d80ef0e0e2462077c9150d0200540778003122103be5db84af00a2013c488888f0be617543f780af10520c8c3e288d511624a642b487b703ea1592023c015095e018c032804701de1bf44ca87070e161c344c9898f131a168c001889b001244fc4bb40ef802a2edc077811d0bfe12bc028804f0e0e1c2c38689a503ce232434686e710561f1c0a885690f6e047c49741518baa4f3c14a93c910aa111c196887d11e20934306918a823b1c2c4d440ef976e014402780ef0ad21edc6dd8565023a234443281f5066222b208ec11d065a07d408f88d6823b07d40a888f681df1c3434f8bb700a2013c031806501de16943db8dbb0aca08ac11f88850e0e0ca408e423f865a1c1c08ec4af03ea0472115c63f0a1a12bc46888c7118621945de870703ea0b9c29083eb105622b411f835123f622e2077c70d0a1a0144026870701de2edc027822b0cea44a2115c4af03ea08ac46888cd118e22b42ff85d5015e0c8c00188868457054408e41f58c9a1ca20a8c32d023e24da08ec8f711de23d433088e705f6000c44540478e1a1c2c00a8047023a14340a8822b0e0e07d2115c051009a2654077893683eb054425781f5091e13ac028804d0b0a10448f281a506a2263c1f591b112ed07d6028804d03ea136420881a5128507d600185f5095e24cc4978891123e17540578327242620fa0a8cbb709ba24a208ec50d00a20134496898d01df10440d24047802a143428a84370dfa011c4d090fd104e44bc383899d01de214c3e780ab0f660f3c1b38ea681df41ec44f92fd09d5011e37e811d135243f4413912f10561f1c41a85f5002a14340a8851509da0184028804f00960134031800303ea095c2f689a50baa0c34077822b1e1e3794773861906d6011a115c3f308ea176a0fac11b10aa41ec0e2c70713490546028804b009a3c646f383db1e21047600a86fd292e104c00185f5002a12bc383811d114e22ac2ea80af242620dc90a888a823b1c1c2099213023a26b442e907b103a1f64325850b1311047687e8827225e41cc0b4811d107241ec47a411d865a05444664015823a1bf400a418f88623c020c5c92d0ae224ba00ac11d176e4194025804f009a005448c890d120a04c40cd818b11aa05a447f84b71162449443581f51c2e18bc776418b809a012c028819b120a2edc4868061009e007400d8065061e05b431688fb097a22c408f839506ee3c74280818f0d7a1232098cbb7121a018402f804f0096018c03283430df21bec144891503562444458886b0cc21bc200ac11d002a04c45db8051009613040c58e3d1c8a0fbc37d874506e226320c5c04b00a201340d1822a82630144025804d127618b449184d30456047c45f4015823a01440268015096613140e28922802b04748328051009609dc0988015001a1a54028804d038a24b2098d065023a09dc0c5804b00a201342358461026224ca13bc18b00960144026822b04ee0fbc0068311206909de0c58bb700a2012c13b84ab132626741b88695206a13ec00a427780a2012c13b418b8cee062c49141c58d364efa0c5cbb712be012c028804d04560ed41b88e3d032e4cfc3e0831b0ff615a40c5913f12b5062e5db895f0ff614b45d587250dea2592098c4ab04ed04760859065023a07142a7818b0e7e13b402880410096013449b8831099608ac0de83790a3e195c061813108d624bc3308681177a20a43e286a70d4608842b4913f124e15f48a6418ba0ca04742a7805100960134262822b03161c34832811d038a153c0258051009a131411589a1000622ac33484ed009e007c0318065037a1c2c1bc851f1352030c098846b0366475c3a789950e7a003c7528427079e)) (q (ReplayFast.packedGroup 6 0x8ae255866105d500460088524840f004418b41ed802207b20dbc011036d07ee008848283ef004433d41bb802206ea0fac0110b2507ae008872e83bb004412441d3802219fa0e2c0110ab50706008847e829700440a541ab802214ea0cdc0110b2d063e00885c08317004419b40bf802202fa0c4c01107fd05e600885b4829b00442a6413180220eea08ec011254d03be00882d2819f00440ee40a38022155a04bc011014500ee008803a802f004400b409380221e22040c0110f0d01ee008877680cb00441fd406380221daa030c01120a5017e008875a800b0044002405180220ab2027c0110ea1013600887388097004439a40378022430a017c011005d007e008807a803b0044377401ba2164ee200ac1a31d7900460c7801100a2012c0fd801a80230144025804f002a0fa404b803700c21a2c00885d500ca0072008c0970022014402f894f093e16ca00ec5f305c9004624780630022006e04b8339118d00460288011037a007c04b86e5003a006c025804d03f613ac29e40638102024c030809700c60702049c05f076a2462040c0970be60144030868b006e00541f4804f009617543f7882b0f8e1864032c2950511018e00881bd002a012c02685110311014602f80970262004400a8401012e014419d887a80a3025c2ea85f3002a0fa401b80610d161fbc41587c70c2a1864008870b00a224544358571052e0194486405180221c2c00a8511012e17542f983e9006e018434587ef10561f1c30a85690c320a5418d8063052e0194028898f109e02bc2bb912312ee48bc8ab405180c200dc028804b06e20c7c13e8e3c80cb00443858015012e17542f983e9006e018434587ef10561f1c30a85690c320a54028804f0ac61714032907110a9019604b85d50be600541f4803700c21a2c3f7882b0f8e18542b48619052a15dc83886ba80c700443858015012e17542f983e9006e018434587ef10561f1c30a856910fa15dc89f887480c3017c01b8011003e025c00a83e900a2013c499870d0e1624b449785f30baa509c41587c70c2a15a40c589291b760cec436405f8e0e004201bc01f0239004604b833300c6020401b8703003e025c37284e500c2019404988db11ea004402f4093812e018c04080370e0622e4466933b0cd241644434065803e22d2030c339012d017e25580ce80bb174c5d04037803e025c37284f9012e007c01b892f0d024194499866112461b9400a83e9123e12d425592052466141c0ac81ad09c2053201bc097006e020449d801507d2017c0328407120a0ed492480ef12bd00de040803720ca269404b868b003e018402e894b0a1e199c3348981023604648764081803e025c020c6e509f100de04b801f0dca13e4237809709761a2c00a83e9006e140c08587cb0b5e18042f9910f0bd621bc0408944806f00dc23780970976007c0308015262a017c0328407003e025c372801500a2138481c80ef008100de237801507d212ac83280371232024c0778992803f007c8328051009a05e404b93bf0c9e16cc8db81318676220200fc015026205e43cf801f00c70dfc04b401f802a017c0328407012e130c00f87cb0f92443c82d914500c618141f840639286243425587f8803f017c00a8065012e130c028804d02f2118423583e900c2007400d801f0096018c284852f035a110c25386231296250c14e913f0ada24fa0c2c1bd09cd05e60bc8185012e1b942738169031f150404b4185826200520bcc0150262025c3728151a5e2139a0a6c04b009a066a098c5170a22194a08ec179012d042e83f86e6819f014402684d51e4e40f421e9048812f025c00a80cf0a22042c3cf89568217025c06780150802268448d85170a22000c085869f0239042e028804d08c224dc262806100c60c344d488ab00a20134230893702a20144026818e819f033c3848036819f025c00a805f00ca033c4ca840701df01440278623287d033e04b89a912e6033c38289ad002a188c04b8051009a44fc48d89890bb203bc235846f126e10442c2904d085622ac1a888d105f608d2077c56d0bb2198434186ff0b1e0f9c49b84ab101a201c20889570fb244bc90a853122ee23dc1a88325253e2172067c355012f1bf437d803680bb252c205892e808f047c38f404192860dc447f4037806e0052010c4fb0b6100560238021002a025c02e80cf00821be405280ef129624540018495023503be5db898f00a2012c02684df122a24bc1f783711e1e068c71c40cf83ce1be40854097808e008400a805d0dae1a7c38786e9012e138c0778965001a033a077c09709c610dc030805f00c6019434f86d70e1e06ac5db80ef08d600344c68745227e1a0c255841f12f903be271869f0dae1c3c37480cf88224ca204bc3b927ea018434f80650dae1c3c26f848d24264bdc02f806303562edc027804b012e0a2441d833f06864fcc0b980cf117e0cac46f40cf8d3e147427991ef0dae018c0e986af22ae15ac477409780c21a7c03286d70e1e137c246921325ee017c03181ab0dd62edc330801b003e0adc12a80010bce07ac07780cf068204c40b8816f079e074c1a8809707de1c0204bc04f009a07dc04b826081df25944af88bf0de221c2067c04f0096053428e871910f50206027804b2849017601080ce808f008402e8081019e25b434f806100be013c026806300ca) (ReplayFast.packedGroup 6 0x51e0a389e713da276c83289eb22b24c342994147a0ca27b44f584ab0b0e276a020d06513da27ac02089df028e276a020c437008108e623f89e6830712ac25e86610d0a11bc0c194328083419420989db13ba27ac02089ed08fe279c843879f25ee0c741eb815902ce10044ec82390a660b9c4f481af08de270437f867d000a42844f2404189da010223fd06513b627ac00189c1092a277c832800d13d64bf44e089db0cd20e5c97b82e7042216f483286fd13c227ac40e87c7082a15dc37c89e8876f19e41db408d8c1e023223ac0f327b20f2215fc2bf09f911c60ac93ae88c70ce459c439781ba44fc1cb9457033d118697082fe804307440108212876f03749de83b68863075c3c8876d0ab90ffe2188ec7034637fa1d5c3ab0e250e561ff8f7284035104a1c82010f010d5e08a807a86271f143b6929925920e5217ac0ab02fa05fc1a1810f02f1017e017805f05e901b636e86df0c6218cc2d5806d06250486090835688934d840e4401b8baa006a223c35d005d0d5e1ab8a58802b165400a8dfa8887183c879444187620ebc28f443f8322061c6f8443183221512061c0c31f32031c705441f8c2247a21f3c2bd0c9608f419087d2860b107c5b382e787ce0b9c1828b6885cf0b9c37d8b62883f0b9c3828b6287cf2d5c173870d16c50b9e21f8a61083e2da430786f916ca1bcc5b3866105ce10c45ab8b3f233e2d3c84384130a4e05640e1921500062ccc1f38ad6887f107c5b486f916ca1bcc5b3866108622d5c59f919f169e104c90a832f166510c620f86fd16d1107e8328b67060a2d5c2188b4f099e000c56b843f038606dc20f443f8be617541828b57064e02bc3858b6488634bdc20fc33316650c161998b33167e0c145a784ab22b2161c2998f3916c50c161998b3309da1b94a1b4303860a0c0c00f441d82de02fa1f8c3f109764a12128c5cd04a60944077440fa01e44b2206c6490a0a1a4c05f440b882214e2203c999166d10060b386930896181c2f0800500010a3e40d882924050a1e308825e811b093c0468287051d06860d381a90342375a1c4c07107110b564078fb305aa3ffa1ffd3f71f010f462f083d080b30acc0a782b500b20aac02786fb021e0a841318173031d0fee23e8479009d0fce1f98bd709622f321f9c4b909662fe21f8caa709622a6a1f6cf09034638ba000c16302d2520c00043eba27e0d9c2f3912907aa0ebc963439783360e5a1f3c23d035d0ede9a783b6827b104433c836701ba04f429c4107847a0c9425b815f212a041c18987c30c66207c37043dba12a2054411810687af4c348f7419b8772066c2458fe68777443492e8176876f159ca0685608247135426b8a80818b0edc0628122876f386c0658d9a858b03a43cb4179815605e2098c2c502610d9603c8364872b19942d0438b876e4c2211fc38f047d038e28980e28137017c04d40a3809a028a1bfc4890916007a1bcc165005d0dde0b484e686eb17841e6421186ea1b5c1088327064627621bac9eb16760c8456e421184222b420eec333067607721b5c73706d50dce52a8acf064e26fa1b8c32b066a07da1b7c0f726b10db619d833516f50d9633c8365281e200a1b5c319059246a219bc3371e1606647a343378342069c75a4331834e06a46f0426d86ce44a42f3934900f504a60928129083a03dc29c4051815609b43d99077074e01420f5c0ab03d5020603c847901010ca62138460863f01349f542338466018218bce610332396a188c31106720cd4558431194be0cec5af430d8822118c234847907010bde3eb85fc85d71f143c8867d289a196c35242e5a3ca3f141ee42d38aee075c1a942ad899e130c606427784a6059488040ad815a056a0fed41d03fa05ea130c56d0ae22eb2115c6690cc2046c00181e683ef1e8c0ee8003055907761158a7504c207dc53981dd14fe09dc537846f0d0a29b498c82ad8df629e2115c22b14e209dc130869f23dd08ae0ee8a7f04ee29bc13081f714e611bc34286f314fa08ac2b482ad227e29d2156c4ab0962060ca4241dd84c22914332827714de07dc539846f09760774538933b14fa1c1453c8bb907ae29d20eec2ad03ba29e2156c1f714e609dc53784bb04c211bc34f8bb90cb907763828a7d055a209c89781dc83ef07dc001870d14f10ade053801e83ef291413b8a6f0dfa1c343838a7f14fa0adc53884c703ed0ade37e8a7f0e1a29e43838a7d148a09dc53782610d3e29b426880090cb907de53c85d504c2199413b8a6f0d0a509c00485f3105229d405787c503ee0c9c4d8427784ee419453e42ad94da1464130427d8982522213bc27d14e609dc53c85d504c219841568a7109561b6440e88150f8e416c2388a7f14da12ac330871b0c821b2c20a42ad882209f4539826104ee29e4330879f280a12bc53f8a6d0d02509c41588290f8e1f149da91fd14e909f6130827d04ee29e494d8a71099e46c42dc8a7484fb1bf453f427784ee1c34539427784ee1bec53f427784c21984340827d14e2143c20482ad14ea09dca2a8828855b09f453885d922b229b213ec6d304ee209c897879f210e059c0ee867d25fa00141ef41dd948a41ec0ee89b084ef09842208a6c83bb0774474426194f61be43d14245848a4c4212cd32302f9095e30881ec84ab0d0439842498982103211fc399073a40da11ac44f0249)))) (q (q (q (ReplayFast.packedGroup 6 0x4ba02cc33f0e1a012437d83fb05c60ac41558343268a030c0b480590df60aac1884133832238c2061c70d0df60aac188870d0df6139c1a1934500920fec1af405983ba13ca024c2b30e120b8c17986fb03f60ac415582b5068605148ec93450c4a0b445a492f7026630bc6a2887909ca016418080c30092064c0e883ff053a126c1cd816a85a31bec15582a08443077427a416b85a2114c301822102d50bce1a186fb0e1a02fa171c33f02610896112835b0235089617e811a839f089407a864f039e21e442b812b23ed0ab61a79362851b18441aa426386720cd44df420da376084a102cf0b031a3e120ffcfc503fe002a0ccc5330db1054e8bb8205163104e66158bdd0a32288c6068b090d06198415e8492825f0aac40b40cb95ea293c4e88b010476142a04fcb9f0956131a04ec2ad084e307a007c1bd04c613a40de815307524afc1a081b9003e083434f8263013e1e7c17191d9013a3a848008f0b092a04e4230800e813b098c0de809f07524afc0a981b9003e1e7c171820d0d3e0d0c1a080cb1d2e3a3c72d812f05e60bfc3ba9121013a36b40b883168197098c0de83a9257e054c0dc801f0f3e0b8c106869f06860d041468f011fc2003c3a0872d013a37040b881991e810276065809c8753098c0de848906aa0ea41d683b10686150c1ba426387f21bec13143f9837a1be495f426387f205c413143f9813e0ea400683f90632120c3078700890706f404f83a9210e0fdc27186ec873b0e744f88323138d0a7e28b839d0642120a099c4af20a20b8a097c133025e3a5a085ca6b14be141c52e84c3053e17e4255810a88d3298c19c8ac283bb077429e44239f8a108c23444a3864a1522103c20709450ade15b8016892b3c2c179900080c7018c83944038806029c08e43bf800606ea0aec15d017102a6054801e854719e41b382a3012e10aa1b6caa3092a2a32142c285077e0db4566435b864e0c8428d4285850a0cbc1ad428586b60a1419a8b42850b0d6c2fb82970dfa02942eb83ef0d221fdc3fa87f321d244bc3cc856d09522d242b284b90aea046c83d84e1050a13f4713836907c20ed497b850e8aeb15745c1940709c515b628d907b0ad512a634d801d023641ec19a84e086b715b40fb8a8d0aba137437e80a50952159400e811b092a0d6c55144a989ba175c30892f7045612a4551456d8656299a2b5c003023515962b28b9106562d2a2b3c55d035515962b28c090df62d2c0f3800d16920cd454c912d236e05940b086470315159619c8b4a847f421c0b38004844f472ca3d91c88107020c113823f208510fe21f8f2d087e06746fe456381e212ce19a84b28abb1bf42ae45619d921ba40d38f848abb1a4c34c869b0c9e18fc8368b490632094c0b080cf031620641a393210b59155e2ab91bb222901c603882a727b5151e1e4935523ea151a2adc04d07a90ff607986c486c71e7c5bf41eb837a02ac9778115021e07ac1fe836289432f145e084a1167914d6973912d22020c642e2825305921092213c4b718650fce29a8c0d099a2f720d8c69b2472499204fc1b9037a027c0ba84270e1206c2111c3f3181a088c5fe4559942e288c25582e6820f12ac083409f82ea027a119c2330b760a22206c64f0d5610322abc24d239d04c62f08119248e00ec32a81310142187c048817e8943000c5798b8b0d0e12842b48577227e2eca250c5f5098e175417d82cd0cc2461c94c8295101a201c3e3912f0c2a08141f493c90a7906961be81a4860f068c0ce8ebe806b016c2508ec1006a3b2a079c30701e50dce832837284234194108454fa0ca17222a6d0650e45152e83286588a8b41942c143cba0ca0f2a10cd065043114fe832853e85fb419417e4541a0ca271229ed065148114ee83291828a6341948c4452fa0ca30a2296d06516dd14ae8328b4c8a4f41945524525a0ca2b02290d06514a514768328b888a3741945e14519a0ca30c228bd0651725144e8328af08a1f4194610450ba0ca2c82284d0651619141e8328a688a0741945a24501a0ca2df227ed06518a113868328b7889bb419456544d9a0ca2f8226ad065155d13468328a8e8997419456744c7a0ca2f1a262d065180912f68328b748977419462244b5a0ca2fc2259d065158d12c68328c58894f41945df4491a0ca3072245d06515b9120e8328afe89034194582447fa0ca2752200d06513790f5e8328a1a873b41945094391a0ca289a18ed06513fd0bae8328a3685cf419451d42d5a0ca305a167d06515710a3e8328b16847341945d8413b859200ba079c6d306161adc294813b0e161be435686c10d7e13a429592f70e2a03cc9ac82e528820a8209dc6d306821b0438586f90d5a0c2c35b8529251202fa09ac1351e0e04bc74e4135826a04ea113c39b073a0e42109d3610395051e1138144815f0b541674041a35a084a004d06513d601044f0870d13ce175437e89ed04721c2c4f485f3015e00240e1800304222d243284009a0ca27ac4f485d5028e27743428239291a20a42bb800905d6270211cc14713ba13444ed4147a0ca276c02089e12536277c26689eb23620b9ca2289c10dfa1c3438589ed13d200244f34041808208e437d80418082276419989ec808301044ee814725e6277a0a3d06513da12d44f584ab00822774208814713d21984340828f0f8a276c8ac91fd0a65) (ReplayFast.packedGroup 6 0x79c11586fd009a487c5d1819901c2206c40f867d02321eb438b80f10cda2e3c34d8b370d9207f2097c0c701f602a4096c1f7000201245c283b5047601044fd921114ca0bd2054c6fd0002123c0968629025a159c37c81e70dfa03c402486610002016c054866d0f5601340dd943a815302a454b412d8ace044402480a9149e0c9c0dd89b880ff2d24713853506fa01fa07dc5cf1782012407d80d18b9e034207dcb23064e06ec51e40c78b9e00042668bf3012f000424786fd07e502560ac82f480ff05841bc405b80922c240dd8327144501560249177006901060268bac806b01346234001812e4bdc00080fb0271000600080f1025e00d41958b8e806b03c408f809503ce11bc04b8001210e447407d80351e420a440078040806b025c3cf81430002025407d80f1210e44740f3846f023e1bac374812f009a00d497e81ed06560dc45d689fb15da01fc2c44035a23a04dc1489259001e1f348d6921303a213fc6ec805b06560dc4063826102b647dc943805523e204b401a41438002025c3cf80fb09d104e60618ba2825f4bdc04bc0fb012e02541aa4097812a079c02480fb181a19840008bf901e2025c097881b0f8a1b3c580856706562e6204bc04901862e642ae81ab012d03ee09c86fd01f504e697b86fd0c39025637c870b000213a43cf8094812f025c58040fb8b9e307a04ac0f106721be460f4001800202540548aa1225a46dc5a480fb02ca191c327802f028604e423d818a8287104423b84070e6504e61aa8095000202a45508111a36e44b407d8b4902ca00bc12684110c1e44ec038905d0f020e2a04ac00101862e62000d2f701e2025434b847b083209c44cc84650cde0ff43cf82e50aaa1604843844b280a4a6c024813902de00040f683c501c213cc19c8c32812b5014914929b0f3e01340248095065a209c5d6912f22ee044409cc4190da619f4826823f07bd04be0249177009a304a08bc0490bb20134612409583ce0ccc04a411183da0382068d221159202a619a80f0812f0c9c0dd8a16812b2e145628bbc80f712649bd83b51799013604a804d00cb03740f0809701a1013604a804d00ca037489f822f06ce02a41fb842d090a121c0e6807b03e102a689f80dd045e02541b380a9085a0ec40e6837f014e0f3c0ec81808153019402680950152170c1f540a986ce0fdc1db4095a27e025405483b1054502a606e809503c244fc11783670cf2044404b842b029e02a400b4111825e02560328117009a037489f822f012a04442d183550d32182c1db4111812a037489f822f009a07a4032811723de079c1b3804907620ebc2c583cf02ea05cc97380e109e604e45d1409581ba44fc117804d03d2012408b81e70cc20404032856903aa050c03b858b002e05cc04a817525ce110407081110bba17f440e88150ec60c6c82d8265047a2e3c25786fd0289044602480e1022227ea0a1c0dd227e08bc1b385a302861aa40a782b68287037489f822f06ae07c208bc0650336045c35982230dee4ab208bc117029604be08780dd03c204ba08bc19b21060134032913f0ad2012408b8151064e050a08bd13f0336420c0328569022e054650b8a35141219cc5084117809a44fc0cd908300ca15a408b814395f62c0458d867315e9045e02485dd022e037489f804d033e066c0ea81430202012433485dd0daa15e483d840910361db416d82bb16b22d0493e8b5082870124334908300ca44fc2b481430fba209c37b8145180e45146014145809205145f9868f17d505163fd90fd189d050e334932a822f420c0268065227e15a402480e1022e056c5768b8f13f62e143fd866905ed045e0cd908302020134032913f0ad203740ea80490d8e04442ee823d022e2bec5808b1b15ea148c2fd87fb076a204a08bc5dd020203740ea8669057a1012088c04913a228d45048a110cd20af416d876f0ff503862e58323064a2742026c0dd03c644fc11783670bce0444068842d082e0ec4026912907aa038400f848704bd044606e81e30cf2044408b804d04da0faa032c0dd227e08bc1b385e70cf2019436a81430582078c15285050b46073443b83af0d620944067831f010e44520a1c06501271b54208913f01ba19e431e809308f607340cf9240825f01341f54065882219e406e913f06ce18f411783b1086611ec23e81cd0232007c34e80a7078211d2024c049028500468d6808900220362024c4bd009244b42594049825e054434d801d03760b9c5a4806502ca0584017850b0daa05ac0a2835d0ca2012402f856f097607bc62681d702ee19bc0f3885f260105de067802f06ba062c219847b024e11340b786b482d71bf40a84145828a124426684b4828b05140a8c5cf09610516a02812f897a04bc0a1c0c3094d04ce37c81e6825f0ce425886fd0a3213142b186f92442079c2a6850b0d86201424f87a90cda1242061c32b01e1016602c81950265016670081a91f09013e2ae87e2809310441bd838a806f01241fd8059006e1c34027812f24e20c64061412f80921c3402c86fb02a1013e01b82e30e1216a4386862506864d1401b805900921bec1fd82ab02fa4e240e5845d07660f0c1c9403780b20d0c0278037028605ea01bc04f05660ad4097803700b20aac1a1872b02ed04be02483430ae5030e1a182e30e1216a49a280490df60fec15882ab0442)) (q (ReplayFast.packedGroup 6 0x494009402d868a09ac8e480b6802f2d2413b801902c200bc025803506ba09a401e802d02e6005a01ec0190096007401e8001007e0efc045866b0082017c26582f9059d017e16f805f05f226fc2e38a5480bf293455d81c30d0230da025cb4904ee058401f92f700321bec01b83450e1a012c8368647031641b43278227169209dc0b0802f0abe43740a3916306ba41b43278b4904ee1b54273809b0aa60dd2025c03f0e1a1bec0b092f7003216fc2e285cd048e023401b870d068a05545a48277009600bc8be848d03ea1bec97b835d01de11340aa8b4904ee012c017917d091a11ac077839f00be049c90592b308d218ac18883e90216169c04984ab0672132a049c4a5154d02365a4827702c2173401780bf013a05cc08a84e7274a0d240928328807f006413b8b49037a06e40da8035007e05840b78171005e0234049809d86ba10b2049c3411692077c017802d03de0d0c0078479003e17342e28b49005e1094a3382370c460d741e8408d837a00d437d827725ee2d24836836b0c8e193c8938347001e06149df403f868209dc5a483190592191c01f800f031501a61318008807f419c8808019037a00d413b8b4906320b240fa803f0b8a193c1b586fb037206d41a192f70126109423c9467003e08dc311806902ea4b52034c3190592191c13b8b49068e063a00cc27716921b5437c870900021c2c04e8019036a4bdc33785290146419c18c91010572193c04685bf014201a2051c66f02de083c00781d280334bdc3858019169209dc36a866f009610341e44019868a0a543858709007a000437c827716921b5432382b90c9e0b2404688790376351442d8529014601a418880c1016a02a400c8aa681831af40c540a98b6e4b3c05a82ed00320fbc54140a3969209dc050c47b0125027638586f904ee2d2436a86ad0d821adc079830b068214a405f809389ce0f62034c0691562135452f8a4b136a17cc42585d50d1a1d0a034c3f127760b7c00c8aa70a4e29244d98a930be64d2c193826e80330274027934b095601a400c8092813b132c53583731536054c9a5843481271a3452d407f803a0c4497b804f00020ef42ea915906722962027c3390a0d00f601e804f2686133c86484d71505013e00e803d009e2a9c8648ab109822a42027c01d0b1900f600e81231536134c548403586aa007637e855d0002013c97b84e3003a000401e8035009e028437c86fd09c6027403f80a309a2149429085070ae24a6440687c7276a024c16740a3908e175433080a3148e2a24541857109561b64897864314b1028e33080a3233e2a7a051c3ef0c8215c4255801b037626cc1938a4881431be437e84d5014a297c330856725ee292c27182fb00fe2aac9e88807225e41ec0dd89b4809f2d2413b855d0dda013c2e2816120da191c006818a813b046c1b684dc81170a144dd403584ee488437c8097006901de29b83aa806b46dc1648647169244b41269221224a183c37c8443052600d4094812b039e01dc04e4035a36e183c12682930886022c13b808d225a05a416486471692488489286f90dfa138c01a8781041247b404ec0a30e25025e06c80b8811b0b1c09d40819e120fb40c683091f0500f6040803d04ee2d241a18001001a05ec2168161088d02060878001001a2d2404083192202191c129818a810302340878001001a4bdc4cc8b4904f21bf40b2808102e600bc025803d0dfa157427183dd05ca0d2c32382ad25aa41b2046c10f0002003401e899916920d0c37c86fd04f215743768fe5042620942e285c302ca41b4017804b0c8e218c156834d06c20eac1af80a508720a7201ec001007a0a5c8918335001102060b4807f09c501ee77881a31c3100f603d8081007a10fc8e58344810301ec13c808123760302040c5570176191c037812880f709e403d80d7185d01ee37e855d000201ec006836b07ea05940b0816f1692449c216804b005e41b41a485c504ea1bb203dc169280a48741fa405b84620e2202ac0730101013633c863c80931b4404640418cc2153a01ac41b0349001622c8384800300d402d80410002123c002809d09ce40a2002c00500820344002804d037601042e78a3d1646016c38581e700aa206c3b6807b188d00d602d85cf0082015440d876d000a000402484ab186600d40f5804d147a1c2c0f382d9164601ee03580f08083001402d8001091e012437e86f903ce198402084ab0ace02a402681bb01e22c2440d8c250ab21db4035404180b6012400286f903ce498440d87c5012e0004247856700820564973906700f644b403f8319220203c4065820b0c8e16fc8e7929906260a042c8407b800a01040ac86fd0002123c271804e8083000402d8049000a1be40f39261102a208c5d2809700f6044407883351515001630e80010092030c06386fd0186038440d87ad00022e8c0028b8f01e219b409940058d36030c02080e1102a208c40d876d0da2016c00080f101f61be490f81e713f62e140358ba515da056408c84bf02fe028400240fb8186025c09640e180b601248bb80408153016c00080490dba1b6c255811680b703c419580490b9e000405484ab00b62f0461981b7009a28f419382d91645016e05480e10aba012400084ab0dfa06ac02d40e18092000405480c789561bf45d140a98092000424780c701f61b44054812f0df2) (ReplayFast.packedGroup 6 0xc240b78c99001a00741a086f926b600dc9ff8149003213ec040812100064d3c057854080330dc400c861300f63fac77b82c51d15006681390111e4a0b147554017807e0fa4909801320e605c41e791f10e8e0ee41e9816f1932003437c801d006e02949ff800308720f2c80c8ea3204e40ac0748f0c802741cc88e907307d2484c01f800d003a004c00b80210796044200bc6f902ce025a009c003007d002e00b800b005e48ac18c82c9003200041a2808d04d6472461780128033005c017906724560c64164800b0032013c034810f064e0c5409291c900bd00be00591bb002e002c017914f23960d1409780a1000100be00c8017005e0ddc06f4017805e002c00c836b009e095413b810f13f2005c097816900d20c9c2738116802f002c13b89f906d62d2401780190632440400a82c90b8a005ca33842509d1005e00c800b009e0954087906700d20c9c13b89f9068609ec00b402f837a00d4017800b0426016c28f82dd01be04bc038405b80b600bc06f800b0419016e017821308ee4f02017c70b025e144401a81bd001600640278069005e043c193805b02f6266418a405b825e002c02d8071022100be017922a80e3472c8a7805f81420d12017c511169209dc0b0802f218e17342df816125aa0f34201817306b20c0c90c405b80164e248e880d925aa431a005c49f00e20064273807100be46dc32d864f00321434005846509d5002e038850d00b601cc15391b70cb6191c1548115001610aa039c07100be016c15391b70cb6193c323833f05520d0c000801900e614348934073851a13940e0842902ae1192038c05f00b644b41a191af01bd017e8db86d5026e2664893405b80be48843858b49225a09340de805a80bf01cc8db824d0032017c0388345044e1b0493880be80e32d24896824d012a06e4207912d16920934098808d236e193c32380e50e4e003c054807108464b5a02fd12d049a006403c80b3051a017c03840b3969244b4126809586120f8a03ccb49225a4884126805a80e70064039849f09cd01ce5a4912d24420934385851500b70d1402d826b2359016e02d8344809f013c28083350995016e02d83e2809f0cec02740578baa0fbc12440278c1613340af85f5076a017400e853105be015c11e8027093a1f045ad80950a5d015e16f860b072211fc0e180950aee1ff400440278c7618e40af805706420cac245400581b602b40af8003099a17d41da805d00e602cc013801d0dfa0034002807902160864195853f09160c1406e8f4b07ce07541438051001101e630784110d361b4433c84c90a7202ec1ee8fc5070201e42a340bb8596113c1b780ba800b183c208869b003a1b4401e8679000a14e41ee82cb06de03dc05dd483227502ce195832f0a0d01ce00e82c30212036c056815f000613341da805d004e02cc226845d1f8a0e0403983a5235a0d9410c8671020902ce00e82c30212017405683b502be133400180db004e1a6c2fa85310da202cc307800d07ba526c0a684670b7e17449ad8293052a07cc1b7840b0cf2086429d93cf0fee1fd487487ed0aa208f417540b38d3602cc01780f5001a0f72059c6fd01661b443758090816717d41da85d1065e135429283ef0ae218543f985ef0dc61002049c3af0125009e34d801d2472009c084830d01ea02cc9d5857a81671a6c22d8380804f104437e869b001a117c1b480b31bf602ec05e8073004d02ce059812d0a4a0fbc2b8868304e5036e37e84e31fca02b402e832b0a56111429640ad8656140a04ac3ef0bea1e743e383e123fe518202ed0db0276007402e8b9b170e035c8cf405d82760174255815f015a03c202ec0950d3604ec2ea894917b217d41f7800302364be4191832f04ce207455185690f8e183c89f8691182a0a54075805d1432306412180db202502b6191856a812b04ec0568143014a051425585650baa000c09c88151046025424b4145803a2e6c0a2832f1545051690f80ac828707ac056c13b003a051405689fd21b6057c255814301e102b62b281450276175400e82850c1e051c37e80a50956138c5c38fe50159051e2ea815f047a06bc2b54145803a2e6c1958b5282870c9419186cc8277007428d832b09c1042e3328663051d037e08580de827300b436c41378c8e115a099c67d025100560d0801482631cdca3d91a8825f06ec12390c6825b135405984d8821f208456f833514a9037e1c1857e81bb0c1406f835281b70bbc06d4065815617bc03280dd06ce043c0f0855a825717c42b8801a824f1984332851282470b0c001822c82230904088411786623c2c0d18e3082234ce4764410b834e06540d48dd881f70ebc17440f39df23cf40cb8e2281e312dc1ed847281d303a421e84fb087501fe001808c80ef184403f401d8c22007201bc61100ed000601b800081df184425040e382620002070c6110755036e3088b8c81af184411540d18c221642065c61101c5031e0e280008187184406d40c18c22087a05bc24b000102d69d280008163062400040a98c2202c2051c6110f990286308885a813b1844322409b8c2247aa049c6110b45023638480008117188c000405f8c120002025c5df000100fe37d8000807b18442cd40358e1a0002016c6610cd2046a00cc6fb0039005e00c82770daa00fc00b90670632440416485bf0b8a00b401b885b09de))) (q (q (ReplayFast.packedGroup 6 0x2c19984c320f6205482d914502b620743e3879d064e0ce404687a50be62cac596805707de10540c883e50ad20da4a1c401d800a002c0048669002200745c58107057a128c2388bda803b0014004866900220074083832b057a128c0ac93af16a90076002800920f6206c40e87d900160c9c33482cd0022009404f93af082613e41cb816702c62ecc92b85690402056c00e9421086219bc5e24025800a002c008800920f6206c3e28669004a09f40468bc50d862cf2012c0050022002c004907b103a13043ec82cd004a41d45d9800506ce0e5c273902e804b0014235907b10361db400583270cd20d44012842d02020b6c0ea81d70d71009600282cd0016076a00ec005059a076a004c2cd0016001400e921f0c42007490f833900110076002801d004606ec0344023800a071a00ec33306720cec00481bb03ed006e002805b017d00660538302802f0d040714007800a001a009c00509d10046005800509e10036002828c800f104c0278206800b00fc00d819100360044002802702221bf40038019003a067479780f5001a3dfc00984e302da11740438f7d019a36d2006c011000a009c088801b033a3cbc07a86f90dfa001c05280190dd6003400e8287078e005c92e83451ece05e426f805304fe048c047825d1369006e0088005004e0444003800d003a38047168187027e37cc07a801b02060f1c064401b9c0206cc3a791210eba38bc256848f283a05b40b9807d0132366a00bc33f26ca0e52003c00d000a009c27986f90032009c002800d0dfa004400d84df00ba044422e801d071a01340038e87002e4ffa003c093004615dc2b880070c69008e7c381911c65006e08881c909e60a1c92e40198022001401380588023006400880d52359004600c86fd0df2007436891bb235a1e4c307806f0036526c084948b01fa008c34d801080471bf4002802709c6081437681950ac1006e0028027002650547bf83bb031a3c1200cc00526c1001e10c8037182100160138029036a06f40118005001a138c00980071c5603fc0ce925d1e89001e0dc81bd08aa0e9c1dc873a800b1be401481b5037a007436884df00ba001c01284510266006c00c802b009a17d40208031000a12041eb82d305a900c61c8850905a614ba00dc6f9000e00a4012845d036a04cc22884df00ba10dc0118027037a00741d1812b102a4244018801b27fe056c6058b07065e057c8f98aab08ce288200dc3a3103a1f1c1a081b9037a15a4430801b03f238ac80d8ffd202e17d40698043043a05041c7890121a100c601484df00ba009c1d1881d0f8e04ac2ea86e9095e06b4170804d0062490c9ff809b002e03840df9498806300cc5ea4025800e00a401186e9004e06e40de80ff0146032c1ee40078df200a426f805d00461ba4013834106860074001800d000e011403683dd0732009413c846705124d6c060934f0092017c0b7813500e1009637c800d00521ba400383dd09be017421b8023004e0074368804d00da0e64022800306820d0c012827b01820bbc02f80ed02e205bc04080c5006204d427d90d0804b000c0de81f700560fb427d803d09a9001e37c802909be017422e8007004900f652589b510ce2aa2012c00d07d2008c01486e9004e1be41a181b5037a007436882350cf200949ff803d1fe2409c719820309ee09fc27d8a84807b18d41978718804b0fa407081bf0859001e014845d001a137c21b80230dd6009c1a1801d0da24d6c0a691a91332001c309842d07d20d0c0dc81b5046613dc04190271e920e1c7514023836a4fbc0118125004900ce9da8c10804b00f401281b9005246b437481b5037a009c0238033071a17940618464808f00941a180290dd649949f7824f05164a440dc86e9036a0fa400683dd03fe0f3a01ec411004b06e401491ad004e0d0c0da81bd02ba138c0098033071a030c0124029808e009c7f286f9068606d409491a924ce18fc01481b12472082c13d800d0cf203441d0803d067a06a47194047804e045c1848336804f000c013402589b61b4493280b90c1e03ec9ff8024804f009c02384db04ad011e013801d0da200ae0f580ab0bde00ac1a182af013a0bd40488258805702ac0328067071a4f22013c01d011200ac00e80790df2011c015801d044a0016247801d09da1a6c00c85f507de01ec002813d004d01ee00e8127063a144c169813d0471011e015801d008e01e6a02854a808f007403d801d0cc2467c14c854080570074039808b0df208942378079008e025499b802b005203e40c180630a95011e0238095803a01cc04586f9044a11bc03c910d08421c44224408b803a022637e83ca80f3007403c807b8df2089203cc01d00e6003403c83430682084408f8ef71dfa0cac17d82f113863ba412d934f1dbd01e600682150b62022434f8096808f0074039800d037a0f2c37c834100f20894289846f24ce011c1084079803a0cac1084073853e0e74193832515c501c60b8816f02da031401880e7000e085c3908e7726d901b678381a31c59017e07986a1060e38ca02dc00d009e016c28684e480b74764027800f001608a406f808925220962027c00d09f214343cf4037896e00be0af84ab07b601b2010c4c70656140200cc0ad0a39005e04583af083d004ea028413007e0fa41dc921320e6004c0b883d3079e0d0c00b83ef23e2) (ReplayFast.packedGroup 5 0x12ac01d854a801f000c0008009068a0014007926700ca0c2408b9127248e01bc02b4009800600140468341002e0024148855f235a421200bd32d01bd00261a0805b000b001497b800500be000c20c9073077246ac05b816702c6018c067835d089a167c05a40058016003400d800500620cac01e4005800a004425b8009005e005c02b40098006001400884ab011a011401f80490cc2177436c881b0eda002400b802700ae01ac01540178006005c00c401b80a2487c004800b003e0044299801b0666456419c8b2a80370ce41998b2e8013000c00440198006104408c80e300aa00640c04009809619e4026836708fa4d2406380b12625001e01a8003800600740024003800600740058022800700e400380030e16006a001c047007211ec33786970016003400e800300ae01041fe80090b0215a41a882d703360092003c0070016003400e800300ae06f41a081b9036a00e4337821b08f610442b4842b06a2018416b859900120092003c00b001a00740018057037a00441a083430072003c003806700863fbc8009025005201a48144029843a05040de8011001a007401c869f006e0cac019802900a6013c236829b21a5010602c803909da19bc23d8411085e2664020828280a30cec028401d803a007a02cc0470021007619d801c808f1c2c01c401d803a0ccc0fb80390e1601da00ec0390e16007201cc047243e000c02c8021007201740368827225e25a4005806f86720842036c6810016509ca118333095e133c1b1405d801600e4199846280b3035c0104047808e00e4028c00b066607da023c33b0073000c0058039008e00aa01cc039243e002c02c8021005a015c4b4881521220174036832b047a47cc9268159210e00c2023c32b008d00e6005806d061e017a010c01f000b002c002401f80161512006c00d0376487c02f400da8a201fc05585ef048a007c089810d00a204740f2800d0161007e2f780ab007206040da81b90686007c9e480750cbd0016002802080db00140774069800a027a033c005057d0196002841c80bf0014150405d800a188202dc005017d016600281da80af001429e4053800a2552027c00512a101260028a00808f001456f4045800a2f12021c00509c9010600284e6807f001459e403d800a2e7a019c00517f500c60028b54805700145794029800a2872013c005176500960028b18803b0234199800b00120ce40018ad080130044166866900120c9c005801d09860ccc19c907b103600942558027011a189c31b8b2f072e104c33784310609009e005907b102a416c013402580160ccc261907b102a416c19c8025004f2cac5de8b38804b)) (q (ReplayFast.packedGroup 1 0xd14002808d24ce003c010833700224d0400a811900e6015c016933b0a950056001800100120d140029267001e004403380212682005419b85e3010a) (ReplayFast.packedGroup 0 0x1c00280130016003400180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29073 : (runProg 6 (evenMask 217) (s29073,get4 s29073 0) p29073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R Z7694 u94 94),(R u1 Z4 1)⟩,⟨Z956,Z5114,Z956,Z956⟩,⟨(R u102 Z2070 102),Z5801,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2821 53),(R Z6936 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4248,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u31 Z1146 31),(R Z5259 u103 103),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2278,Z6032,Z2278,Z2278⟩,⟨(R u57 Z3000 57),Z7101,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z440,(R Z4525 u103 103),Z440,Z440⟩,⟨(R Z1420 u32 32),Z5393,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,(R Z6278 u110 110),Z2472,Z2472⟩,⟨(R u128 Z3302 128),Z7245,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4684,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1814 u103 103),(R Z5536 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2684,Z6662,Z2684,Z2684⟩,⟨Z3595,(R Z7448 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7757 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5173,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2899 128),Z6980,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4302,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R Z1208 u32 32),Z5288,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2342 u110 110),Z6078,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3072,(R Z7134 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z517,Z4594,Z517,Z517⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7283 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4720,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z6726,Z2716,Z2716⟩,⟨Z3690,Z7481,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4158,Z7834,Z88⟩,⟨(R u53 Z1039 53),Z5192,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7022,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4346 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u15 Z2410 15),Z6126,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 Z3097 128),Z7188,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4630,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5460 u91 91) u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2607,Z6450,Z2607,Z2607⟩,⟨Z3417,Z7350,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z5073 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1954 102),Z5583,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2742 117),Z6836,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,(R Z7562 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4192,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R Z5216 u91 91),Z1093,Z1093⟩,⟨Z2237,Z5962,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z7065,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1329,(R Z5329 u103 103),Z1329,Z1329⟩,⟨(R Z2448 u103 103),Z6202,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3183,Z7212,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z631 78),Z4658,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u106 Z1746 106),(R Z5494 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩,⟨⟨Z897,(R Z5095 u91 91),Z897,Z897⟩,⟨Z1998,(R Z5736 u103 103),Z1998,Z1998⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6907 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3789,Z7640,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,Z7715,(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z5144 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R Z6942 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4258,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1176 u95 95),(R Z5263 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2282 106),Z6040,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3010 57),Z7112,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4532 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1436,Z5399,Z1436,Z1436⟩,⟨(R Z2479 u64 64),Z6302,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7253 u94 94) u110 110),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4692,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1818,(R Z5540 u103 103),Z1818,Z1818⟩,⟨Z2694,Z6682,Z2694,Z2694⟩,⟨Z3620,Z7462,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7763 u94 94) u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5177,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2182 106),Z5841,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u128 Z2905 128),Z6990,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u102 Z270 102),Z4310,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u96 Z1216 96),Z5292,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2347,(R Z6086 u110 110),Z2347,Z2347⟩,⟨(R u128 Z3083 128),Z7161,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4604,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u31 Z1564 31),Z5417,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R Z7288 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z4728,(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R Z6738 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3716,Z7501,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4167,(R Z7843 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5200,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2215,Z5860,Z2215,Z2215⟩,⟨(R u121 Z2935 121),Z7028,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4360 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5309,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u15 Z2414 15),Z6146,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7192 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4639,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5477 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6470,Z2611,Z2611⟩,⟨Z3424,(R Z7360 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z5080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1966 102),(R Z5717 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2748 117),Z6875,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,Z7576,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4210 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5220 u91 91),Z1114,Z1114⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R u57 Z2953 57),Z7071,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),Z5334,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6214,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 Z3243 128),Z7222,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4664,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1765,(R Z5498 u91 91),Z1765,Z1765⟩,⟨Z2666,Z6602,Z2666,Z2666⟩,⟨Z3548,Z7428,Z3548,Z3548⟩⟩,⟨⟨Z911,(R Z5099 u91 91),Z911,Z911⟩,⟨Z2030,(R Z5741 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R Z6913 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3799,(R Z7646 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7725,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5161,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5823,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2859,Z6956,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),Z4280,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1180 u95 95),(R Z5267 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2299,Z6050,Z2299,Z2299⟩,⟨(R u57 Z3015 57),Z7116,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4540 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u31 Z1450 31),Z5403,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u128 Z2488 128),Z6322,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z4702,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u4 Z1828 4),Z5556,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,Z6713,Z2703,Z2703⟩,⟨Z3641,Z7471,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3938,Z7818,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z5181,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2186 106),Z5848,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2917 57),(R Z6998 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4328 u91 91) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1223 96),Z5297,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2402,Z6094,Z2402,Z2402⟩,⟨Z3087,Z7173,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z551 4),Z4614,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u31 Z1568 31),(R Z5424 u91 91),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2581,Z6402,Z2581,Z2581⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z767 15),Z5059,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6751,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4175,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5205,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2222,Z5866,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7040,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4368 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5313 u91 91),Z1300,Z1300⟩,⟨Z2418,Z6162,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7197,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4645,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,(R Z5484 u91 91),Z1712,Z1712⟩,⟨Z2635,Z6486,Z2635,Z2635⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),Z5084,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1973 102),(R Z5724 u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2753,Z6889,Z2753,Z2753⟩,⟨Z3763,Z7586,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4228,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5227,Z1125,Z1125⟩,⟨(R Z2264 u42 42),Z5998,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2976 121),Z7076,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4412,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1346 31),Z5338,(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2456,Z6234,Z2456,Z2456⟩,⟨(R u128 Z3292 128),Z7227,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4671,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1782,(R Z5502 u91 91),Z1782,Z1782⟩,⟨Z2671,Z6618,Z2671,Z2671⟩,⟨Z3570,Z7432,Z3570,Z3570⟩⟩,⟨⟨Z916,Z5106,Z916,Z916⟩,⟨Z2039,(R Z5748 u103 103),Z2039,Z2039⟩,⟨(R u53 Z2807 53),Z6920,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R Z7650 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7752 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5169,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2121 121),Z5829,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),Z6971,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4292,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1192,Z5282,Z1192,Z1192⟩,⟨Z2319,Z6070,Z2319,Z2319⟩,⟨(R u121 Z3036 121),Z7126,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4548 u103 103),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5407,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2498,Z6338,Z2498,Z2498⟩,⟨Z3341,Z7278,Z3341,Z3341⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z4712,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u4 Z1836 4),Z5562,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,Z6719,Z2707,Z2707⟩,⟨Z3680,Z7476,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4136,Z7824,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5187,Z1023,Z1023⟩,⟨Z2194,Z5852,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z7016,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4340 u91 91),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2406,Z6110,Z2406,Z2406⟩,⟨Z3092,Z7183,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z560 4),Z4622,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u31 (R u15 Z1572 15) 31),(R Z5428 u91 91),(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨Z2599,Z6430,Z2599,Z2599⟩,⟨Z3388,(R Z7333 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5069,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5579,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2738 117),Z6800,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R (R Z7527 u94 94) u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4184,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1078,(R (R Z5211 u91 91) u103 103),Z1078,Z1078⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z7047,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4390,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,(R Z5323 u91 91),Z1312,Z1312⟩,⟨Z2428,Z6182,Z2428,Z2428⟩,⟨(R Z3179 u64 64),Z7204,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R u102 Z1739 102),(R Z5490 u91 91),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2648,Z6514,Z2648,Z2648⟩,⟨Z3493,Z7409,Z3493,Z3493⟩⟩,⟨⟨Z885,(R Z5088 u91 91),Z885,Z885⟩,⟨Z1982,(R Z5729 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6902,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3780,Z7621,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5231,Z1129,Z1129⟩,⟨(R u106 Z2270 106),(R Z6014 u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7087,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4518 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5371 u103 103),Z1394,Z1394⟩,⟨Z2463,Z6262,Z2463,Z2463⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7238 u94 94),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4678,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1790,(R Z5506 u91 91),Z1790,Z1790⟩,⟨Z2678,Z6642,Z2678,Z2678⟩,⟨Z3585,Z7441,Z3585,Z3585⟩⟩,⟨⟨Z940,Z5110,Z940,Z940⟩,⟨(R Z2053 u38 38),Z5792,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2817 53),(R Z6928 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3829,Z7679,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7695 u94 94),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),(R Z5141 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z2071 102),Z5807,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2822 53),Z6939,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4250,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,(R Z5260 u103 103),Z1156,Z1156⟩,⟨(R u106 Z2279 106),Z6034,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3001 57),Z7105,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4526 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1431 96),Z5394,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2475 u64 64),Z6286,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7246,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4686,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1815,(R Z5537 u103 103),Z1815,Z1815⟩,⟨Z2690,Z6666,Z2690,Z2690⟩,⟨Z3596,(R (R Z7449 u94 94) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z7759 u94 94) u110 110),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5174,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2164 106),Z5838,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2902 128),(R Z6982 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u102 Z264 102),Z4304,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u96 Z1210 96),Z5289,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2344 u110 110),Z6080,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7135 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z523,Z4596,Z523,Z523⟩,⟨Z1507,Z5414,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6362 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4722,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z6729,Z2717,Z2717⟩,⟨Z3691,(R Z7483 u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4162,Z7835,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5193 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2210,Z5857,Z2210,Z2210⟩,⟨(R u121 Z2932 121),(R Z7023 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4348 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5306,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u15 Z2411 15),(R Z6130 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3098,Z7189,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),Z4632,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5461 u91 91) u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2608,(R Z6454 u94 94),Z2608,Z2608⟩,⟨Z3418,Z7351,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),Z5074,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1957 102),Z5584,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2744 117),Z6837,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3739,Z7567,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4194 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z5217 u91 91),Z1098,Z1098⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z7066,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4400,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,Z5331,Z1334,Z1334⟩,⟨(R (R Z2449 u79 79) u103 103),Z6206,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7213,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u78 Z632 78),Z4659,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5495 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2662,(R Z6546 u94 94),Z2662,Z2662⟩,⟨Z3531,Z7420,Z3531,Z3531⟩⟩,⟨⟨Z899,(R Z5096 u91 91),Z899,Z899⟩,⟨Z2001,(R Z5737 u103 103),Z2001,Z2001⟩,⟨(R u117 Z2783 117),Z6910,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3791,Z7641,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,Z7716,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z5145 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z6943,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4260,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1177 u95 95),(R Z5264 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2284 106),Z6042,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3011 57),Z7113,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4534 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1439 96),Z5400,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2485,Z6306,Z2485,Z2485⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7254 u94 94),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4695,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R Z5541 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2695,(R Z6690 u110 110),Z2695,Z2695⟩,⟨Z3632,Z7466,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7764 u94 94) u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5178,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5843,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2908,(R Z6995 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4312,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u96 Z1217 96),Z5293,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2351,(R Z6088 u110 110),Z2351,Z2351⟩,⟨(R u128 Z3084 128),Z7165,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4606,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u31 (R u15 Z1565 15) 31),(R (R Z5420 u91 91) u103 103),(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6386 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4730,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u68 Z1860 68),Z5572,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6742,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3718,(R Z7502 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4168,(R Z7844 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5201,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2216,Z5861,Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R Z7031 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4362 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),Z5310,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2415,Z6150,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7194,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4640,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),(R Z5478 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6474,Z2613,Z2613⟩,⟨Z3427,Z7386,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z5081,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1969 102),(R Z5718 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2749 117),(R Z6878 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,(R Z7578 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4212 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R Z5221 u91 91),Z1115,Z1115⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z7072 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z5335,Z1338,Z1338⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6218 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 Z3245 128),(R Z7223 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z645,Z4666,Z645,Z645⟩,⟨Z1770,(R Z5499 u91 91),Z1770,Z1770⟩,⟨Z2667,Z6606,Z2667,Z2667⟩,⟨Z3550,Z7429,Z3550,Z3550⟩⟩,⟨⟨Z913,(R Z5100 u91 91),Z913,Z913⟩,⟨Z2035,(R Z5743 u103 103),Z2035,Z2035⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6914,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3801,(R Z7647 u94 94),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7727 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5163,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5824,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2878,(R Z6961 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z225,Z4282,Z225,Z225⟩,⟨(R Z1181 u95 95),Z5277,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2302,Z6054,Z2302,Z2302⟩,⟨(R u121 Z3026 121),Z7122,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4542 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1472,Z5404,Z1472,Z1472⟩,⟨Z2489,Z6326,Z2489,Z2489⟩,⟨Z3319,(R Z7274 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z714 15),Z4704,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1831 4),Z5557,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6714,Z2704,Z2704⟩,⟨Z3642,Z7472,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3942,(R Z7819 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5849,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2918 57),(R Z6999 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4334 u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1226 96),Z5298,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2403,Z6096,Z2403,Z2403⟩,⟨Z3088,Z7176,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z554 4),Z4616,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u31 (R u15 Z1569 15) 31),(R Z5425 u91 91),(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨Z2582,Z6406,Z2582,Z2582⟩,⟨Z3382,Z7302,Z3382,Z3382⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5065,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1865,Z5576,Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z6752,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R Z7518 u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4176,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z5206,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2223,Z5867,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4378 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5316 u91 91) u103 103),Z1302,Z1302⟩,⟨(R u15 Z2419 15),Z6170,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7198 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4646,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5485 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2639,(R Z6494 u94 94),Z2639,Z2639⟩,⟨Z3475,(R Z7401 u94 94),Z3475,Z3475⟩⟩,⟨⟨Z859,Z5085,Z859,Z859⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5725 u103 103),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2754 53),Z6895,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3775,(R (R Z7593 u94 94) u110 110),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4230,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),Z5228,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2266 u42 42),Z6002,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2977 121),Z7079,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1347 31),Z5339,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2458,Z6238,Z2458,Z2458⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7228 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4672,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1787,(R Z5503 u91 91),Z1787,Z1787⟩,⟨Z2672,Z6630,Z2672,Z2672⟩,⟨Z3581,(R Z7434 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z917,Z5107,Z917,Z917⟩,⟨Z2040,(R Z5749 u103 103),Z2040,Z2040⟩,⟨(R u53 Z2808 53),(R Z6922 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,Z7673,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7754 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5170,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2884 u64 64),(R Z6972 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4296,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1198,Z5284,Z1198,Z1198⟩,⟨Z2320,Z6072,Z2320,Z2320⟩,⟨(R u121 Z3037 121),(R Z7131 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,(R Z4552 u103 103),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u95 95),Z5408,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u128 Z2499 128),Z6342,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3351,(R Z7279 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z718 15),Z4714,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1837 4),Z5563,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,(R Z6721 u94 94),Z2713,Z2713⟩,⟨Z3683,Z7477,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4146 u103 103),Z7825,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5188,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2196,Z5853,Z2196,Z2196⟩,⟨(R u57 Z2928 57),(R Z7018 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4342 u91 91),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),Z5302,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z6114,Z2407,Z2407⟩,⟨Z3094,(R Z7184 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z561 4),Z4624,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u31 (R u15 Z1573 15) 31),(R Z5429 u91 91),(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨Z2600,(R Z6434 u110 110),Z2600,Z2600⟩,⟨Z3412,Z7337,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z799 78),Z5070,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5580,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2739 117),(R Z6819 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R Z7529 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4186,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R Z5213 u91 91),Z1087,Z1087⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z7050,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4392,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R Z5324 u91 91),Z1313,Z1313⟩,⟨Z2430,Z6186,Z2430,Z2430⟩,⟨(R Z3180 u64 64),(R Z7205 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4652,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u106 Z1740 106),(R Z5491 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2649,(R Z6518 u110 110),Z2649,Z2649⟩,⟨Z3495,Z7411,Z3495,Z3495⟩⟩,⟨⟨Z887,(R (R Z5091 u91 91) u103 103),Z887,Z887⟩,⟨Z1984,(R Z5731 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6904,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3784,(R Z7627 u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4240,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u31 Z1134 31),Z5232,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R u106 Z2271 106),Z6018,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2981 121),Z7089,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4520 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z5386,Z1398,Z1398⟩,⟨Z2465,Z6266,Z2465,Z2465⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7242,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4679,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1793,(R Z5507 u91 91),Z1793,Z1793⟩,⟨Z2679,Z6646,Z2679,Z2679⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩,⟨⟨Z941,Z5111,Z941,Z941⟩,⟨(R Z2056 u38 38),Z5795,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2818 53),Z6929,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R Z7682 u110 110),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,Z7712,(R u1 Z9 1)⟩,⟨Z966,(R Z5142 u103 103),Z966,Z966⟩,⟨(R u102 Z2072 102),Z5812,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2833 117),Z6940,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4252,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R Z5261 u103 103),Z1161,Z1161⟩,⟨(R u106 Z2280 106),Z6036,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3002 57),Z7107,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4528 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1432 96),Z5395,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2477 u64 64),Z6294,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7251 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4688,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1816 u103 103),(R Z5538 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2691,(R Z6674 u110 110),Z2691,Z2691⟩,⟨Z3609,(R Z7450 u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7760 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5175,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2176 106),Z5839,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2903 128),Z6986,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z268 78),Z4306,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1212,Z5290,Z1212,Z1212⟩,⟨(R Z2345 u110 110),Z6082,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3074 u64 64),Z7155,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4598,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1509,Z5415,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6374,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z723 15),Z4724,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1854 68),Z5569,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,Z6731,Z2718,Z2718⟩,⟨Z3694,(R Z7484 u110 110),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4165,(R Z7837 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5194,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7024,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4354 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5307,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2412,Z6138,Z2412,Z2412⟩,⟨Z3102,Z7190,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z577 68),Z4636,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z5462 u91 91) u103 103),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2609,(R Z6456 u94 94),Z2609,Z2609⟩,⟨Z3420,(R Z7356 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z825 1),(R Z5077 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1962 102),Z5585,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2745 117),(R Z6842 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3743,(R Z7568 u94 94),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4196 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R Z5218 u91 91),Z1101,Z1101⟩,⟨Z2239,Z5970,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z7068,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4401,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1335 u94 94),Z5332,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2450 u79 79),Z6210,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3211,(R Z7217 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),Z4660,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1752 106),(R Z5496 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2663,(R Z6558 u94 94),Z2663,Z2663⟩,⟨Z3534,Z7421,Z3534,Z3534⟩⟩,⟨⟨Z901,(R Z5097 u91 91),Z901,Z901⟩,⟨Z2002,(R Z5738 u103 103),Z2002,Z2002⟩,⟨(R u117 Z2784 117),Z6911,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3795,(R Z7644 u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,Z7721,(R u1 Z14 1)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨(R u57 Z2100 57),Z5819,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),Z6944,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4270 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R Z5265 u103 103),Z1178,Z1178⟩,⟨Z2293,Z6046,Z2293,Z2293⟩,⟨(R u57 Z3012 57),(R Z7114 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4536 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1444 u91 91),Z5401,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u128 Z2486 128),(R Z6310 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7255 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z4696,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u4 Z1825 4),Z5554,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,(R Z6694 u110 110),Z2697,Z2697⟩,⟨Z3633,Z7468,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3902,(R Z7766 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5179,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5844,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2914 57),(R Z6996 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R Z4316 u91 91),Z281,Z281⟩,⟨(R u96 Z1219 96),Z5295,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6089,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u128 Z3085 128),(R Z7167 u110 110),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z546,Z4608,Z546,Z546⟩,⟨(R u31 Z1566 31),(R Z5422 u91 91),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2560,Z6390,Z2560,Z2560⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨(R u68 Z1862 68),Z5573,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6745,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3719,Z7510,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4170,(R Z7849 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5202,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2220,Z5864,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z7034,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4364 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z5311,Z1288,Z1288⟩,⟨(R u15 Z2416 15),(R Z6154 u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7195,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4642,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),(R Z5479 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6478 u110 110),Z2623,Z2623⟩,⟨Z3460,(R Z7392 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z849 65),Z5082,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5721 u103 103),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2751 117),Z6884,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3760,Z7582,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4220,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),(R Z5224 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2247,Z5986,Z2247,Z2247⟩,⟨(R u121 Z2974 121),Z7074,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),Z5336,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2454,Z6222,Z2454,Z2454⟩,⟨(R Z3263 u95 95),Z7224,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z651 u79 79),Z4668,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1771,(R Z5500 u91 91),Z1771,Z1771⟩,⟨Z2668,Z6610,Z2668,Z2668⟩,⟨Z3566,(R Z7430 u110 110),Z3566,Z3566⟩⟩,⟨⟨Z914,(R Z5101 u91 91),Z914,Z914⟩,⟨Z2036,(R Z5745 u103 103),Z2036,Z2036⟩,⟨(R u117 Z2788 117),Z6915,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3803,(R (R Z7648 u94 94) u110 110),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7728 u110 110),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5166,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5825,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2880 u64 64),(R Z6967 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,Z4286,Z228,Z228⟩,⟨Z1182,Z5278,Z1182,Z1182⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨(R u121 Z3027 121),(R Z7124 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4544 u103 103),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1490,Z5405,Z1490,Z1490⟩,⟨(R u128 Z2490 128),Z6330,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3331,Z7275,Z3331,Z3331⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z4708,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R u4 Z1833 4),Z5559,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2705,Z6715,Z2705,Z2705⟩,⟨Z3644,Z7474,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3962,Z7820,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z5183,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5850,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2921 57),Z7010,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z304,(R Z4336 u91 91),Z304,Z304⟩,⟨(R u96 Z1228 96),Z5299,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2404,Z6102,Z2404,Z2404⟩,⟨(R u128 Z3089 128),(R Z7178 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4618,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u31 (R u15 Z1570 15) 31),(R Z5426 u91 91),(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3384,(R Z7303 u110 110),Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5066,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1885 53),Z5577,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z6783 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3727,Z7520,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4180,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,Z5207,Z1070,Z1070⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4380 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R Z5320 u91 91),Z1305,Z1305⟩,⟨(R u15 Z2420 15),Z6174,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7199,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4647,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),(R Z5487 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6506,Z2645,Z2645⟩,⟨Z3488,Z7404,Z3488,Z3488⟩⟩,⟨⟨Z864,Z5086,Z864,Z864⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5727 u103 103),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2755 53),Z6898,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3776,Z7616,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4232,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),Z5229,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2268 u42 42),Z6006,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7080,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5369 u103 103),Z1349,Z1349⟩,⟨Z2459,Z6246,Z2459,Z2459⟩,⟨(R u128 Z3295 128),Z7232,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4674,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1788,(R Z5504 u91 91),Z1788,Z1788⟩,⟨Z2673,Z6634,Z2673,Z2673⟩,⟨Z3582,Z7437,Z3582,Z3582⟩⟩,⟨⟨Z935,Z5108,Z935,Z935⟩,⟨Z2047,(R Z5750 u103 103),Z2047,Z2047⟩,⟨(R u53 Z2809 53),Z6925,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3827,(R Z7674 u110 110),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R (R Z7755 u94 94) u110 110),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5171,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),Z6976,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4298,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),Z5285,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2321,Z6074,Z2321,Z2321⟩,⟨(R u121 Z3039 121),(R Z7132 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4590,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1498 u94 94),Z5409,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u128 Z2500 128),Z6350,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4716,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,Z6723,Z2714,Z2714⟩,⟨Z3684,(R Z7479 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4148 u103 103),(R Z7827 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5189,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2198,Z5854,Z2198,Z2198⟩,⟨(R u57 Z2929 57),Z7019,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4343 u91 91),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5303,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u15 Z2408 15),Z6118,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3095 128),Z7185,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4626,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u31 Z1575 31) u32 32),(R Z5430 u91 91),(R (R u31 Z1575 31) u32 32),(R (R u31 Z1575 31) u32 32)⟩,⟨Z2601,Z6438,Z2601,Z2601⟩,⟨Z3413,(R Z7343 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5071,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 Z1914 117),Z5581,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,Z7540,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4188,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z5214 u91 91),Z1088,Z1088⟩,⟨Z2233,Z5956,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z7051,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4394,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,(R Z5325 u91 91),Z1316,Z1316⟩,⟨Z2433,Z6190,Z2433,Z2433⟩,⟨(R Z3181 u64 64),Z7209,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4654,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5492 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2658,Z6526,Z2658,Z2658⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩,⟨⟨Z888,(R Z5093 u91 91),Z888,Z888⟩,⟨Z1986,(R Z5734 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3786,(R Z7633 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z175,Z4244,Z175,Z175⟩,⟨Z1135,Z5233,Z1135,Z1135⟩,⟨(R u106 Z2272 106),Z6022,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7091 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4522 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z5387,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2467,Z6270,Z2467,Z2467⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7243,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4680,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1805,(R Z5508 u91 91),Z1805,Z1805⟩,⟨Z2680,Z6654,Z2680,Z2680⟩,⟨Z3589,(R Z7446 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z942,Z5112,Z942,Z942⟩,⟨(R u102 Z2067 102),Z5798,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2819 53),Z6934,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,(R Z7691 u94 94),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3859,Z7713,(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z5143 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2081 u103 103),Z5813,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2834 117),Z6941,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4256 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,(R Z5262 u103 103),Z1174,Z1174⟩,⟨(R u106 Z2281 106),Z6038,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3003 57),(R Z7108 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4530 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u96 Z1433 96),Z5398,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2478 u64 64),Z6298,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7252 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z4690,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R Z1817 u103 103),(R Z5539 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2693,Z6678,Z2693,Z2693⟩,⟨Z3613,(R Z7451 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7761 u94 94),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5176,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2177 106),Z5840,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,Z6989,Z2904,Z2904⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4308,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u96 Z1213 96),Z5291,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2346 u110 110),Z6084,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3075 u64 64),Z7160,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4600,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,(R Z7287 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4726,(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,Z7486,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4166,(R Z7838 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5197 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2214,Z5859,Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7025,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4356 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5308,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z6142,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7191,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4638,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5476 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6466,Z2610,Z2610⟩,⟨Z3422,(R Z7359 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z5079,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1963 102),Z5586,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2747 117),(R Z6846 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R Z7574 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4198,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,(R Z5219 u91 91),Z1103,Z1103⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7070,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4402,Z387,Z387⟩,⟨(R Z1336 u94 94),Z5333,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6212,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),Z7221,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4662,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5497 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2665,(R Z6562 u94 94),Z2665,Z2665⟩,⟨Z3546,(R Z7424 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z908,(R Z5098 u91 91),Z908,Z908⟩,⟨Z2003,(R Z5740 u103 103),Z2003,Z2003⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6912,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3797,(R Z7645 u94 94),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7724,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5159,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2102 57),Z5822,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2847 117),Z6953,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4272 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1179 u95 95),(R Z5266 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨(R u57 Z3013 57),Z7115,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4538 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨Z2487,Z6318,Z2487,Z2487⟩,⟨(R u128 Z3311 128),Z7272,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4700,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1827 4),Z5555,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z6702,Z2701,Z2701⟩,⟨Z3637,(R Z7470 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3930 u103 103),(R Z7812 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5180,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5847,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z6997 u94 94) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4326 u91 91) u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1222 96),Z5296,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2401,Z6090,Z2401,Z2401⟩,⟨Z3086,(R Z7168 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z548 4),Z4612,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u31 (R u15 Z1567 15) 31),(R Z5423 u91 91),(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3378,(R Z7297 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z765 15),(R Z5058 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1863 68),Z5574,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6746,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3721,(R Z7512 u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4172,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5204,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2221,Z5865,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4366 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,Z5312,Z1299,Z1299⟩,⟨(R u15 Z2417 15),Z6158,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7196,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4644,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R Z5482 u91 91),Z1706,Z1706⟩,⟨Z2634,Z6482,Z2634,Z2634⟩,⟨Z3470,Z7399,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),Z5083,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5723 u103 103),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2752 117),Z6886,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3762,(R Z7584 u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4224,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),Z5226,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2248,(R Z5990 u94 94),Z2248,Z2248⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7075,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),Z5337,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2455,Z6226,Z2455,Z2455⟩,⟨(R u128 Z3291 128),Z7225,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4670,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1773,(R Z5501 u91 91),Z1773,Z1773⟩,⟨Z2670,(R Z6614 u110 110),Z2670,Z2670⟩,⟨Z3568,Z7431,Z3568,Z3568⟩⟩,⟨⟨Z915,(R Z5104 u103 103),Z915,Z915⟩,⟨Z2038,(R Z5747 u103 103),Z2038,Z2038⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6917,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3806,(R Z7649 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7748 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5168,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5826,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2881 u64 64),Z6968,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,Z5281,Z1186,Z1186⟩,⟨Z2318,(R Z6062 u94 94),Z2318,Z2318⟩,⟨(R u121 Z3028 121),Z7125,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4546 u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5406,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u128 Z2497 128),(R Z6334 u110 110),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3337,Z7276,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z716 15),Z4710,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1834 4),Z5561,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,Z6717,Z2706,Z2706⟩,⟨Z3645,(R Z7475 u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4128,Z7821,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z5185,Z1018,Z1018⟩,⟨Z2189,Z5851,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7014,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4338 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,Z5300,Z1231,Z1231⟩,⟨(R u15 Z2405 15),Z6106,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3091 128),Z7181,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4620,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u31 Z1571 31),(R Z5427 u91 91),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2598,Z6426,Z2598,Z2598⟩,⟨Z3385,Z7304,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z797 78),Z5067,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5578,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2737 117),Z6790,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z7525 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4182,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R Z5208 u91 91),Z1076,Z1076⟩,⟨Z2225,Z5870,Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z7043 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4388,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R Z5321 u91 91),Z1310,Z1310⟩,⟨(R u15 Z2421 15),Z6178,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3158,Z7200,Z3158,Z3158⟩⟩,⟨⟨Z595,Z4648,Z595,Z595⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5488 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2647,Z6510,Z2647,Z2647⟩,⟨Z3489,Z7408,Z3489,Z3489⟩⟩,⟨⟨Z882,Z5087,Z882,Z882⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5728 u103 103),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2757 53),Z6901,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3778,Z7618,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4236,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),Z5230,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2269 106),Z6010,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2979 121),(R Z7085 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4420,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1358 31),(R Z5370 u103 103),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2461,(R Z6254 u94 94),Z2461,Z2461⟩,⟨(R u128 Z3296 128),Z7233,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4676,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1789,(R Z5505 u91 91),Z1789,Z1789⟩,⟨Z2677,(R Z6638 u110 110),Z2677,Z2677⟩,⟨Z3583,Z7438,Z3583,Z3583⟩⟩,⟨⟨Z938,Z5109,Z938,Z938⟩,⟨(R Z2052 u38 38),Z5789,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2810 53),Z6926,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3828,(R Z7678 u110 110),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7756 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z5172,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2893 128),(R Z6978 u110 110),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z262 78),Z4300,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1207 u32 32),Z5287,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2336,Z6076,Z2336,Z2336⟩,⟨Z3052,(R (R Z7133 u94 94) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z512 15),Z4592,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1499 u95 95),Z5412,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2502 u110 110),Z6354,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3353,Z7281,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z720 15),Z4718,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6725,Z2715,Z2715⟩,⟨Z3686,Z7480,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4156,(R Z7833 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5190,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2204,Z5855,Z2204,Z2204⟩,⟨(R u121 Z2930 121),Z7020,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z334,(R Z4344 u91 91),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5304,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,Z6122,Z2409,Z2409⟩,⟨(R u128 Z3096 128),Z7186,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4628,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5458 u91 91) u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,⟨Z3415,Z7347,Z3415,Z3415⟩⟩,⟨⟨Z811,Z5072,Z811,Z811⟩,⟨(R u117 Z1917 117),Z5582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6827,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,Z7555,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4190,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R Z5215 u91 91),Z1090,Z1090⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨Z2946,Z7062,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4396,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R Z5326 u91 91),Z1328,Z1328⟩,⟨Z2439,(R Z6194 u94 94),Z2439,Z2439⟩,⟨(R Z3182 u64 64),Z7210,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4656,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u102 Z1744 102),(R Z5493 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2660,(R Z6538 u94 94),Z2660,Z2660⟩,⟨Z3501,Z7417,Z3501,Z3501⟩⟩,⟨⟨Z895,(R Z5094 u91 91),Z895,Z895⟩,⟨Z1995,(R Z5735 u103 103),Z1995,Z1995⟩,⟨(R u117 Z2780 117),Z6906,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3787,Z7637,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4246,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u31 Z1137 31),Z5234,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2276,Z6030,Z2276,Z2276⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩,⟨⟨Z436,(R Z4524 u103 103),Z436,Z436⟩,⟨(R Z1419 u32 32),Z5388,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2469,Z6274,Z2469,Z2469⟩,⟨(R u128 Z3301 128),(R Z7244 u110 110),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4682,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1813 u103 103),(R Z5534 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2683,(R Z6658 u110 110),Z2683,Z2683⟩,⟨Z3594,(R Z7447 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z950,Z5113,Z950,Z950⟩,⟨(R u102 Z2068 102),Z5799,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2820 53),Z6935,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R (R Z7693 u94 94) u110 110),Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29073 ok29073)
