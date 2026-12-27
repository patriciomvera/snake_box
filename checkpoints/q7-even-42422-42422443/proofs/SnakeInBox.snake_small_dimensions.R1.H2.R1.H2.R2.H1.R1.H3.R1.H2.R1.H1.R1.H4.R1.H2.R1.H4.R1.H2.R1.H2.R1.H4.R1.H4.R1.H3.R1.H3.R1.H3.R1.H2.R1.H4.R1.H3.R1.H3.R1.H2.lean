import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s29511 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 8264925065921484406828) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047094345) (lf 9371981935014948159574) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 7305793435686459179020) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 95666437783598) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 918829987132964910) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632502292496) (lf 1022421578950361108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 125353251864660) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8412724203990356328502) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1022413883576811558) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569883) (lf 1135002771930857500) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216705583) (lf 8043744298613848326220) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321753) (lf 1022431477910601798) (lf 6510321753) (lf 6510321753)) (lf 3440973))) (node (node (node (lf 1597579) (lf 94566925828124) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 8412634126500250615852) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 9298194966416557129828) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 7674701296663068655630) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 981884783251111990) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 8043744282121173909550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 1022421579084578838) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7674566195271317061658) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1026940570734198874) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 9298077849736501100602) (lf 1515703) (lf 1515703)) (node (lf 68725987057755) (lf 1022420481317765168) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277079) (lf 7010609516003201613862) (lf 3277079) (lf 3277079))) (node (node (lf 10805764239) (lf 1008908577555300380) (lf 10805764239) (lf 10805764239)) (node (lf 4228325409) (lf 981897974504915022) (lf 4228325409) (lf 4228325409)) (node (lf 123709890961617) (lf 5903624713299868942348) (lf 123709890961617) (lf 123709890961617)) (lf 3424599))) (node (node (node (lf 188423) (lf 119855827861532) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 9298122878036193493036) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 1130504670935449612) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958119) (lf 6125039689778361270292) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 981886982408585274) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 1022421579353014298) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16510550200) (lf 7969930273233320935450) (lf 16510550200) (lf 16510550200))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 8265105217603160948794) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1022431476971077688) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260711) (lf 7969849220534656024624) (lf 3260711) (lf 3260711))) (node (node (lf 855771900466610318) (lf 1008919572671741980) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13356277955) (lf 9371954909019137376334) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408225))) (node (node (node (lf 1253509) (lf 94566926155820) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 6863008546213539004462) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1130507969604599822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973613744) (lf 7010609506107596963860) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 12685041813) (lf 9371873831031705026614) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 1130511269347491872) (lf 14430036119) (lf 14430036119)) (node (lf 16980590780) (lf 6936804522011184791584) (lf 16980590780) (lf 16980590780))) (node (node (lf 14698111123) (lf 963864884028997660) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 9371972912422530613306) (lf 8389107741) (lf 8389107741)) (node (lf 17114603735) (lf 1022424880303865918) (lf 17114603735) (lf 17114603735)) (node (lf 3211577) (lf 8117459209618201296958) (lf 3211577) (lf 3211577))) (node (node (lf 10773096719422698307588) (lf 1008926169741606940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 1144037459110920276) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 6493992581253686394892) (lf 57731273498697) (lf 57731273498697)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 8264961094718503436332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9298167939321234718810) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 6493974567954688507918) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 1008901983103090734) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 9371864819434403758126) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1130517865612050452) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 8117414151631694954518) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 139646903238740) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 1022421580158320678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 8117504229121800667168) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477261) (lf 963870381587218460) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 9371909871923351961676) (lf 12819325103) (lf 12819325103)) (node (lf 6510321697) (lf 1022438074980466758) (lf 6510321697) (lf 6510321697)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 100064484048924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 8265069181109560524844) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 124807858315334) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 8117540248023215046670) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 1026920779524898870) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 8265123225404600696878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1130512368188047382) (lf 14430134419) (lf 14430134419)) (node (lf 2023607) (lf 7010555466210603302938) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 1144034161046044762) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 8043708259921224646714) (lf 1515673) (lf 1515673)) (node (lf 51133398294557) (lf 1022424879364341808) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244315) (lf 7969849215037097885734) (lf 3244315) (lf 3244315))) (node (node (lf 1319055) (lf 1144016568389681180) (lf 1319055) (lf 1319055)) (node (lf 516129) (lf 8043744299713359953998) (lf 516129) (lf 516129)) (node (lf 1013430876934635680) (lf 6789068428839538032652) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211609))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 8486484153190006341676) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 1022424876948422668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 7010483405318030360596) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 1026922978682372154) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 9371783759039157452854) (lf 1499315) (lf 1499315)) (node (lf 12618104419557713788998) (lf 1130524463084568602) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024123) (lf 6494001599448057430048) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 1135033558861054054) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 9371909862027747311674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766861) (lf 1022421581634715708) (lf 139103053766861) (lf 139103053766861)) (node (lf 3440941) (lf 8117414170323392626744) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164750401552) (lf 117653516222492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 9372081009808703979598) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 8117261023746805940236) (lf 127558718603428) (lf 127558718603428)) (lf 3457381))) (node (node (node (lf 1384593) (lf 981879282806915079) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 9371765740242601426990) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758551622) (lf 1130517865209397262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 7674701299961603538964) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 1144026464598868044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416491669) (lf 1135007169977679926) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603545) (lf 1022435873407041568) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678910) (lf 8117396142730743578656) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120409073868947) (lf 1135001672419213340) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 927853679062138956) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698602703) (lf 1130522266477199422) (lf 14698602703) (lf 14698602703)) (node (lf 3359035) (lf 8560280146579838173246) (lf 3359035) (lf 3359035))) (node (node (lf 15369314469) (lf 1026943867054456860) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 1144052852273938516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 7010555458514021908492) (lf 15638257893) (lf 15638257893)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 8117288046444081840142) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 1135002772669693998) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155307) (lf 8265069182209072152622) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 1044959918052671508) (lf 14027432137) (lf 14027432137)) (node (lf 8389566549) (lf 8117459187627968741398) (lf 8389566549) (lf 8389566549))) (node (node (lf 83572884127876) (lf 1026938371710943318) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853147) (lf 1130512369261789222) (lf 14832853147) (lf 14832853147)) (node (lf 3211535) (lf 7231916400593078714404) (lf 3211535) (lf 3211535))) (node (node (lf 51129237020685) (lf 1035927976698888220) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551833775) (lf 9371927886321861476428) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510223393) (lf 1022438075651555408) (lf 6510223393) (lf 6510223393)) (lf 3244369))) (node (node (node (lf 303109) (lf 112159246352412) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 963864884029325356) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 6125012668180596998164) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 1144014369836744758) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719401) (lf 9371954891426951331886) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 1022438071759241238) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 8117396139432208695322) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893719) (lf 1035951068523839584) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 9371873833230728282170) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 1130524464560963632) (lf 53332555767885) (lf 53332555767885)) (node (lf 3522845) (lf 8117504232420335550502) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 981896874993221660) (lf 1269911) (lf 1269911)) (node (lf 4094042145) (lf 8265123242996786741326) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 7674512144379207122956) (lf 1892579) (lf 1892579)) (lf 3359067))) (node (node (node (lf 598057) (lf 138547525812252) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 8486511174787770613804) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1022438071088152588) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 7010501419716539875348) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 8265060179407863906358) (lf 12550856883) (lf 12550856883)) (node (lf 14564384979) (lf 1130500274231050272) (lf 14564384979) (lf 14564384979)) (node (lf 2072827) (lf 8117315077937450762272) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 1144052852743716988) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 9298140900131284402234) (lf 4094124077) (lf 4094124077)) (node (lf 138553499295962) (lf 1022431477239513148) (lf 138553499295962) (lf 138553499295962)) (node (lf 3408175) (lf 7305766440476973973564) (lf 3408175) (lf 3408175))) (node (node (lf 2617548835) (lf 138546787287068) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1144031961552699476) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 6936696424625011425292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615))) (node (node (node (lf 1646761) (lf 1035922481221517356) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 7896044228741662457902) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1044959917650018318) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 8117504222524730900500) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1008919575289135182) (lf 1812127763) (lf 1812127763)) (node (lf 101167016476820) (lf 8412679167994082541622) (lf 101167016476820) (lf 101167016476820)) (node (lf 12691792317210438467608) (lf 1044959918857977888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024097) (lf 7674692299359418548256) (lf 1024097) (lf 1024097))) (node (node (lf 18143888236557) (lf 918829986595848220) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 9298086866831360507980) (lf 4228341815) (lf 4228341815)) (node (lf 1794255) (lf 1022425980218163268) (lf 1794255) (lf 1794255)) (lf 3506491)) (node (node (lf 30239724216359) (lf 1135032458745249820) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9371927891819419615318) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 8560081960708442816524) (lf 15638257833) (lf 15638257833)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 94566925828103) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 9297996777246626889772) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 9371972933313251541088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 7969786151448175050766) (lf 1958091) (lf 1958091))) (node (node (lf 112709673787531) (lf 918834388467810358) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155279) (lf 981880382318870574) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206673) (lf 1022413882503069718) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 6493974574551758274586) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 1144031962022789206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7896125300132025040954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1130524463889874982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 6936768496512700645414) (lf 3195157) (lf 3195157))) (node (node (lf 10805797015) (lf 927843783054671900) (lf 10805797015) (lf 10805797015)) (node (lf 4228358193) (lf 9298194953222417596492) (lf 4228358193) (lf 4228358193)) (node (lf 15101304993) (lf 5903597691702104670220) (lf 15101304993) (lf 15101304993)) (lf 3424597))) (node (node (node (lf 1351813) (lf 117653515763717) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1144008871808499756) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1022407284762116108) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 7010456383720266088468) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 102263507550266) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 9372080992216517935150) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 1022408385213284378) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577667257) (lf 8117414153830718210074) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825475609) (lf 1144037459110920197) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 1035930175722389562) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555702301) (lf 1130507972423172152) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195173) (lf 8117396151526836600880) (lf 3195173) (lf 3195173))) (node (node (lf 12819030159) (lf 1135019264605519900) (lf 12819030159) (lf 12819030159)) (node (lf 466993) (lf 9371927887421373104206) (lf 466993) (lf 466993)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (lf 3490139))) (node (node (node (lf 1253511) (lf 819749699107340332) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9298185928430976794668) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1130491476929937422) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638077617) (lf 7010555462912068419604) (lf 15638077617) (lf 15638077617))) (node (node (lf 11879456911) (lf 112159246417996) (lf 11879456911) (lf 11879456911)) (node (lf 12685090995) (lf 8043708257722201391158) (lf 12685090995) (lf 12685090995)) (node (lf 119311441649815) (lf 1130506871300915232) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707987) (lf 837764092583575580) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860077) (lf 9298167921729048674362) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101288663) (lf 990895278759051324) (lf 15101288663) (lf 15101288663)) (node (lf 3211569) (lf 8117450201319434911804) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1026938369496236060) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1144034160575987796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309929))) (node (node (node (lf 1812045835) (lf 1144008872412823596) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580123788) (lf 8486340039101441851438) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 1022407285298987028) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 7674566193072293806102) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1144027564110495822) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 8265123229802647207990) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 1130507971080994852) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 981880382318559260) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 1008918473160163404) (lf 8523341879) (lf 8523341879)) (node (lf 2089167) (lf 1022435875822960708) (lf 2089167) (lf 2089167)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 1144052852273938460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 9371954913417183887446) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 7969840193544191967244) (lf 15638241449) (lf 15638241449)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 8412499018511429255212) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 9372081014206750490710) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 7969930265536739541004) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 963865986695086126) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 7896125293534955274286) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502259728) (lf 1130507970007253012) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 6936804516513626652694) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 126452763508820) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374922) (lf 1022418281623388198) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227913) (lf 8117450185926272122912) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 1144009971319816220) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 8265105227498765598796) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555800609) (lf 1130517868967493702) (lf 53332555800609) (lf 53332555800609)) (lf 3457357))) (node (node (node (lf 1335443) (lf 94567060045852) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9298077842039919706156) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 9371981942711529554020) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 7969849201842958352398) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 981884783385329718) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8265105211006091182126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1130507970141470742) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 7969714100451206758426) (lf 2089207) (lf 2089207))) (node (node (lf 14429642899) (lf 1035947769988956250) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 9371864826031473524794) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 1130506872374657072) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293463) (lf 8117414160427787976742) (lf 3293463) (lf 3293463))) (node (node (lf 12819112087) (lf 1026922976333217820) (lf 12819112087) (lf 12819112087)) (node (lf 516153) (lf 1008919572671791182) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 6051198665889813790732) (lf 123709890961569) (lf 123709890961569)) (lf 3473751))) (node (node (node (lf 319495) (lf 123154228576284) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 9371909854331165917228) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022420478901846028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089199) (lf 6493974571253223391252) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 1008908580038639674) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 8264979114614571089974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1022424877887946778) (lf 1761367) (lf 1761367)) (node (lf 135255501242552) (lf 8117504225823265783834) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12416393367) (lf 1135032459483644004) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718491165) (lf 1130517868027969592) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309863) (lf 8117423173124600873008) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1035941170838618140) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9371972923417646891086) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795))) (node (node (node (lf 1384581) (lf 963864887183458348) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 7527091332868290822190) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989720716) (lf 1022424877082640398) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15570960560) (lf 7674692292762348781588) (lf 15570960560) (lf 15570960560))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 12013838485) (lf 981884780365381686) (lf 12013838485) (lf 12013838485)) (node (lf 9076770979996205891734) (lf 1130512368859136032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104999932092) (lf 7010591498306157215776) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12550627467) (lf 981879282806915100) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 9298194943326812946490) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843415) (lf 1022431477373730878) (lf 1843415) (lf 1843415)) (node (lf 3227961) (lf 7969930293024530235454) (lf 3227961) (lf 3227961))) (node (node (lf 11611185315) (lf 1035947767908483100) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 1144039658134208596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 7010501415318493364236) (lf 57731273498665) (lf 57731273498665)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 8412535047308448284716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 9371954915616207143002) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 6789122473134578204686) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 1026916381478387758) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 927837186387722286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 1022435872601735188) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 7674701301061115166742) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 139647037456468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 9298185933928534933558) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388194831515674) (lf 1130507971215212582) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 8117540257918819696672) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521677) (lf 981884780365135900) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551866543) (lf 8265123241897275113548) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288977) (lf 1130524466037358662) (lf 6510288977) (lf 6510288977)) (lf 3457359))) (node (node (node (lf 1089541) (lf 100064618266652) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 8412643133699505373228) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1130481581190922252) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 1035927978913873974) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 9298140893534214635566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1022431474689376278) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7674638252865355120666) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 1144034161180262490) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8265069188806141919290) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1130511270421233712) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277083) (lf 8117423167627042734118) (lf 3277083) (lf 3277083))) (node (node (lf 1564833) (lf 927853678659469340) (lf 1564833) (lf 1564833)) (node (lf 4094107697) (lf 8265105228598277226574) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 6936642381429482881036) (lf 827491) (lf 827491)) (lf 3227993))) (node (node (node (lf 1368199) (lf 126452763508764) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 9298140892434703007788) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1130512367516958732) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 7674566191972782178324) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1035930177802911802) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 918834385179476022) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788950) (lf 1022407286104293408) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 7010510433512864399392) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 1135033558995271782) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8265123232001670463546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218701) (lf 1130507972691607612) (lf 139103322218701) (lf 139103322218701)) (node (lf 3457325) (lf 7674701319752812838968) (lf 3457325) (lf 3457325))) (node (node (lf 15100813465) (lf 119852807913500) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 981902372551442516) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 6125039685380314759180) (lf 125909249589412) (lf 125909249589412)) (lf 3506533))) (node (node (node (lf 1646737) (lf 1008900883457245228) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 7527109347266800336942) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 1130522263255973902) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 7969849205141493235732) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 963883578881130574) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 1144014369366638646) (lf 12684927125) (lf 12684927125)) (node (lf 53332287332425) (lf 1130522264463933472) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523849825) (lf 7010609512704666730528) (lf 8523849825) (lf 8523849825))) (node (node (lf 120409073868939) (lf 1144008871808172060) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091053) (lf 7896134317226884448332) (lf 16980091053) (lf 16980091053)) (node (lf 17114554583) (lf 1022438074443595838) (lf 17114554583) (lf 17114554583)) (node (lf 3391803) (lf 8117540284307098763344) (lf 3391803) (lf 3391803))) (node (node (lf 15369347237) (lf 1035951066443415580) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 8265123247394833252438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 7231916387398939181068) (lf 15638257893) (lf 15638257893)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 8264979109117012951084) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 9371981937213971415130) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 6936723447322287325198) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 1144009971790233646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 9298086850338686091310) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 1022405086409916438) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 7969930271034297679894) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1035945570965700694) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9372080996614564446262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1022431475763118118) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 7010609514903689986084) (lf 3244303) (lf 3244303))) (node (node (lf 51131384569877) (lf 1135007169977434140) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325175) (lf 9298167931624653324364) (lf 17114325175) (lf 17114325175)) (node (lf 12986944727638820388896) (lf 1044959922079203408) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293521))) (node (node (node (lf 565253) (lf 113258757996572) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 981879282807242796) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1130488178260787212) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 6493947549655459119124) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863934074886) (lf 1144014369970962486) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719377) (lf 9298185929530488422446) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 1022405086678351898) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 7010609509406131847194) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797333) (lf 1035951068658057312) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 963872580610719802) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 1022420481854636088) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178785) (lf 6936804530807277813808) (lf 3178785) (lf 3178785))) (node (node (lf 12819062927) (lf 1008918473160097820) (lf 12819062927) (lf 12819062927)) (node (lf 499761) (lf 8412697195586731589710) (lf 499761) (lf 499761)) (node (lf 1859779) (lf 7969660049559096819724) (lf 1859779) (lf 1859779)) (lf 3391835))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238684) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 9298167914032467279916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 1130524462145044492) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927441) (lf 7231862348601457147924) (lf 16040927441) (lf 16040927441))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 8412634131997808754742) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 1022418281220735008) (lf 14564384967) (lf 14564384967)) (node (lf 2089211) (lf 6789194540624220913696) (lf 2089211) (lf 2089211))) (node (node (lf 7969822190145161576596) (lf 1144052852877934716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124061) (lf 9371927876426256826426) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520908) (lf 1130517868296405052) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3440943) (lf 7674701321951836094524) (lf 3440943) (lf 3440943))) (node (node (lf 11208532131) (lf 139646433132572) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1008926169741606996) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 7010483400919983849484) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457383))) (node (node (node (lf 7379454317793767374980) (lf 1135001673023848492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 8043618181331607306286) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022401787740766228) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1135020364721520718) (lf 10134659219) (lf 10134659219)) (node (lf 103366039732372) (lf 8486466144289054965814) (lf 103366039732372) (lf 103366039732372)) (node (lf 12691792317210304249880) (lf 1022408385884373028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 211114689265760) (lf 7969840204539308245024) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 33537319477275) (lf 927837185984806940) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341807) (lf 9371873843126332932172) (lf 4228341807) (lf 4228341807)) (node (lf 2089179) (lf 1130512371275055172) (lf 2089179) (lf 2089179)) (lf 3522875)) (node (node (lf 56628540153895) (lf 1144039658134208540) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 8412724221582542372950) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 8117396131735627300876) (lf 15638257865) (lf 15638257865)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 95666437472263) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9371783753541599313964) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9298194964217533874272) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 8117360104038119899150) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 927841587856785462) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 1008901980485746734) (lf 131404458762415) (lf 131404458762415)) (node (lf 8265082710607389065360) (lf 1022418280549646358) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800631) (lf 6789122479731647971354) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238889312262) (lf 1144031962157006934) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 8043699252721969889338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 8117360117232259432486) (lf 3162391) (lf 3162391))) (node (node (lf 10805797007) (lf 102260219002908) (lf 10805797007) (lf 10805797007)) (node (lf 4228358177) (lf 9371981929517390020684) (lf 4228358177) (lf 4228358177)) (node (lf 15101272273) (lf 6493893502061884063756) (lf 15101272273) (lf 15101272273)) (lf 3473749))) (node (node (node (lf 1613957) (lf 117656670355484) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 8043744281021662281772) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 1022408384273760268) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 7674539170375017906196) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892968591) (lf 102263641767994) (lf 13892968591) (lf 13892968591)) (node (lf 11879702697) (lf 7600896327959819272246) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 1022413882771505178) (lf 48933972254741) (lf 48933972254741)) (node (lf 15638143161) (lf 7674701303260138422298) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972959257) (lf 1144037459580928096) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 1135009369000935482) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057693) (lf 1022424879901212728) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162407) (lf 7010609521500759752752) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 1144026463994478620) (lf 1237135) (lf 1237135)) (node (lf 466977) (lf 8412724217184495861838) (lf 466977) (lf 466977)) (node (lf 59930162274341) (lf 6125012663782550487052) (lf 59930162274341) (lf 59930162274341)) (lf 3539291))) (node (node (node (lf 1384583) (lf 837764097616855084) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 9371972904725949218860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990906280989769924) (lf 1130494775464869902) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15973810384) (lf 7674638249566820237332) (lf 15973810384) (lf 15973810384))) (node (node (lf 14026940559) (lf 981896877879017548) (lf 14026940559) (lf 14026940559)) (node (lf 12416606373) (lf 8265069186607118663734) (lf 12416606373) (lf 12416606373)) (node (lf 14430134471) (lf 1022421579755667488) (lf 14430134471) (lf 14430134471)) (node (lf 8389369917) (lf 7674638256163890004000) (lf 8389369917) (lf 8389369917))) (node (node (lf 10404224881745549475850) (lf 918828887084204060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570860061) (lf 9371954898024021098554) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101288655) (lf 1022438074309378108) (lf 15101288655) (lf 15101288655)) (node (lf 3424567) (lf 8117459208518689669180) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 1035945568885194780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1026943867054456916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 7969714092754625363980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359083))) (node (node (node (lf 1812062219) (lf 819750798618968110) (lf 1812062219) (lf 1812062219)) (node (lf 846771849111306380) (lf 9297996778346138517550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781587041621250719886) (lf 1022408384810631188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 119855693643860) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 8412697182392592056374) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 1022424878559035428) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 7969849211738563002400) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069845) (lf 1008901980485435420) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 1035940071327039564) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465285902542) (lf 1130522266879852612) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3260743)) (node (node (lf 88859811120685952419553286) (lf 6715398563727063498796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 9298185951520720978006) (lf 5973286981) (lf 5973286981)) (node (lf 1908937) (lf 8117414146134136815628) (lf 1908937) (lf 1908937)) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9371729710346070769708) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 8412724223781565628506) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 8117504218126684389388) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 981880385204600878) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 8043699246124900122670) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 1022424877485293588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056371) (lf 7674674279463350894614) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 138547391594580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 9298167919530025418806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 1022420480646676518) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260681) (lf 8117459193125526880288) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477269) (lf 837769590141796380) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911309487) (lf 8486466156383682871372) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321745) (lf 1022435875957178438) (lf 6510321745) (lf 6510321745)) (lf 3490125))) (node (node (node (lf 1597587) (lf 95666437472284) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9371864818334892130348) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 9372081021903331885156) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 8117423154432903200782) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 1008906381015384118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 9298122879135705120814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1022424877619511318) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 8117288053041151606810) (lf 2023655) (lf 2023655))) (node (node (lf 14429905047) (lf 1135026961791287386) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 927843783457488954) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 1022421580829409328) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326231) (lf 7231979452087373643814) (lf 3326231) (lf 3326231))) (node (node (lf 1319063) (lf 1035930175722176540) (lf 1319063) (lf 1319063)) (node (lf 4228259873) (lf 1135020364117213262) (lf 4228259873) (lf 4228259873)) (node (lf 123709890896033) (lf 6124985642184786214924) (lf 123709890896033) (lf 123709890896033)) (lf 3490135))) (node (node (node (lf 581639) (lf 123154362794012) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 8265123224305089069100) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022421578413490188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958095) (lf 6789122476433113088020) (lf 1958095) (lf 1958095))) (node (node (lf 3288473615) (lf 1008908580172857402) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 1130522264061280282) (lf 48934106587159) (lf 48934106587159)) (node (lf 15571026104) (lf 7010501426313609642016) (lf 15571026104) (lf 15571026104))) (node (node (lf 14563877015) (lf 1144039658604183652) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 8486466146488078221370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977997) (lf 1022438074040942648) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375405) (lf 7969930285327948841008) (lf 3375405) (lf 3375405))) (node (node (lf 2214830097) (lf 1135020364117164060) (lf 2214830097) (lf 2214830097)) (node (lf 14161584323) (lf 9298194954321929224270) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (lf 3375461))) (node (node (node (lf 1646725) (lf 981879282806915077) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 8264961095818015064110) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1130511268139532302) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7969840197942238478356) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1135019265209892940) (lf 14027071633) (lf 14027071633)) (node (lf 12685090981) (lf 1008906378532257846) (lf 12685090981) (lf 12685090981)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7674674284960909033504) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 1008900880973791260) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 9371981919621785370682) (lf 12685107373) (lf 12685107373)) (node (lf 1843407) (lf 1130517868430622782) (lf 1843407) (lf 1843407)) (node (lf 3277113) (lf 8117504245614475083838) (lf 3277113) (lf 3277113))) (node (node (lf 15369281699) (lf 1135026961187029020) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 1135033558256894036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621353597059530792) (lf 6494001588452941152268) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 8486322024707362447494) (lf 9297978762848117375020) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027399365) (lf 9298185953719744233562) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 7674566188674247294990) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 1035923580733145134) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 7896134300734210031662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206735) (lf 1022438071625023508) (lf 15101206735) (lf 15101206735)) (node (lf 1126035161941164210) (lf 7969849206241004863510) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182981046451145187332) (lf 981902375437156438) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802505339063) (lf 9371972910223507357750) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853203) (lf 1022424878693253158) (lf 14832853203) (lf 14832853203)) (node (lf 3244301) (lf 7010510435711887654948) (lf 3244301) (lf 3244301))) (node (node (lf 51131384602653) (lf 1008906378532012060) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325179) (lf 8486484170782192386124) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 1022435876628267088) (lf 53332287299617) (lf 53332287299617)) (lf 3490127))) (node (node (node (lf 106501) (lf 102263507337244) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9298086849239174463532) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 1022398488668962828) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 7969669061156398088212) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 1135007170581987382) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 9371927869829187059758) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130517865746268182) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 8117360110635189665818) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797335) (lf 1026943869269082208) (lf 2214797335) (lf 2214797335)) (node (lf 32439015923739) (lf 8486430117691059191866) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398229021) (lf 1022435874480783408) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375389) (lf 7305793449980110340134) (lf 3375389) (lf 3375389))) (node (node (lf 10403111055) (lf 112155823800348) (lf 10403111055) (lf 10403111055)) (node (lf 4094107681) (lf 9298122896727891165262) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 7010429357724455305228) (lf 843875) (lf 843875)) (lf 3277145))) (node (node (node (lf 1630343) (lf 126452897726492) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 9371927868729675431980) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 7969714097152671875092) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 7896125297933001785398) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 1022408385615937568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007707) (lf 7674593220167616217120) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 1144040758115811430) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8412697184591615311930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 1022424880169648188) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3522861) (lf 7969849224932702535736) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 123151745450012) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1008923970718318676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 6493974566855176880140) (lf 57731273252903) (lf 57731273252903)) (lf 3359079))) (node (node (node (lf 1384601) (lf 1008900883591462956) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 7600896323561772761134) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 1022438071222370318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974931) (lf 8117423157731438084116) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500260) (lf 8043744286519220420662) (lf 103366442500260) (lf 103366442500260)) (node (lf 103971162662587912732344344) (lf 1022438072430329888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040509) (lf 7231970441589584003104) (lf 1040509) (lf 1040509))) (node (node (lf 981886983751221386) (lf 819750793317302300) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 8043708269816829296716) (lf 138551150198956) (lf 138551150198956)) (node (lf 1794263) (lf 1130524465500487742) (lf 1794263) (lf 1794263)) (lf 3440955)) (node (node (lf 8412490009117514285188) (lf 1135030259721961500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 8486484176279750525014) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908967) (lf 7674638245168773726220) (lf 1908967) (lf 1908967)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 8412553061706957799468) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 9372081016405773746266) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 8117315068041846112270) (lf 1958115) (lf 1958115))) (node (node (lf 81000833945388945089052676) (lf 1144009971924451374) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 9371873826633658515502) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1130491477466808342) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 8117504223624242528278) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1135024762768031830) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 7600977394952135344186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569883) (lf 1130517866820010022) (lf 14698569883) (lf 14698569883)) (node (lf 3260687) (lf 7674701308757696561188) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569869) (lf 1144014369366392860) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 9371954907919625748556) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 1022438076188426328) (lf 15101305049) (lf 15101305049)) (lf 3342673))) (node (node (node (lf 1155205) (lf 8926167068) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 1008900880974118956) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 1022405085738827788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 6789095454835348815892) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863866925062) (lf 918836587491065914) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215841098488869093392) (lf 9371972905825460846638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1130491477735243802) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577798361) (lf 7674692296060883664922) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410069) (lf 1135030260326170720) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 981886979388637242) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767837) (lf 1130506872911527992) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211553) (lf 7010591507102250238000) (lf 3211553) (lf 3211553))) (node (node (lf 1269903) (lf 1026932871938015260) (lf 1269903) (lf 1269903)) (node (lf 499745) (lf 8486484171881704013902) (lf 499745) (lf 499745)) (node (lf 1859747) (lf 8117234002149041668108) (lf 1859747) (lf 1859747)) (lf 3440987))) (node (node (node (lf 1106053) (lf 139647037456412) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9371954890327439704108) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1044959917515800588) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927409) (lf 8117306064141126238228) (lf 16040927409) (lf 16040927409))) (node (node (lf 9731956877) (lf 927853682350473292) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 9371864823832450269238) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 1130504672277626912) (lf 16577667287) (lf 16577667287)) (node (lf 2056411) (lf 6936768493214165762080) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 783720896249823260) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8412724206189379584058) (lf 8389107771) (lf 8389107771)) (node (lf 138553297944780) (lf 1022435875286089788) (lf 138553297944780) (lf 138553297944780)) (node (lf 3457327) (lf 7969849227131725791292) (lf 3457327) (lf 3457327))) (node (node (lf 11476967587) (lf 981902372551442460) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1035947767908483156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539303))) (node (node (node (lf 1138699) (lf 1135001673158066220) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 8264979110216524578862) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 1022405086275698708) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 6936696430122569564182) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1135020364855738446) (lf 10403094675) (lf 10403094675)) (node (lf 103366442385556) (lf 9298122883533751631926) (lf 103366442385556) (lf 103366442385556)) (node (lf 15101272279) (lf 1022418281489170468) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 8117414157129253093408) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521691) (lf 95663149137948) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341883) (lf 963882476215369804) (lf 8523341883) (lf 8523341883)) (node (lf 1761487) (lf 1022431477776384068) (lf 1761487) (lf 1761487)) (lf 3350935)) (node (node (lf 56628540203047) (lf 1135033558256893980) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 8486511197877514797142) (lf 5973286983) (lf 5973286983)) (node (lf 1908965) (lf 7010609501709550452748) (lf 1908965) (lf 1908965)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 138547391594503) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 918828887621337132) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 9371981940512506298464) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 7010609502809062080526) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 963870384741597238) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 1135002771931168814) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022420479572934678) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 6936696432321592819738) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282175639) (lf 1008926172224684122) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 1022418282294476848) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211543) (lf 6936804525309719674918) (lf 3211543) (lf 3211543))) (node (node (lf 12819112091) (lf 963872580610506780) (lf 12819112091) (lf 12819112091)) (node (lf 516157) (lf 9372081008709192351820) (lf 516157) (lf 516157)) (node (lf 15101272225) (lf 7674485122781442850828) (lf 15101272225) (lf 15101272225)) (lf 3490133))) (node (node (node (lf 1105927) (lf 117656804573212) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 8265105209906579554348) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1022413881831981068) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7969687075554907602964) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 963872583899070522) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 837769591886659638) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 1022420479841370138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510681304) (lf 7969849208440028119066) (lf 16510681304) (lf 16510681304))) (node (node (lf 5973155865) (lf 1144037459110920199) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648939) (lf 1144016568389894202) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 1130511270958104632) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211559) (lf 8117414165925346115632) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 113255335444508) (lf 1564823) (lf 1564823)) (node (lf 401441) (lf 8486511193479468286030) (lf 401441) (lf 401441)) (node (lf 64328208785445) (lf 6493947545257412608012) (lf 64328208785445) (lf 64328208785445)) (lf 3318163))) (node (node (node (lf 1646727) (lf 837764097751072812) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 9371981911925203976236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 1130504671069667342) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15973810352) (lf 8117360107336654782484) (lf 15973810352) (lf 15973810352))) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 8412643139197063512118) (lf 12416606357) (lf 12416606357)) (node (lf 14430134423) (lf 1130507970812559392) (lf 14430134423) (lf 14430134423)) (node (lf 114852565098911132447113276) (lf 7969786161343779700768) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10404368996933625331722) (lf 927836086473162780) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4094009373) (lf 8486529196882861523002) (lf 4094009373) (lf 4094009373)) (node (lf 17114603739) (lf 1130524465366270012) (lf 17114603739) (lf 17114603739)) (node (lf 3522871) (lf 7969930291925018607676) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 1135024762163740700) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1035951066443415636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 8117288045344570212364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851))) (node (node (node (lf 9597722763) (lf 837765197128482862) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580074636) (lf 9371783754641110941742) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 1022413882368851988) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8117288050842128351254) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 123154228576340) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 9298140897932261146678) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272217) (lf 1022425978070679588) (lf 15101272217) (lf 15101272217)) (node (lf 3383707) (lf 8117423164328507850784) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 1026916379263352860) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576148527) (lf 1135019264605585484) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1022438074846249028) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 127005338443943) (lf 7895990184446622285868) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 9371972927815693402198) (lf 7047028805) (lf 7047028805)) (node (lf 1908905) (lf 7674701295563557027852) (lf 1908905) (lf 1908905)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 8043600165833586163756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 8486511200076538052698) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 8117243010447808053262) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 1008901982968873006) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 9298077843139431333934) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448525) (lf 1130512368053829652) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 7010609507207108591638) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 138547525812308) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388745191309338) (lf 1130506871703568422) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293449) (lf 7969930276531855818784) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521685) (lf 927841584031383580) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325111) (lf 9298122895628379537484) (lf 12819325111) (lf 12819325111)) (node (lf 53332555735073) (lf 1130522267014070342) (lf 53332555735073) (lf 53332555735073)) (lf 3408207))) (node (node (node (lf 1597603) (lf 95666571690012) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8043708252224643252268) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 9372081023002843512934) (lf 14698520779) (lf 14698520779)) (node (lf 1126030763894587562) (lf 7969930266636251168782) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 918828891648401540) (lf 1008906381149601846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 9371909855430677545006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1022425977131155478) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 6789194537325686030362) (lf 2023639) (lf 2023639))) (node (node (lf 7896026202252887867526) (lf 1135026961925505114) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515689) (lf 7896134307331279798330) (lf 1515689) (lf 1515689)) (node (lf 68725718605909) (lf 1130507971886301232) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195163) (lf 7674701309857208188966) (lf 3195163) (lf 3195163))) (node (node (lf 12819112079) (lf 1135009369000722460) (lf 12819112079) (lf 12819112079)) (node (lf 516145) (lf 1144027563506171982) (lf 516145) (lf 516145)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577)) (lf 3178841))) (node (node (node (lf 1171591) (lf 125353251864604) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 8412697176895033917484) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1130507969470382092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 6936696429023057936404) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 9297996782744185028662) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1022438072027676698) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 7231862355198526914592) (lf 2056315) (lf 2056315))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 9298122885732774887482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 1130524465097834552) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391789) (lf 7010609525898806263864) (lf 3391789) (lf 3391789))) (node (node (lf 6509830173) (lf 1144027563506122780) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 9371981930616901648462) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 7969687071156861091852) (lf 127558718603460) (lf 127558718603460)) (lf 3424613))) (node (node (node (lf 1253521) (lf 981879285692973100) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 9297978763947629002798) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 1022425976594284558) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 8117414150532183326740) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 1144026464464650316) (lf 14027202705) (lf 14027202705)) (node (lf 12685090965) (lf 1026920777310175286) (lf 12685090965) (lf 12685090965)) (node (lf 53332287348821) (lf 1130517866417356832) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7969822190140798730272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373275) (lf 1026915279751708700) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 2089185) (lf 1022435875420307518) (lf 2089185) (lf 2089185)) (node (lf 3309881) (lf 8117540274411494113342) (lf 3309881) (lf 3309881))) (node (node (lf 125905692598437) (lf 1144034160575987740) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 1144040757645852756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353596925313064) (lf 6789194529629104635916) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9371765739143089799212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 9371972930014716657754) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 7969714093854136991758) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 8043708253324154880046) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 1130524462681915412) (lf 14027448465) (lf 14027448465)) (node (lf 8389566565) (lf 8117423158830949711894) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 1008923973201428566) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 9298194941127789690934) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853195) (lf 1022425978204897318) (lf 14832853195) (lf 14832853195)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 1026920777309929500) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292335) (lf 9298140910026889052236) (lf 12819292335) (lf 12819292335)) (node (lf 6510288929) (lf 1130522267685158992) (lf 6510288929) (lf 6510288929)) (lf 3178833))) (node (node (node (lf 172037) (lf 102263641554972) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 9371873825534146887724) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022399588180606988) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 5903651739295679725588) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 1135007170716205110) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288719405) (lf 9298167915131978907694) (lf 3288719405) (lf 3288719405)) (node (lf 981902380672499858) (lf 1130522263792844822) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7010591495007622332442) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1026943869403299936) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 9298086856935755857978) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 1022438073504071728) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 7969930279830390702118) (lf 3490077) (lf 3490077))) (node (node (lf 12819062935) (lf 963882476215304220) (lf 12819062935) (lf 12819062935)) (node (lf 499769) (lf 9371909873022863589454) (lf 499769) (lf 499769)) (node (lf 1876195) (lf 7231790286609372577804) (lf 1876195) (lf 1876195)) (lf 3342681))) (node (node (node (lf 598041) (lf 138547391594524) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 8412724198492798189612) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 8117288049742616723476) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 1135009369739460666) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 8043699250522946633782) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 1022413883174158368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007675) (lf 7969741125347505913888) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 8486484160886587736122) (lf 1548349) (lf 1548349)) (node (lf 123160135155916) (lf 1130512370738184252) (lf 123160135155916) (lf 123160135155916)) (node (lf 3359023) (lf 8117423177522647384120) (lf 3359023) (lf 3359023))) (node (node (lf 123156108083344) (lf 126450682986524) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1135024762163740756) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 6789122472035066576908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 837765193840148526) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920480632667160590) (lf 1130524462279262222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 7969930269934786052116) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1008919575154917454) (lf 1812111379) (lf 1812111379)) (node (lf 103366442500244) (lf 8265105215404137693238) (lf 103366442500244) (lf 103366442500244)) (node (lf 12691760790363645214744) (lf 1130524463487221792) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040481) (lf 7305757417884556427296) (lf 1040481) (lf 1040481))) (node (node (lf 18143888236565) (lf 837765192095219740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 8265069198701746569292) (lf 1564735) (lf 1564735)) (node (lf 17114554575) (lf 1044959920871243838) (lf 17114554575) (lf 17114554575)) (lf 3473723)) (node (node (lf 1368103) (lf 1144037459110920220) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 8117360102938608271372) (lf 15638257865) (lf 15638257865)) (lf 3473779)))) (node (node (node (node (lf 1138823) (lf 3244417) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 8486340038001930223660) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 9298185957018279116896) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 6936768483318561112078) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098436) (lf 837769595309211702) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 963865983540953134) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1022408384944848918) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 6125039693076896153626) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1135024762902249558) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 918836584202731578) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698504347) (lf 1022435873809694758) (lf 14698504347) (lf 14698504347)) (node (lf 3326223) (lf 8117423166527531106340) (lf 3326223) (lf 3326223))) (node (node (lf 85837127663781805736280076) (lf 918836583665713180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1144019321196298414) (lf 9298185946023162839116) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305041) (lf 1044959922616074328) (lf 15101305041) (lf 15101305041)) (lf 3375445))) (node (node (node (lf 1220741) (lf 9060384796) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1026915279752036396) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1130491476795719692) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 6936669407425293664276) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 927843786880041018) (lf 11745239183) (lf 11745239183)) (node (lf 97318524526737) (lf 9371981913024715604014) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133264076869) (lf 1022407285701640218) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577798329) (lf 7969840201240773361690) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893717) (lf 1135030260460388448) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1008908577555513402) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 1022421581366280248) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244321) (lf 7674674293757002055728) (lf 3244321) (lf 3244321))) (node (node (lf 1564827) (lf 1035940071326973980) (lf 1564827) (lf 1564827)) (node (lf 3825606689) (lf 9298140911126400680014) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 5903633720499123699724) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 1187975) (lf 783720902088310828) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1130485979371716622) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 6494001592850987663380) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715087) (lf 112159112200268) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 7896134305132256542774) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 1022420480244023328) (lf 14564384919) (lf 14564384919)) (node (lf 2056379) (lf 7010555469509138186272) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 819749693805658140) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 8486511182484352008250) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295948) (lf 1130522266342981692) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522863) (lf 8117423179721670639676) (lf 3522863) (lf 3522863))) (node (node (lf 11476983971) (lf 1008923970718318620) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1135026961187029076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 7305631306099873546252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211625))) (node (node (node (lf 1006739467) (lf 1144008872278605868) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 8412553062806469427246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 1130491477332590612) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 7010483406417541988374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1144027563976278094) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 1022420480512458788) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 7305766425083811184672) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 963865983540641820) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 981896874993287244) (lf 4228309039) (lf 4228309039)) (node (lf 2089175) (lf 1130517868833275972) (lf 2089175) (lf 2089175)) (lf 3375425)) (node (node (lf 88858040197222780681601030) (lf 1144040757645852700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 9298167937122211463254) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 7674692288364302270476) (lf 15638241481) (lf 15638241481)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 139647037456389) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 8043699245025388494892) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 9372081019704308629600) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 8117414147233648443406) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 963870384875814966) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 1144009971320127534) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1130506870629826582) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 1008926172358901850) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423445192728) (lf 8486421110491804434490) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555817037) (lf 1130504673351368752) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227927) (lf 7674674288259443916838) (lf 3227927) (lf 3227927))) (node (node (lf 1319067) (lf 981886979388424220) (lf 1319067) (lf 1319067)) (node (lf 4228325425) (lf 963883575726997582) (lf 4228325425) (lf 4228325425)) (node (lf 15101206689) (lf 5682263784414951669772) (lf 15101206689) (lf 15101206689)) (lf 3359063))) (node (node (node (lf 122887) (lf 119855693643804) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 8412679162496524402732) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 1022418279878557708) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 8117261028144852451348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 981886982274367546) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 7896044233139708969014) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 1130506870898262042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510681272) (lf 8117423161029972967450) (lf 16510681272) (lf 16510681272))) (node (node (lf 10268893333) (lf 1144037459715145824) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 1130512370469748792) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227943) (lf 7674701315354766327856) (lf 3227943) (lf 3227943))) (node (node (lf 1564815) (lf 981897974504865820) (lf 1564815) (lf 1564815)) (node (lf 11806195463340117327904) (lf 9298167932724164952142) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 107598678076773038304280644) (lf 6789095450437302304780) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375457))) (node (node (node (lf 1187973) (lf 918828890909671468) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 9372080991117006307372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990906280989769868) (lf 1130506870092955662) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 130857454665904) (lf 7010591491709087449108) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 11879456909) (lf 1008918475777507404) (lf 11879456909) (lf 11879456909)) (node (lf 12685041829) (lf 9298086854736732602422) (lf 12685041829) (lf 12685041829)) (node (lf 16577650887) (lf 1022424878290599968) (lf 16577650887) (lf 16577650887)) (node (lf 16980590812) (lf 8117360113933724549152) (lf 16980590812) (lf 16980590812))) (node (node (lf 12550627475) (lf 94563637493788) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 9298185936127558189114) (lf 8389107757) (lf 8389107757)) (node (lf 1843419) (lf 1130531062436134972) (lf 1843419) (lf 1843419)) (node (lf 3178809) (lf 8117540273311982485564) (lf 3178809) (lf 3178809))) (node (node (lf 55528357437477) (lf 1144031961552699420) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1135030259721961556) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560009903114404757516) (lf 1908841) (lf 1908841)) (lf 3457387))) (node (node (node (lf 10403029131) (lf 837765197262700590) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 7600977388355065577518) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1022420479438716948) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 6936723451720333836310) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 123154362794068) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 9371927874227233570870) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905540248) (lf 1044959919126413348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 1035923578652311580) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705591) (lf 1144026463994544204) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 1044959921273897028) (lf 53332555800657) (lf 53332555800657)) (lf 3375437)) (node (node (lf 127005875314855) (lf 8043564137036567134252) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352521) (lf 9298194958719975735382) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 8117423153333391573004) (lf 909421) (lf 909421)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p29511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc2fe85fb1a3e34d41dc83bb1a46419c66c4d1f9eee19e435f85fd0bf61b4c1d983b5075e347c66a906781c641843768941128601ca7bbd04f0bea3dda827c6790d7a054435f4f7786521b4c8278c250cf21b0427e8f76a09f1b4c376904f09fa419a827c67917c70ca43604b97a09e2e5c8348be30cf21b0427e86d320ef1bb4833c6f118312f8e83b867920d21afc2fd85fd0d82413c5cb86d30c2e41f4330906701c61bb436a86d3181e1bc460c8be30a4e1654677507d8cf21afc2fd85fd20e941ee496892f00e541de33c90690d82413c5cb86ed0daa1b4c60783bb0de230645f185270b2a351a834d04f172e1b4c30b9069046e17ec2f6832920ee41c433086ed128e418461183a9057a2ad41908b0d20f307d48395077865241a42fd8237209e2e5c36986170dae41c433083210dda2d848308b0d01c60af41b8839719b941d63699070a0e71b4c36b8397041a342a838c6ed20c21bc424c8c188e0b13cc02987050f5941be1ff813b0b1a13cc836c4850f561fcc3c8506b858201ca834d04f172e1b4c33c86170cba196c35e823301ce104c0a890678dda4182832c6230c2e3ef40399063808e0aaa830c945128e01ca82fc0db00e541760de8fdd03de0c5a82dc07309323dda82cc81120af40e48184bfb82a201ca5cbc6d716be1b5460686d3184a0d3c36389f102ae2e5c28d905717f60dd43dc5057972e1b542b185508f731a6425185050f721f0c3b888130666182c37350558c7a1a647f35053890e15ea5cbc6d3184a2e5c7bbc6ef182d2e5e36a8c0d0dae2d7c4f8815712821b4c61286230c2e414c5cb852d19923ddc82a8c5320ae021482c81b71ad941661b78381209a2aca82bc6d50dae05b407a8c8f0306067c677505584e201fc330849901413dde36a8c0d0dae2d7c4f88157172e14b4664894114b202447bb8c52a0a7188430b86d70926198422f905184e20db2827c6810cf217d435f82e50b91413615c904b8c8e0a9a824c3332082142a823c4a507920f9a822d0330a32189c25684ab048e090c014504385ae0b54800438b8da6193c1c550418ee61de43dd503f8fea1e8281ec1510466039c0394fa38d9e055c2968fa2a0771de43b950398fce1f4a7f5c6131fd61dba7f2c6cf06fe3f921f2c3e50ba940de7c887faa06b1b3c1b88fe49fdf16b47f750338c3a1a1c28c503187c2173a222c5390c660244222502f82ea061c71c502d81220f4c223502b90161dda807ce6d030a3bf2801c48708f51f763d987dd201d3dd636b8f7106963dd416a82d7200540a621090278946140a812c70500a53dc636b8625049e09447b847678f7a1d9a811c4a309951bf637e8744a043191c33047fd8fbe184a37ac6f50ff9407e1258626a03b4004313501b90161ec27f4c6d705a23fa280cc4e7099510be11a82c2885710bc21580288c9716c432583e50d5e177280bc4231f810e2e1c586e887230e443745015845608942e450138b6216d410450118f621f6c807c5030ce2184a806c6fd0fb6184a805c61305161f743ff8750a0131b7430987fb10161f6a37cc6f90f71401e36b8389069940163ff87b2a00710cc2188028a00310a421280289f1f3e3c3d94ff39fe6203a7ffc5b30b6a00a23c1c7e70f053ff60af816300513fee25085250a053fe605d824b07120a9a3abc5ad0c261f7437a880d0dcd1bee37d87569fbb1b2c7ee4ff787560c127fac7531fe71fd43e84ff1847e0a2a7f7c3e10ba51e8e3e987e70f453f7611d837b055e1b9c7ee828a9fdb184c3db8feb8fce1f7a7f4c38706893f9e366823f0702055c7c5cf8b0dcd3f96163832e9fc7127c2644fe18f62202c3bf4fdf8f62202c3fd47558fce1d527eec7550fce20427edc2070c9a082a382c7e50e093f66169868d01fe0c527ebc3c107d13f5607181ce813f00d4138809e9fa71fe439a40f781f203dc3464fd185960d127e7c647013e020c12686269f9b0b2418a42058d6208127e5c59f0cc1135626884d50d193f2601b814900e53f1e0e981ec9f8b01341e3842307cd11e623c83c707cd3dbe7b78fc307da0fac23a83c108b53f0e202840708b53dbe23c8f6e9f831b5c12286269f7f108c3134fbd809608a40394fbb8daa3ecc0508fb98482137e213862689b7137c26d868c9f6f013420580729f6b09cc7d9c035013d3ec63ff87ce8e731fe439c4fad80963eb27d7c2250096074c1054fad8416004c0394fab8096089c1064fa98d923e9428383310f6219a47d3c6fd0ff61b727d2c6c90ed21dc437e86f90ff61ee428285070cce180c36e4fa3866a19d428446e18da21b827d0c41500e53e7e7cf86dd0ff61bf43b487e9065e183c33b4f9f8c02181433b832f1f3b1fb43fa876c8e933e0437346f78a7e0f4c34980910b56170c3e386f70e921e047cdcf7d0c22111a7ccc06709fd3e5e3c286130df21f827cac49f09ce13227c9c16102ca00a27c8c80b0ed13e3e37a880c888b11fc20e84449f1b1a9c3604f7d8c663df27c5cf8106653e2616582f28f2f1ec425083d30dfa1e5c25e4f878b5e171a7c2c6d5084e14627c1c40f0d793e064068f7f8ffe1daa7bec09104bd3dee38787f70f1d3de636684a10a4e140a404c80b10113dde03f80a49eeb1464345834a9ee70d7404881969ee3146425584ad005108162d8864d040a17727b7c3c707dd3db620e83e108d1) (ReplayFast.packedGroup 6 0x12c0268c21054a138c376907f1256246c4858895091a149c44488f90b4a0f8467150818cf229043604d2b8cf21d5c36086590bfa16dc840849307ba34ac5205023a046042c3d490838ff21c62695c6d30dda0ef4474890b07a634aa840c6d3148241fe37686f1127d41f668c86ed0a4e302a68cc6ed17c1153646488750cb21b540728499092a153468c8d31077a33ba811c3fb09e53ec602980931eef2a1c38047578daa1aec3ab80e5093212542a68f769a333ec4499c521126531be36a86d30af51d5e35d86590bda17f42ef859b0ead229e45386eb116522266988c6f050634623abc6290b561b543ab849b0a9a2224039814f1eef3ddc8118fb18daa3ec483ccbd30a7a2e2a7d8c6d50da614dc3758b909eef1bc481189338a56149c5bc488980b215d427f47578daa1b4c36386850cf2188c30b86d7090e3ddc024804700960c5c1528757123e1bac495475791123ec449f893311e223141c0863d0d2e108411f87569f631484375894f1166234c47c863903ea1a7c11f84210ba23ec43ee4889912a1bac444505381da045a7bbc6d50da601cc27c857a98832f045fc8a2387c2307243ac8c90bda17f42ef885d16be1b5436986c70d0a19e431186171446198443a86c118823ddc834907d00e613e40a7905320f141f6072849520f31b542a6902320eb41d483bd077172614945ef50778a3a147c5be507598122e3c2988bd69fa73f4c385506989fa419624c80729eef16ac02480470096254c4a582a5062e18d434b8891115e07d47bb85d098831b4c34286790dae0dbc620906900e6051418a9064a0d30dbc311861720e921d630b8a230cc223242fe8b5f0c4621d41b78c4120d20c94039907581b60a9c36986d720e22d9c1bd8a7aa0e30dd41b98ab8a0d31b4c36b9065a09e2d9c82bc371162531061b786d30d0a19e436b80490096254c467831b06fe22ba3adc7f50eb521d64648a230bda17f45af8c41065221d2620c6171446198424780db0932039402b88c90d7617b42fe8b5f06423104311861720ae0a94105802707d21b5436986830cf206f483248758da6188c30b80731f7a011c4a982a5064221d2833c7f50fda19da832c4e30af51cce399905d8fee1c3a82dc7f30e6d416615281bf0545415e36986d7072e310669383bd19b9288e464885d16be19e451186c106523102827c37506f22b1a7bbcff30dcd338634b863508f60f7c3738ff30b9d31062fe85ed0cf21b0467086590bbe16ac36386830c42185c7bb82bd20ca01cc7db836f053201244a584e308f618d434b8c41122d3dde2fe85ed0cf21b0467086d706423eac43a8f7716c629ec563837b20f13dde7d5887500e6038c16086d30dae0e5c1ba8cdd076a0db46a548758da61b5c1cb894b112222bc1bd88749a7b40e43b74ce199c20c8436986d716ce2ae41b98c2712a641e45894ce18da6254c5ccc2bd14830ca40394a23919217f45118b5f0da6254c6068a410d762e623d1c69d09921e8c2e74b998da61b5460a8be9183e14742a8902294832d7c46485fd0da6288c4a98c0d0d76196427e807317d2037c2ca86d30daa3054310845f204614945ce4a2391921aec32c85ed0bfa177c42e85b70b562d7c36a86211eee13f427a8a4119c230340398b990582037c15e8c110b2a117c81183dd1445338634c86c70c42185c36b8047009a233c4a5837508f618d4620c6e720b223d25ccc621148216dc2d58c0d00e60b0406f82bd0b2a117c1ee902314462e642928be4950f1fe43854a238c6a1a6436986850cf21b5c6208cd519c230dc1d1844119ba288c543905d072d310631a86990d8e0eec1d48d3d18821b9c22088110aca415c5b850239a8e0eec6774a418d0a19e448b8bff00e618d434b82c1057a29045528fdd03ea07bc57a8fe7862e06f41894f778daa3ddc3778c089eef232435d85ed0bfa177c42e85ab16be1b4c36386850cf21b5c3778b59183618d434b8f7709f205145fb8bdf09461a4c1ba86e71022203c3f387f50fa61fb42e8867703de0b1c18b8b049eef2d6449b837500e60af455782c114a61a5c31a84e51fba1b9c0f781f5101e2c143fa831706261e840898d2320462fda6afc073057a0e5a691c4f900e613fc15e83971a3f049418b4c0d829e2e5e071807291932d7c36986790c2e197432d86bd0d7e413c11980e711922e5c03989530b361bbc49b4b978cf21af436989510dde166c49a48c98cf21af436988c90dda1bc42cd893a9193039c33c86bf0466413c03986790d7a1b4c37686f10b3624fa43ac1f51a1521765af86810cf2185c5cb8f77119217d432e865b0b8e1afc2e4823301ce00ec0398fbd10ea185c34086790bae013436986d710ba3034610c6ed129d21761af835503d6217243ac6170d0219e42eb804d0dae252c4678c0d06a207ac43a4c0d9abe341c2e68d4e91932d7c30b8d1f119208cc2fe865c96bf19e430b85fb0cb6250e20986bc91933ddc36986171192198483a8c251282250c82d4ab381ca01ca464cd1f1eee2e5c36b8ab316be0d7c1aa8a151192231c8354b5f8da6185c376907120ee251c830865b01c617b435d8cd91aae0ea46a581bd0ac6159464f8bfd07da131c6a74ab39eee1b5436986170dae30946068b5f1282250c03982c1057a039c52c8ab30cb60d4431e85ed18421a5c7f389f09a3f3ddc5cb86d30cf2)) (q (ReplayFast.packedGroup 6 0x18d420f852b201101463478629006e00e42d586c70d0a0f4c29e85bf0f8e1fd440086dd069e0bca027c54d16be232430b866110ba21d43ab84e1023e16dc33c85fd1136339c378804f0746335435d80511481013e37886790bfa226c36986d719ba013c35d805100e6050c1928c950f220e5c0208c5904fe031c0598f7b0901014605f80df01b2120461b8c590f1e01dc01f87f70e1e02ba027c6791136337437886d30dae1b0466a871b00e6357c05f80df01b20bdc61b8c5900ee00fc05787130e1e1fcc3fb87630f1e120c028804f063d1c6e37886ed0daa1b4c27e8c0b1a32149c2a88cee89c3217446488750a9a1d5c30b86610d1e2d7c38d83bb09c11f3631a85ce8e37047c33c8b5f119217f430b854d0cc2217443a87570bda1c6c36047918da61b5c14c83968903120c24083ff07e60fe421b8d871af60f041eb471b8de20ed41d48b990da61b5c38d80d900e63f241618129064a0e5c8398d691a963594641804307fe09b4068802f090633e43c882130e071fcc38180528e37290436986d700ce22243e6871b1ac9222603386d30dae1c6c63047cd81be02fc01f87cd1ad2311c1ff807709063dec05747cd80ce1b4c36b871b8642357a270c5ed0bfa1b5c35d84e100e60b041da836d1a6913866a185910da6019c27c814509fa052c68c84e105861a141da8d350e1709b417844e19a86164436a86d30d8e1a1433c86d70dda0ed41d48bf9183a2d6c6058d3909461a7429382951f3e0c5c1638b0686171f1c3fa880082b3050c039411f88ca2d7c46486170a9a198442e88750eae1c2c0ac85ed1fae35dc33c85fd1136339c1f684c307d2009c36986850dae13843d58d1500861f343608d8f0276163c1fd84f10f4e1fdc38d830b1abe047c0a48cad20a63222185c2f70616046c65647cd8bfa1aec27a8d228f570a5410444e199ce0ea46b2415996be119446485ed10ba21d42a687570e160fb430b86610bfa19e40ac80d900e613e45f1415996be217446488750a9a185c33087570e1617f423285ed07da0fa401080250f9a03442c884c30cf2226c36a86d30dae134c27085630dda24f45ad8c0b114606dc3d58caf198a04b40ab81590392222408b47ab81a21b541ff813b09e21eac3f987370f220724242854302ae10dc2a98cc891471b5436b816d0381226e60688ab0d811f3633c87cd09a61b023e6c4c30daa1b5c35d88ab19d6162c1ff84e1192a010409884f10f4e1fdc38d811701e205b465a470b90ba232443a854d0eae185c33085ed0bfa2d7c33c87cd008a228c36088ab0e160fcc233889b19d631642c580d900e63f240dd812918ee2e5c64a4c218f4e23663fb871a913719e4360870b08ce22ac36986d701a2420416080df01b223641f0889b06da317a385c8ab008a363c67383f50276163c38580731f92050c6448cad172f131c27887a70fee1c6c829470b82760fd42db80bf0582037c06c8c4f18d200b403b8b9703921cd439b87f90fe61c2c3d5809509e610dc1e983dd1aed2e5e36b818906da354a46cc5b707e6119c6358c591856162c09d84f10f561fcc3c88485086e10f41ee8c64914717b42fe86bb181a236427c807301b2228c5cb84670776316246ccc0d11b2350c5cbc3bb19cd236660684650daa1b4c23388d918b203642bd88ed89fa01ca46cc4650da6164446c86ed1881236627e807301b20eec45147cd90ba232443a854d0eae185c33085fd16be1f3435d8c0d1a7e0eec671489fa0721eda3e6c54d1b06217446488750eae185c33085fd0b6e2d7c34186790d82361c2c583ff1156338c068813b0f9a130c27184f102861eac03987f301be1e446258485087a10dc1ee8d728f9b361c5af88c90bfa185c2a6866110ba21d43ab86790d8222ac671813b1b0603441ff858b08ca18a42f685df0daa1b4c36b8c6f0b52146c3e684f10f561fcc39b87910392121437683b5075210745f88b4902ae3ea23e6c6d30dae1f3444d889e915705345cb489f9a9e361c34786290b561b5436386dd05ce200c3fd8c870fce202c3e487b10b7e12ec8148bd491371bb41aa8b648f9b361c6c1868f0c5216ac36386370d3a40c43e6880b0f8a1fec2df889b0dba362c23286d50da615ec2cc83b519c5226e1e786d30c42146c21d84b708b61bb45bf47578c2e1a3c31485ed0bbe16ac36986c70d0619e43108049008e013423d8757069e226c35d84e31156308431b889f07c2360c6c3869d20621f3440587c50ff616fc36e83cf0a3610ec25b845b11b1229e31b869f20621f3c18087eb8ffe1fac33b489f8dda246a44dc621008e185c026847b0096012436a86d30d0a19e436083171136227c6568c571952119c453489f8c42011c30b804d08f6227c455c6d3114f1bb447c489f913e012c02388a305fe34542338c5a9147350c2338c5c913f01340258d3f05fe344244dc4e51166228c455889b0c6a229c27a889f09460f843d147578c42011c30b804d08f6012c02486850cf21d5c18b88ed1aa634d462f8d071a9e327c17f8d5788ce226a476c3550da61b5c47647578da61b5c35d875706aa23b637688d28eaf1a0c024804d0cf2138c31080470c2e11ec6a98d5718be353c64f8467098e23b22a6c85d10ea23245af854d0ead34ae0e48889a0b61c7a3abc7570cb217b42fe8d2b0cf21b5436986830c46185c8408049008e) (ReplayFast.packedGroup 6 0x22b41c488cd0ed61db43fa87ed0ed2202c3e28351058e1b3c08685ed12921a7c01d8051128218b42ef8037009e1aec35b87d08ea7168c7ea44b3807601444a081df0e3221cc3168647021a00e402784b308ee22b43a98787119a08f41a883710ed63b143b4880b077a1d1412d4787806e00d401c82cb05e21adc42787d31ca23b140c18de28ea700ec0288941021a177c0ef871910e612cc23b88ad0c5a16ac1c488cd0ed61da440587c50b821a4c482474986da0bd2259c1df0e3221cc323810d0bda25242ef803b00a22504030805f006e00e40318065009e11dc4568fad0d3e1e1c330874905e20b1433f82cb0d821f4c46686cf0ed61da43b6877310161fd43bc87c50f7e1fb440a84b30ea60eec1de8f34896711dc456869f0c5a00d401d84b30b7a3b6412c8dd48967139423e85ab0b7e19dc2cd89350b2612cc4824753872a1d4a3a4c87308ee22b434f85df0d761adc3e987db05461ba41258951119a1b2c31a87488fb71a7c439862d006e0e2446686cf06a20b1c3b587690eda202c3fa87c50fda1f4648285ab0d2616fc33b849d096a12c434682d91cc91e1e08685ed129200ec028894103be1c644398477115a1a7c31686470b5600dc01c804f0fa20bc433f82cb0fa62334367876b0ee61de440a87870dd21d4e3a989508f0f1c6443988ad0c8e1e1a3e8c05f00c6018403284771f5a22b44a486b70fa21f4e1b783790dd225423e8c8ad0d3e18b42d587870dd2254436586350fa223343a4c7490ed51f46165824b069a1e860da82aa8f0f0a441c483950c4e23344a8841b0d9e08f43b586351fd51dae11e835120691d8e36587538c6a1b9a38cc03500721c3e15c824104ed0f462e88d3d065d077e08685ed1292223c31c85df007601444a085ab009e0f4423b88ad0d3e07d42e887cf0fa21ffc3fa876b0ea61c3c0ef88730cf30abc33c470f911e017c01a803900c60ab4161828b047208fc13d83651199178e30d86608bc31d543b7454d9f3a19da23bc0370072047e164811e87a30dec3b186a312a1077e01b8035007209dc13e8239048a0d3c46686cf206a0cbc45682c5023f0c84178410d80c2017c2a686150cf6196c35e810d0b4e073a086c54d0b62252401d80511282207401b8035005600e40ef8cff199630e463c8cfb0bc6178406481330306014c38087f90e32047c08641df8a9a19ec35f86150cb619742d88949007601444a0881d00c2017c01b803500c601941e8827f057221cc0ef83211f5a11dc3c3870f0b7231546788c910306213a08fc54d0cf61af430a865b007601444a0806100ca0f4c4728493023e13fc2bb89508e1f16c401b80350056015400a803b00ca312466f8c851afe343403b81330bc217340298d710dfe0fa43fb84650e1e02c223bc4770b7233c463883a9053235ba23bccdf18c60ea414c8d6087a31f4c48285b11292018c02a801304121e8440e83d108ed1f4e02f806304aa0b0a3d0c5e30426346a1e8c787006e00d401587d307a20f4c2dc8c5519e2324409981830f411f4e01b8035005600ec6248cdf190a35fc03b8133030617847d847c99eee014a23bc5b11292017c007805508ee0f4c2dc88e518e2121c05e447780c601542d880130412017c007803b18c635fc68680bd0b9a11dc6b847c785260a641a647a180a63ddc04b47918c8a123432d478f8c8e092c1c282aa8f1b017c03182c28f0f00d401d80c3018237542dc8dde8ec70dbc1bd89510eaf190c374471b806a00e432e861b04ed175e32085d68a9b00ec0288941009e15344a886a30c861af437484e50b5601540098015007200ec03180650ae615dc2bc83950726249448a88f307ce223c10388ad094618fc2ea894907c207d43d18f0f0b723cb233cc23b051515362a688f30c8a196c246811e8ba71a9c2dbc4f50d79153637789350c761b2c01d8051128216ac2db86410c8e2524447869706f61b9c408880f0fce1fd43e987a10ba61af427a854d0e35174e3548679115a07d42e945b78dde24d431d86cb0cb611f424988e5083a16dc23487890f1a1fd43e187a110261c6c35e86950d521b9c1bc88ac8e37139427a8915120a1b1e34c8fe28b6f0f7c33c86bd0baa13d42db46798d4a1a9c2dbc9490a9b0f8448a40518b5e0142240c7d10fea1e2208fc6ef126901462fa85c6809f1b5c30b86210c461b1c36986d510ba23242ef85ed009e00ec01c8035090225444a486970c6a153423e865904ee014424384610a36047a2a6c6d7119a1b544928035007616ac363862108ba2394315841f120a1a4c25083d30a4a16fc3e2880b0f621f6c3f485090c260cb433b4481809e00d401d88c90bbe217436a86d30d8e188436b848108ba1bb434786290b5624a446888e7121214ac1aa83d30dba0c2c2df448190ba013c01a80391192188c32c827700a2124c37686d30de224ea08fc5ab124a2544466894910e623cc11e86970c6a18b421087dd0ffe1e1c3e7880d08da174437380a9051207bc152888e80a317b42d586d50da61b1c36b84810c5601444928951119a2524439841f047a18d430987df0fce1edc7fd890480a318ac2ef85ab0daa1b4c36386d70d1e014408f44e18fce1f22240c5ab11ce238c45a88e510be236c31a823d0c521a3c1ac86eb11ba123446a811f0842149c7d39010823f22e443088d71212240c47d8359047a))) (q (q (ReplayFast.packedGroup 6 0x1b3c19743378d9e0cda198c6cf06610cd636783348dbb1b2436e46e78d961b9a283c6cd0a0d142e366850a8a071b3428145058d9a1412284c6cd0a1117062d585c08b8716ac2e1488d8b662232086c6d302191d5e36987568baf16c42eb404f8da2013a62ec04d208d316e120904c98b3012c7ed409f81be027a62bc5af2029313e0268fd6989719447fc4c478dae3f4223cc04d08f131061128fc6987301fc7da42078096081a104c04b0411082e025820a841f012c10743eb809a0faa1f7c04d07dd0fa602683e887cf01341f343ed809a0fb2374c6d30dd10836025820c83db00e40f6434d8dae0d3228cc6d50a31029601a80a4814300d405041db8b6a076a1e6c5b30799044601b8110817b011c05e45dd8b621772093c049024d028e01a80a2814f00d405345c98b5e17222edc5b10bb517662d885d88bab16c42ea43d780760f5a1eac03b07a90f6e01d83da87b300ec1ec43dd80760f721a2c6d706890d1e36b834686931b5c1a4434b8dae0d2a2e5c5af0b951b8e36886e28dbf1b4436f49158d922452479c6c911e530ae36a903297ff012c8094be387d616cc1e4868c973336dc71581771ce52e5e346810512a12d7e30f8251049e1a34253c4a7095200a2520ca411de2162c7794a418b22163c7ae49518c3e25420efc1370066077a4a8c61d011a3ffa4a4c9491dc20ee476a494987760ef4799494188e2165c24d49358482036c07082a51f5e09da492c67b0d79248e023804b0549245636686cf16a1244e2fa86bc91e71b343658c1487cb1a9c32285b10bda0f92476c2c10f41233634b869917fd171e7c185c691970eec1de8de702e23a9a456c8830b51228e6ff8e6d03063bf2447c14f039d2236204840f0799220e27d88ec8fbb1f744dc8b7d0a522e3a43dc16f0306372243ac14502861b02191c6a90bfa0c8c35f485d9ba639240c88efc8fdb067c2d4431b8092012c18d47dd8fba14fc2968bd68fbb274429289e48f63191424386608f43191424786608ed31aa4192811d06291d3e32285fb0916196a37ec85910ae0df442d44738b5a18e434f847287a321c442c885710b616b431c869f03ea08fc1e8447383ea1742235c6fd0ed10efe2d887dc821b1a8c3ab4055821a1bb408680550e3211ac027847708e61b2401d805111a2251443b88b106aa18a4347876b0ed2202c3fd86dd0de2146c49d83bf11ce14f448444738d461d3a235c055021a013c1c586ed0496233432386c900760144030805f006e00e40318065128a11dc16582f10c521a3c42983890f4219ec35286a70d6e189c7d6894d1232196c20d82ab08fa242405484730a8223dc36e863707c2200c3c3846a8f43092c165834d02aa214c23b868f0c521b24030805f00c601940b389290a5e1b743fd880b0f621fb42d88fad0f411fb6313868d08361274284438b8d460e2a3a7c3950ead1d2e3f3874a877f00d401d849308c50156086803b00a2013c3a783bf0cf616c423b80550eae1bb43f6405580c6018402f806506de0e5c2bb81ab036e06f42b9856700aa1bc483d4055911e015403190130b621b2401b8035005600e401d868f10ba21d443d887d111a220c44288ad110d21d6364887503ea232c49889231146244a3efc4211ef10efe3a7867b0b62043402784770dda1f7c1df48e582ee32ca466c34f1111217663d8c3b1a1a33cc6668c9719721bc42dc812d03060eec07881df1a36340c35d8d16877f21740e183be8e9f0434027874e9193191432e4889806e00e47c4474f8dda1d3c02a8063002611dc10387dd007601443f686a30eae0dbc2bb85670af215cc364888f1112222c43d887d111a221444188870d1e22b6163869f094614847cf48a3858e128c29086a11f3d2226444888f86c20d5441648898d921bc446188ef121e2474421823f094610840ab904890eb1bc445247ed80aa018c0098207007200ec4588893128a25341cb88d106ee16ac31c869f03ea3c947868355047e16e481a8d3d0ba11d3e02a8063002611dc10387dd10ea070c3f683bf806e00e44588893129a0ddc165863903ea0bcc178834f06ca0c7443b823b055e0a2c1df902b0e9d21d602a8063002611dc10387dd0fda2172439ce991c8605dc6e6485d80aa018c009820700be00dc01a80391162224c4a682cb03ea0bcc1b282c310ee214c1578de51cae060c764484f847e40d240ece971b9605dc72047ed8d461f7e1c687568fbb17b435285d68fb7098c31347d38c8a123433047d18bda190432e478b894614123c3c7e70f151dde1bd837510f912d62598dd102ee3a72259c16f030637020efc4bb20450436259867b0c2a1a2408685ed1292177c01d80511282018402f80370072018c032804f03be1c644398477115a3eb434f87d305e21aec48284b1119a0e2442787d10eed12c6349862d0b561b3c3b582c70ed21db440587f50f8a1fb42df8677096a12c46454777806e00d43a4cc81188a060c66d44b383be1c644398647096604342f6806100be00e40318065009e1d243c38477115a3eb43e888cd06e20d441b68f128e93077c38c8647096604342f6806100be00dc01c806300ca013c23b8fad0f0e1f443a4887308ee22b4466876b0ed2202c3bb835106e2070c01a831d077e09641b68df48fa3092c16582ab03360d323c3c1df0e3200dc01c83890e92077c38c887308ee) (ReplayFast.packedGroup 6 0x31c611682c292ff406c37e497181ce0b0a4aac5e90c82196a3f1c7af0fc51a5668a897112ea1a541e783d300a225f234ac6e11a2a25c434a863306d6255234ac6df0a8e25e428d89751a2a25c420f84a1211e140c63b87b70df21394270881318e21a5435186a50d52260c4bf896d0c6a0de43734c71a11e244c35e8c7112f91f2e27087b68f0b1e143e543dd88220f72847d08f12fa1a4c4ba508fa11e25ec84889810dc21b7c2fa85c905ca165436250938bea172417486c4a1231a444ba508fa11e1bc44c0508f8dc20d3c36f851b0dde260c334866706ce0dac4b78955047a04341b7832f0ee21be42bc897318f215cc4bc508d85921a32845c23d12a94226358868ca10f074c10350858cfe0bb27c4c2cb1f120bb40a48110a1031aa41908fcca0b7052c27f477d8bfa015403940ff8d6a1a3207ec12701fe03f4346400d801a001423380af07c61df438b46ffa0b61bfa83dc61908b941ce2288626a0df0b54127834aa0d3051c088505b91b2045204bc183012d414e3298626a09b0dec1b983771591250e20a89428017045400581f6a09305340e7504788160fb2822c61908bd40ce06e888e9fb70b247ed50318c4a09d218cc44d0c4d0c4618c867f062140ae080807f067e05b2814d0390fc517162e283d8a04f040434650238b4213fa80cc109000a024a80ac0f50221404e03f80a0a0230f043e185eb07b13ea603b80af012a2a1c3884ee382123ea408b40b180ee02c276bcee307723b5a804c0f102ba045c38f87289ff71a2433d83169ff3020407080a09fbb08bc0f64fdb8d520c4a7ebc0bb072d3f46509835f16b11e4e03d80ae89731ef43c9410b8972042a7e7c7070f7a179a7e3c4a3093e2f627ddc10500511f0e20287c283c307440f04fb584de07b214cc29901b20b0a7d8c03b006a11721a4c24506910e1616883849f5b03740534fa9a1061c727d3c63d0dcd3e8e1b386e08ef71dec2c94f9f8c761a643734f9d86c633163488cc48b8718ac2e14385870a092c1a64f8b883e111a277d02509dd1cb680d872c89df1eb42774f778d461af2787c6a91e1d1dee3bd87be9edf0c847894f6d85a21a32326c4e50c993d7603381109e6702442234f2d8c220cda792c66f0dcd3c4e16482ee87231ab432783909e1f0c843604f0d85920c841764ed9848209e2764c241054d3b1612086269d4f128428245c387a6170a0f5c1eb05e53a5e210863f08dd39ce19f868c9ccb10ac3134d7386b6055c6b94e5796be0d2a306c60d0a0539462ef84729c83055c3dc4de78c620d8c12d4de58c5e33526f1c2cb0695377e0f585c89b9707d41454db78b5a1a7c8334d8f85960d1a632c63f18c9362e12883489b0f1c0c3894d83893e40626bdd0410a0d35de16383309ae73e941984d6f81ba11726b4c2290419359616582ee9abf0d446a9c23d0665353e12283449a970b2c3464d43848a311a69fc0811f6534d60f182748bb71a942ed43d5878a0f52326c5df0d79176e2f585d50bb6193462b8d35040d34f606d82a69a6b074c2e44d2387820f9a68cc62b09ce1a4c24f853107a612f422187830f3534562a586de8be713ec2f986bc9a2308ac10345f7869e1b822e3c5f70b8d341e12582aa99f30f4c63b4ceb8d7e105c3604c87883a321a3a1c7070e8607da673c2a7055209241054ce3899240fc3da4c6f8c5631ba63bc52518ee1bf2670c1eb05d9337640690050df933567ef86dc998b18c436e4caf91b21bfa3e6c69d1022203c81c903f0f9a13242ef8cad89ca1b1228fc51f083e1f62654c5bf097a1e743e54c9f8a9e1b7a64ac5490dbd1fbe23f87ee99171e1c3db4c89894614ac20f8502990f1b2411f835b2011320e2508c798842140a63bc4bd0f321ed2638c5df0b7d31be1e985be98d718a436e4c69847e0cda3c4c789207e1322632c23b0f5d1f0e1e083ea8dfb107c3e143d18dfa0f42453c5ad114d25063658ce0926b1b5482248ab8d9e412243dc6c91f3d0ade15b89348f4716b43d1480b892e41a23ffc41f1f451ee636787b88ffb00d47e747f9806a3eea2e3c5af0b8d1fde068906e8feb1a7481847f38c7a3f723f8c04d1edd1bde31986f68fdf18dc7b647e9889625021c8c6d307211f9e0c3887a8f8f1b5c3e344b3830a12ca3f2c04120a51f362d687cc8f57012c3d547e1846622aa3c5c6cb0f151f6636690268f871b347fd43338d9e0cca2dfc5ab0b7d042601781088b9f16b42e741e180620782049c02d012502560168094812f00b404b41198082046208bc041022d046e020811a822b010408a40ad807e02b2058c03f016102be01f80ae816b00fc05a40b3807e02ca0fcc04303f107de02181f683f7010c0fd410b805e042a1f1c04507c517462d685d08e8f1ffc3a3479f90161f823bdc80b0f3d1d063f287408e2b1f9438a47798fca1dea39fc7f30e7d1c7e3f9871e8ebb1de43ae474d8ef21d32398c7790e611e963e187a48f3b1f0c3ce47858f861e12397c7c30e5d1ebe3f387fc8f331fd43cc47758eea1eba3cac7750f291df63ba877c8f7b1ef43ec47438f7a1d0a393c7f90e4d1cee3fb873a8cef1fc433b47e38fde19da3f0c7e90ced184e3f186128e131f8430940538e12014a383c70700a51c0638080528dff1bfc0294c5f870218f43658157047e3e2a3b9c7730ef2205437347b3901a1ffc3d9850a865f)) (q (ReplayFast.packedGroup 6 0x2d7e36b8b5e97c701345f151318dae44c2695c0f11a550b4e5ff82d2801b031c00650918a1a42426b9c52f1ae533e63498cf8a3170b1c8c5411982620462559c0491565447e063911ea23304c488c50b7806a42da7d4c0c11f51404620890108be71a942f951578852455a890c59b2241078610981e0a20705c48814fdb86423f6a3fac6370fe902c606080b09f3b15047ce4fb5845a3ed23f2c12b0fc91eae11387aa92df42744b7511d80fa4472843c225210d021e06c8086a163101485850ed81aa43b28c6c40f19c9348e2028d22989f10146274c41807231028c5c23d06fe0cba8b1c2cf22c53b6615c8ed8a313055c28351858c861ab635683930dd10e461c8918522222f7a8c2c3910c522f6c6efc5f51bbd0e4651a862d17b618c45ef863316f2180c36f86e1192a146c5e989cd23122f748c28be12316114c7c385df06ce2cdc0ab918d15360e445728d7b0ed546364e6834f146a18b45ed85af0c622f7c36886030c0a055c1b983330ede1dc481c86f908e61424572849d0d5a42328c5ca350c5a2f6c8c28be10c86461e2fa865aa30b28d43198b790c622f7c36f89cd192a2f4c370834f0a3646148c38b36a31317a44aa84531f0d461e3188fa317bd4616301860506ea055c6bd8332a307410419a51819f1e1b9a5fdc23317f545fe0a4912aa2fb17241ec517b81c2029a8bcc40708ea0fb208cc4c701e204628bbc04102621c0a8bacf8703d945ce038806b0c8e0b0a8b8c65108f5042e077813702f6042a8b7c0df22a145b607281cea2d7038422b9012a2cb169c8b2516980360f628a4c14b2292044213ac61b04e9459e29089e1139614cc4f2516581ca223a7d0c2351f41022604580890c4d458e1668028a2c319147df452b8c5e107c2958442956705045594d4b8dae352a8afc64f072a1ba28aec41d08850aa633e86c085430aa430d82a09757159c2bb8baaa2b7051c088901501f214628a8c07f1f6514868a8851d0a4614844e8515993c22f4c2a08c08a2af026c123808ca2ab45544e6853d136545562a1854116f1454e0cf8518a2a345444f6852713994546297852917bd409e81287ad09e11c8e18f87230229040e0819026812b01dc04a514f80da01a40e74095818202528a6c2690c4d452e18c80a0a2930064008814b082601ca7e9cfd30129451e2048072a23f01ec88f50f981c243e2844c5110aa10b4e011820704120b4c8444f7b9ef6120a39ac7350391451620883d8a287102c1f551418a22155289fc0dd014144f606e8fb2a277103c27f4d2b825a34ac08b4767846e01ca391c7670e4544e62fa865ca26f10241f3430d80fa03540504307861a0c1c346513584623eda899c0f5222944c616584d4a25f004400c8072a25b003c00b8072a25703dc088512985b61a3280cca872031449e1e183d6a24b1a9c35283eaa24702040418626a243104c0a284d709fd171620885c4a23f119c057511d81aa3eca88dc03501ba01ca83cc393072a081a83ad11b20ea41e4299853716ed446e49990748fbb1f7488d911d0a8214f44d8511da236272c2a18b76a23714bc293852b13590a4e149829d0c4d44662638116a22f03bc0845115829604427ccc06b1f31021e043829301793e860738fa0a22701ec05644b38966367c0b98daaa2230dac3705107a20e06240b98c30a21f09d413d80df014144368868d21076e34ca04bc0c9012d44361d683b11a39442e0428ffea16f43bc85b51098092012c7fd4d93825603b408a43f9a1ea35fc1fc8d92a20f32f40b88c42a20b187c344827921720bba881c0c9220301e404950ff827e03cc08850fd828e073a87dc1a9055543e622b80a0a1ef00cc0188cfaa1eb10041fe8d74a1e743cc0c2817318e543ce63f816f19791c3638187010e1a40668419018a1e300bc0198c84a1d743ac621818318fd43ae0c290eaa1df005c02b80a0a1db01f405e50eb831230b2867c409219d43a666f816f1985439e0b781df81de077a872cc8109763582276c117184213b27e9cfd30391438e2ca86c0a1c310346724d419a8234ec21e8c3ea1bf007405050dd8b72337a86dc12d022d436633d86870b6216cc2718d8d88ea0fa23decd8d0f7932a631583d3195143468688cdea1af337c25d8ce8a1ab128c28250d385821982868c5911ae933962d785b307b11ef6672858b19d11c1e3de8706a19f16c42d984d307d536362c785911b192096412882700e5433615f82370cb9432e0db86e8a17300dc85c50c98cf61a242d885b5062a0c5c1c78208a18f431c62881831919431e0c3818b185934be6768d45076e34ba862ccdb077634da861c1f51a1143062fd865aa17f19ec4a1416182ca05847ff50bda17a334c1dc8ccea17b0eec1de8d1ca1770ae432e50b981ea42de03f8ffea16b1eec81d8330a167108428350b187820f6239ac73521060422857c229041542b606f8fb29e330a2478c50ab85aa093c1a250a98bba34442ea50a781be039c22e4d6f81ca35ba852c6570c4d428e071888ea14306dc1a55099a132260a4b8c3bf0fa2427c1138970a13f19042f6865aa13b42644c1909b871a043284cd09b213137963548314991332242958de4a1371a544c0c6ed13014266377897aa12f124c32d47f58b5a1fd284ac68b0a1a14547b8834c9dcb3b6c77c839f1dc9424628a8f749edb1aa463bc6d71ed9) (ReplayFast.packedGroup 6 0x2fbc29489dca53727e42948c14a5330244517515d87a6457294bc06709353e5e20e8f96a2bb11fc8ae4ee381da3b8a94ac23f065d4a4e8888962a5230d4c1aa89f8a51f44444b5528da2222932945c2b9072d49ee1a9927aa513090c10343c187820f5a796cf7f200a3cb287dc1ab21f542ee32390baa50f191c32e52858c8a11ea914c641245117a632085e91f0e114c32f4e658c8a3992276c13109d93cb6796850aa3fb18bc8fe52838b5618ac367863d047e1eba940d281032a06346e952819dfa06246ff4cdd99ba1b9a91bd23724a949fe81d88150ee21be425186e70c12142a93ec647054949ee0ab8d769e6718cc79951ab8a5a46aa93cd1930edd4976322925ca3ef14a48fb52758c7a49d293bc241054949d631d8a92a4e7124c33145d98c821762938c5ad205211ca3cec5ab07a61e72937ce49031a3982936c13f024d49ae12282c2a163108c8585037865e40dc36e52538c82494a7c4c2cb05e603d47c452698092011c0e052678d161462866c35723151d6e117827521990c160fa876d0eb60c12932c4a1093e2faa931c4150176126a930c06924bf02dc673460d90021fec833901b0c194976243865aa4a315041ad91f8a37308fc92851938d9e08f420e91b88e1318b43844089811205b289fc07f227d42c63228487242e42c422d444981220f4c31684e10f061d2c6378449237a177c23e9192a4b7419c3da8502a4b302a415552579f221f1292ac63b0dcd494e2f4865ca4a318fc20e900ca3f710848fd524f8dba180c8ce446d88fa11b28ecc5ad23b107960f282f0a49b059c8d8524b9fa226841aa89eca49345ec8d38660a48f26cc1e989e8a48b0de41ba8ac2a4870b7c3464ecb83ea3b2a6e5c23b055e372a920c53f13d948fe4048744a47b0de41bd8a64a47748ec1af835d13d9395e3578e56a01716b431c81f5201548ee529836112c907960f481e504113f461b0835316b105ae0b58fd0a337090415c919aa3e3059c3ff47eb8d9e3dfc3f546b1985647c428c45d78d62175a91cc1570a521ee290bc487242e4702919c63d24653ee636a86471f7148de7c78c78a46b0dec53a501d80961b5c3238385049608040af831b203948ce31d8a90a03f191c80f52318c8e3b12917c37506e62ac2916d1730cc505ae1aa835114a505a60b581691ffd48ae0ab88aa8fd7183c3f552298bd2197a8f8c4ab095a47c431351c1890e47025d5c57917550f261e483e6a44f121c912c42308b9488e1e98b54a39702248e544cb831e36e2089c11309951d363a687baa4430d4c1a88964a43f14746414f979f2e45722e5c03b0072172a67cc4a119f11cd60b78734a43b109c22f521b8b5a18dc21087ae9a3f1acc68f52198d061a1c8b0431b8cf60b441c3900702c60c6c0af8ffea42f447423d521584760abc8de51f9858e1a448fc5213a2c61a327fac6910d92127c7fa460f8c1e19cc19751f9893e47e2908d0ff2101483e35483210d854836165834c9e7347ac79c520b8a4e3a9a8cec52723394826293854113cd481e0bb8ddca40b43946b3520387f6409a900c2cb0ffd175635285d4a3ff19fc36151fd883a1eba643c62f0c7e321a8fdc63f0f5d47e6350887aa3ef055c8e245dd809601342ee47418c4a09da393c1f70e821c820adc72702b5471625091c4a3d747ac7a151f583a60822399c73303913f4e03c80c902e23f4a8f9c39f076e3bf239ac0ef02661cd27fac5ad1fe947c61268249005147be36782c70ed61a842a651ed82ae47a23d2c7a50ee147ae1d08edea3d30dcc11f8332a3cf40e43fa45bf8c5a16fa8f2c353047a46f41a980911abe0e940cb51e386e235da8f0c6410cbd3e2e3c28f8aa3bf0d4c1b9823f239d1e7625e86778f3a19da8eec5ad0c6e1eba8e7c157239e476e8208332894b129434651d98c6e40327c5c5251f15475e8028f7f0a1247563088332a3a701fc0b651d187b2118a8e7c1572359473600e8110a397040c0b651c9a30646b28e3c4a102ae471c8d64ff58d3a419a2e8c28b1fea17428c7c2cd231d471e36787b50f76419c81d860f066d46b629291aca38b1084284518f8486463a8e1c35306a225a28e0c42308bd0ec61d883991df946fe06f82c2a37b0244319825c9d5301b403382c28147037c0514e599cb23aa40bb8de8a377399c6fd81831de946e631987aea36f08cc16151b5831e064477a43c3878610d28d9c149202946c612282cb06ca0d2a6a1c3651a8546be210850a889f113c31351ad894246aa6f9ceb11dd205c46f951ab883e14228d4d1230141443e887807f04f5469e06f80a69cbb186422d4e43881e0f62451ce5d1c86061c4515195871246528d2c5eb0b91228e721817b1d312176451885d030e062c6d64e439c6605d47214e5d9dbe39740b78eaca3472c4c1bb8ab8a34303848a8519f8a7e14a45c8519d894214228cdc279061a3b227e6c2ef21fe3f321e5c3cb095d0cfe345833f0a31315e62b820aa33301b4114811105e1401e16883870699312e15c8c4a8fff092c8034613883e184c3d7903b0f6e1ffa397c76f0ee21d2c397825d077a065a8cbc07f014934d61218d34957b2af41ba837115d52af659e8379157946561258c46a3270ab433145c18c521a3c2e05191807200dc179518f83c6076a832c49720c91df62fd877c9caf1b5c72b49418b5a2502391c12f0e45)))) (q (q (q (ReplayFast.packedGroup 6 0x1df267acd1d19ea096461f52e18c2a198295dd2bb0cf61afc01c91090cf618542d785b50bf617f496590d30cc201cc43a8314a5774b8c95d92e0a5c719ec36052e18cf61afc969c65921794aee01c8413221219ec34480e5029e01cc11292baa1bb30740e389f6a0d716bc2da8039045a41ac0f644d98b6216cc26c83ea99e733cc2dc8d0c8243442433d868905720afc1388bff02420c4a7fdc68905d91eae30a865c862b19ec34485b10b6a0c543d58ffa9957437466541218cf6187c344827719560ae415f831725a604840dc89509957187c13b82b9057e2ffa617cc2f195610f465252df98fa12ec69452b98b6216cc95c52d38cf61a242d885b504124b4a886d10d19ae334c1d58ccea5bb16bc2da826d25b708b40f652bb8626068c18b510399be312466180c90266440a885c0fb221511b6323846ca50f16bc2d98cf10d76451486b4f6ba50e16442c78f6aa50f3c2c2c58f08a2cf0af494351478c361972803c25102c6401a82fc0e3236d400e209905e9e63101c0394e95a57614848b3853517ad3a4637686ef17bd1d1e3a387509c531a5c91b486b8dde21aa496c9450dde24b2469c691061523061c388bb824a420245bc5fb0bfa01ca44bc645009a011c2119002840b225c469820500b201742bb84fe912f081437788c4840b165410288bb0dbe233c2a0882e90ff192435585dc840b08142b288b6840b16542cd804d0096139474885670ac6157c46988bd11821a642518c79246e1ed481f84c907c20a3471484671e620c0c1448897040a21fa714c047075238a2748c04d008e01247488e9508ce381a89ac64508e2196a2eac5ed0ba911b615c8c5b0cc202a42364ff782a213fa7f8c03922693fae02691468ebb18fc16383710d4207d47f787cf0faa3dfc37d875d109e3fdc7f845318a623faa6a9c3571aa549660f79258a5b310843ec889f1fdd0a2e31c828aa4ff1a6493f52d78c1646f296ac63106c61b72969c313035e0c5a645c421255e322c2374f2d830637d2182c639047e0c1219bc4a324fe3cb419b880d25a3182c37351af894646ba967c40707d50c1614583b906093fbe34e8feea4271b5430e84332425475634f83048ec71a5c3b1467186ea1a64251835302ae142c93f91d48cd71dbc3b546698ce21994335867310f50d661ac8631047a1dc4402852f02ae1b7433483348e1316ac367823d0e111786072904885170df442781f50bc20a2a966d087040e08a417652cb846207b2964c2d5049e0d32963d123013d141e20f8506a017109480f472d84760abc80545078a5a141c3968f729fdf18dc7f74ce18cca1b720f5c36523620b2c0f591b319c14b1603f802898d318f41bd86e6894b1b54252466d8cea19b41c0877318d14b0e94889a906c22d9a960c039006e0bc295fc23d239d4af6321865aa57714ec8b34757871a1d5a95cc40b07d1360e2d58d828f0b18ac63785310f0946e636791b8a507124c213854508b547ee13290aca3cf46c40db8d42a303196c32e80e7093545762ef925c9c5338442ce8e28a07b02447c54f3382ce3e12159c2b320493c9629885351371382e2708c6e9b0718b46324d19883a4a0a3c2c78522b9321e15c929e96cb3cf470f82831e452d762cc851896af08fc8fd47df8fbe149c66a4b4f86c21b72383c2750cc1170e365863b083a1ebc3b788111e4a0cba221c41f0a4a128431583d30d9616ac2e186fd19f21edc3da84e10f061ebc3cc8c6f088e110c31a84c1043e100406681370e0d153636582c70a9a3f925a2c1551f0914f62a18c86861714f4637830b0db92ce68f387b6965b191c26f4b1fa3021e2a562c5f50cc5285e23f841d1a31269632186a30ac11c1e38385e48b871bf43e585c28ecf10241f5473f8d4e1b0a2b0c5f52272244c2e3865b207a1afa28ec4150ecd0a361468b570e7e2ce428e8b4f1a2a1b7c58f851b083e1bf44d287b70f0615848888f33142d29e617286c48ac30f3c1e9805116b91476146855f16ad0a361468b4f0dde15cc5b2428d8ac22d1428e828d09ce2ce228ec51d16710a3695c8561168a128c4d28b390c8646142bc86a3021a2b14596915f06de06fc0d586a1255e29e43db87b5203618fc0e38755207e1efc2c98d83099211f4233865b0cc2383c35d82ad1c160bfc1464b639f32180a39fcb630e7e1bc45ab497f8a5e4aba39fc6ed0ace2d922b0d2bb16ae13d4353856112262d722b0c56116724aec5ab873f1a2a444458f89a5142e1b7c20e862b07a614fc0488547088e2d3c4bf877ea57715dc95cc6ef16c91cfe2ba8b2c8ac3158439f8b568ac32d8c2b086ed16c91cfe3788b62851f02ec23d41d7844e075c147820680171c7c39f800aa56f01dc05652b584e245ba7c5cc6f07a63e2a959c423090e116a958c0a5232e09441a550438ffe1a24821901ea55f128c63c52ad80de073a955d01b0a0d4aa60ab85232165440e3e49102a54f0d4c1a8896aa54b107c3d7475b857e1d6a80fc6d7203d4a8e368908ca42b0d7490a51b5830646d28e1c3552385137e36a84de801b0fcc00645c38d26170a18dc61f063531be3498c6e8dff010c37f4feb8c564572182c2c7060a213a7bcc23f1fd6213a50fd111143d180e209849a8c031284293860d0dba180430190670f6a3de2845c23f21154a86249845f08c641142129145212d4a7e2498660a53b) (ReplayFast.packedGroup 6 0x196a2dec151008a19ec30a85b50b66196c32e86e1128608cc073912f225a01545a780288b77011433d86150cb6197407389430b76444437082e709e6324467886bd046601140a892f318aa060c42a885317f516ee02286150cba08cc33d865b1286039c6bf85af0b6a205c85d81ed19fe207c0a886f320c2254c43c85bd0b7641fc1af909711d20c2c485481f808a249240bc0450b6204842da86150cba08cc1058d1b0cf6196c4a180e71afe17847e48c910de6365c25d82b3153d1bce02286150cba19ec32d894301ce01545fd45e19166253c0fa889489e741242d38924898b435c63a44b182be058c7ff43d78d263fea0d9d2df1a5902e622e8554808b17842be86bb0b6204842da82370416177c02286590172048433d86150c3a1a1c2d785b10092011c026881f1166251c4a7847b09c623e448d83e1185236046878c671b0a329c1ff81f3018e13148bb88a7102e1a3c37940b9808a19642fd85e10d7616c409085b5046e082c33d80b91a2e344c0d9889b199a0f5c17383b51a090f5e2be85af0b6631ec8a28d0d0976439c3fb8cb9076a10f468292b5187506ce689861d007600d47d888e71a1a10f461d40b9896202e427986bb0bbe04842d785b107ae22c44a2894d199606cc02a43d7817216d42d88121046e082c7fe40b989e601142fd86bb046e177c33d85af0b66224c44d9145153e0f5c1d49205037a02e48df8b9689e7011432c85fb046e048430a861f0d123f2417382bd21a61b845888a69140a2ae41a2835f14fa0dc46a444b1808a048430f868904fe12c407184f305ce2c441a2904d19b60ed46a44b118c3e1a24850839689e7011435d84b101c6037c02f85b10242177c2d785b3228a0acc1eb83a9240a06f45cb44b18b62048413f80450bf608dc33d8fc9058644443be805510ea053405c82b397ce07d457540b98d76177c2d785b307ae451405c82b287af4a1c63a40b987520ed41eb8d67017235521ebd0e509762e5c1388c7e8567337c6bc83a9076a43946a680b984e22e5a022c5fb0bc215f435d85b1024216d411b820b0c2a16bc2d98661253e1f4c24c83d7257202e42588fc9008a13cc58881f5161a22c457582b315a92c462d785b30bf6178430a929f07ae08dc33084990b6204842da820b0d761f4c95c80b90962308c4a68be705662e6a279c5af0b6617ec2f08615253e0f5c11b8661093216c409085b504161aec3e992b9017212c455a889315122a7c159c8b707a6053469482b1877a337a022d0f11a2e34046868d0f18f60fec022813709762a7c27982b105661eb2258c1210b620124459894f112a43640fa891b1a2e325c2638d0e817316bc2fd85e10c2a08dc33084990c3e248c7e486bb0bbe04842d880b920ca1df483088b1129a1c6443b81b392123e8c34f84b111a102e62d985fb0bc2185434382370cc2126430f89231f9216c409085b504160a8c152867b0d12018443a81b301723eea2f0c5b1024216d411b820b0bc22c4449d893f1ffb036c19488b681b7185430f82bd01b60a92588c5e10d7616c409085b5046e082c7fe86150c3e0a8c32c8b109ffb17842d881210b6a08dc10586150c3e3ff432c81bf05493ff635d87bd25c2333e0719048969f41fc4a94b11a1f61ef255bcccf0b1e34b23e7c1210c3e1a242da85b3112629a444a837114fa3ff41a645e196221f3c44a8a9f1562224c2d88ab70b5e2ad42f085b3228a1aec8619143154e139c6bc8d8507a60f845448b4f15292c462f085b30b5e451435d81210b622c3458388b311622c4457590c322862bdc2738d791b0a0f4c1f08ad515c22d3e2fd848725f21ef23e7c5e10b6616bc8a286bb0b6204842da82370416177c1cb87cf169e07d43788fa3184d430e35d81ab0f7a10540de90d8969f06ac86447cf8b5e16c460e8c1917c211cc0fa86931f461f3c6868d17183e27bc37a84b70c522d3a2f0c5b1024216d411b820b0bc230745588b0706ee430a2f0c3290d76048411b85df0b5e4bdc2f087bd082a196497d8b0d116622c457580730f421254570878515a94bee1bb8d25077a336a2f0c61525f6178433052fb8652417c07191110efa1bc44a952f786521aec4498a9f112a4bdc3de85fb25f308dc33d889b25c14bde44a88930b5e2ad411b85df1f42105403987a1092a2a543c28a88a193345c2c78ccc824316d42d7812122220c8c0f6868921920c8418a92f5a1fe0bc2979c0df18fb44b47d948e5862623941de8d291a5a31f42c790e6a193048430a86610dbe165c86452f190ee21e445b50c98c2a198486480e525e1432686492f1864242f218dc31b18e7060c0b88c72a1c318548708ce50822196a977c6150cb54bb62d785b525b5432682481cf028201b486452eb989210fc6ba52e981be4b82973c61f0d1242e41a592c29aa3310c6a6843d1aa14aee1aa835f14352e5e33d86870d121a040df81b7172d3fee314830a91a718b4469412186420482665c71910ed036e06d8660997703943304313986a333c12c8cca82430c4c09090bc996f08ac10448e5996e32ec12c8c3082434aec0908ffa8637239463a41218d120c6c95d92c102410c6e1b6868925820c6a189c5b10b6a4b9c18a8313044e082415c92e906da06641c252e9a5763fea189d2e7062a19ec34481a306254b9e884867b25ce053c36052e78c2a198432e92e581ca)) (q (ReplayFast.packedGroup 6 0x187c023804b0555011612d80db06ee011406d836f0f9d011606d836f0242185430f85b1008a3ebc15182b925d9011606d836f0242185430f804505720c2a022c121008a0d4449d87aa808b011434482f105da0acc06d836f0c2a187c15182ab008e205c27942b384b6036c7d1837101b60e8c12d80db06de011409086150c3e0ddc1d483a714fa334c68e893b0556340c0d083031935096e1eb812104b629a415d82b289e71f1c1b642b3824213cc58983d701b60dbc30a861f1276096c53482ab01b222c445980450cf61bc41598b0689e7036c1b786150c3e04841eb893b04b629a415580450d12444450792ed0db20ea466982f1132a44740a384f3187d1b661d180da89e702447ea8d1515a90f5e06d836f0242185430f825b14d20c2e15183510cb9096e09088b11166036c1b7861f0d124134258834c81b7011433d861504b60c2c85e80db09e61b0465d888e81b7048406d8b130242036c022825b061642f433d86150de22c1c48d866084b7048406d834f0dc2096c589430b8242036c45888b3008a19ec1858d330776335c35f85fd0bf6226a185c0db02420c2c589812101b613cc58383d70cb208d445888b30b5e2c34022867b0d8217ec8c68c0d21a21b6456a83d315d51b66022867b0d820f5c11a85fb231a196496e868911a6052c17844f38dbe0f5c2ef81210b5e036c5869111141e18b42a38d1515fe2b54575903d13290f5e022867b0d7d0c2e022867b0d7e04842d780db161a1a3c31488b11166011433d861d0b66177c11a86f1160e1b044418aeb228a429c1858ad484b70d844ca41a78c2a4b9433040db8db2069c27980db07ae13cc36c867b008a1afc2fd823500aa036c12d8121112a0e5c44d90c487af0ae41b640db89e6096c06d83d715721bc455843d780aa207a06dc4f30db2048449d81a7069e096c022867b0b5e16cc35f86c10cb208d42fd84fd228a234c1eb8ab501b64182469c61d214e1174896809e87af19ec02286bf0bbe234c55c8a8907ae2a7a469c0450cf61b0427e86bf046a177c02a81211276036c15c888325e2254c48588d311d124ee2d885b5044e082a40fc81f0096185430f838920c6207a48dc5a70d81207e25886890ffd1b6630f86150db2416409083510f55205e01b85b50b66021407a80288db316bc30a85b50db2205c965865c902f096c36c85b10b6a048410780450d120bc440b881f0772349468081a305fe326240fc0452179205e5028893112a011467a90bd028e037445b87aa8db31b641b281a68db3048402283971a6e0ee469244f38db2069c1b39111008a048433d86890b5e16d435f8ceb0d8217f4965835105e2052c88a912f01b60e5c27946d9834e011433d8d370d7e0d9c09083972222011433d86890b5e16d4965835105e2036c67586c10bfa17860a5912f222913ce33d86df0d820ee41dd8d2519b60eb60a7875286a316c42da82f98456082a0d3c1a71a920be464e80451a66068c1dd8cd685f3011469981210d1216c417f8d051f5e0bb2159c8830d81069e09085b1008a1a241768faf04b6185430f85af0b6a069c02d8047112a07b415c82a4834f011434482ef04b6187c159834b034e1b641aa92bb25ce3b6453e41a78d12187c12d82b3069604842d8804505da3ebc30a835114fa2d9c88892ed221a0a940d382a285670acc17c8351a54e444494842f9808a1a2496082f9096229f217cc0450d124b0417780f51ffe021409085b105da3ebc30a861f054a0aac976911107122d9a159c0450d120bbc85c836106be260c76c896a84b704842d885b504fe083c1d683971a1207d4279825b1a920d541a88c272222297212dc5b10b6a048413f820f075a0e5c68481f5008a34dc279823f0b5e308c17f8ca105f21a241a792950ede1d2c1598c2722222974157862d04b6077497a42b38b6204842da827f041e0eb41cb8d0903ea0acc27943ad875a46c41d688170d12187c1a592dd103e07d42d8812104fe17840228ea906ce0bc448d82ff0b622534022867b0c3a1afc360877d0cb2463406f80d9214e25445cd80f3185d246e2d881f5024209fc2f080450cf6187435f86c10efa19648c680df214e35045cd481f8d12187c1d6827f069a16c42da8121041e011468181ab077633321d6c5b10b6a048413f820f008a207c6818d090676067468283ad1999207e13f81210b6217840fa894d0961205e13f81210b62205c2f081f5129a12c4022861f0d120d3440f8d1d05fe32640d190bc903f16c40fa82af2362297240bc5b10b6a048413f820f1a0216c42da812104fe083c02283b91a050ace2d8894d0b5e308c4a7823f058e16d42d9868f0c5240dc28d82b31f2630aa159c1210b62304c29382b289e70a340fa8a7c8807163c6bc404589e6339427980450cf63e0a1fec3fd080635e2379c5b10b6a42ba2dec5b10b660fac2b483e88b7716ec4e989f90a6627ba2ddc5bb17c2150460f45bb8a7614d45f444f38b7a16ec02281210cf618542d785b10b6a196c32e89430466039c96e820b102e1b7c279881f02a216848308cf3195643742e686f31fd624ec0e38852902f011433d88170d79229e1f48d70902f16c409085b5008a185432e8233041616f496e865b01ce19ec4a185bb0b5e0544897912d20c201547ff8cf31fd6253c2e686f39ae216e467e45bd903e011430a85bd0b36) (ReplayFast.packedGroup 6 0x2ce8898c62812f025c04a8d29016634340d58d610502185430f82a3029a187434381cf0b3235f422d91530fba1a540bd81911986404c6244097812a34a40598d0d01621ce40698a8701ba035c6248c63012e01dc0498177033e330a04bc5af0b6a095412c8fdd19f502560588739016634340698143150e00bc04b8c630232312403b813d19be05340e481d1012a024c97582551afa4bb482f8cfb04fe084c7ea81a30b464adc6528d7922ee1c4a0e8c177033a330a0e4c13d19be038c0a6809718c60464624807701621ce40598d0d01a62a1c30a861f0556417c12a80930322073c2cc8d7c827b025c6318119189201dc0588739016634340698043028635d4543802f02660d440c18cfb012a084c38187370e2602bc23f81c88233025c631823301621ce40598d0d01a6010c0a1802f0c2a187c2d785b51f6a037c67d8213023209c495a82c3198609fc155807b027a337c09987030e2602b209ec14d039e3eb41c48d1506d904662da85af1f6a041c075c68905e5025e0588739016634340699083008e04f408c8cdf0266025c01a807d1ffe03ac2798d4d030a042204bc02f01663434058873901a604f467d82130286010c08c8cdf02662a1c30e8c4908ba074412a91112206025c97591411af9074667d821301b208cc161829904fe35843a1810d06f2011209ec047046602c454385af0b6a00e40f68fb505ca09546248d4d031e4064880812b1986442c6524119846602c439c80b31a1a034c0a18cfb0426046414c8d61005e066c0d08cc3194a03bc09583030dfd046608c8d0c81a735d42d785b501a6031c0668d2918c631247da86d90233078467d40b3828635d41148bff0166034c0638d29052e318a059c0b30de60c3c652812b06123584090802f204a1c840fb83fc816708a45ff827f0b5e16d408c87210e2a04f4694829718c64adc0598c4908ca119c7da8d7119f64ae410f8d7e827b1bcc1848d61043633ec17283991a9902c638e80b1023304f437940b1820e00bc686804301623294095811903a21c040fc8d75019a085c62441f98162329407681f90e3a104c20381fb1af1085e34485af0b6a034c0638d2918c63ed427982f283f302c4652871d01da19ec34486810b6207e46bc90d917c607ee88c8d7083f334340588ca50256046438e81d10fae19ec34486810b621aec6bf87e509862f8c6b885cd0bc907462d885b307e2050c0d786bb1afe0fdc6c68d70835f0fc433d86890d0216c46bc83f521b20c2a0a1c3f91ae902c639d8d61016231243a988d281631c4439d8d61042e06bc69482b507e20194058814300923434021873d005e16bc2da8fb519f6074410981f9116e35fc2e68d710812101c6bc8d75026e07ec38047538e22085c06092b6856b02c41198143009201cc0d181b9006a337c6318c4911d24ada058c5b10b6601ac06c80e701be318c6ba8c490162119423388a6835f1cec6b081af019e1d7a0d7cd0d042a085c39d8d6100861d64083802f0ea606bc3b28700835f0ab40a1804907e213646bf82370d7601cc0d181af007200d447282b48ecb04cc3afc1a319bd1d4e02f806900d60ab49708ab30561085e39d8d611a1a085c694828311a50fe61ff83f90d7635e239dc21707fb0e9c69442178642343402187d7005e085c6ba81fb07fa35e409b83ff02321c021fed0cf0d7635c46bf83f90b9a08642f24217828608cc33d86591286039c492912f09ae049a0fdc0d1018e337c0d08c628233084c10a821919f634a46bf92dd0cb204620fbc2330b6216d4105813d861e0bdc6c98ca48243010c0208d0d061e329208cc1071aea1ea46a68689076a337c0a680e305e646447f881190d7635c46bc858b09e2131c0d28ca4823316d42d7822f03da185408c8d7f0cb2434c6ba8ff1123504661fe90f507ee039c7f58d708007000c08c82f705fe32940d181a11ac204846314119863a19ec08c86be826b1bbc0224119846a19ec08c806f00c2016444d4119863a185430e81190cb2011c02691091aea318c23d8d571ae10466071867b0d821df43a986de8007085c02185af0b6a04d401b894f0f8e04f41dd8cdf01c6051c0fd87cf063e32943af876511b21cec0fb800303a2409467d822d1f6a31240608c63008e205c8018073198635e420381191ae107ee09a813f00921f1c09e8037042e038c3e7831f1f421d7c6bf873b03ee07ec0e885cd19f635c41168f30827b04a409c813d19be35e42ce8fd48e87010c67d90f703a21d0a3e3c94f026a00dc10b80430c3a187c2d785b505fe0bec6528d61009203cc7ff87c7037206bc0468cdf18c6330c7da813911d2444c87b8d868f9f35d418e86890b5e16d43e780cd018e31246318fb509e60bb24a7c31d0cf61afc18e867b0d8219646ba83f3219e35c248dc3f31ae123a606188d38372318a09ac1350776337a26cc3f107fa0fdc26c8d70826b0c7445987c7026922ce34492dd05dd04d66428135042e33ec0e881f70e761d7c18f47cf9aea085c021831f0ebe1d9439d81f7000607448128cfb07f20fcc01c822d1f6e35c23e3c2ff05f632940d18d6083c309540f047ab84e6447236cc07d215913ce03e809e8807330c899840287af04cc0844351a5ba4bb46a682550312024a185cbe31ae10ace155893b054d096e1bc8a60824316c42da827f0512083c68640db8c2a))) (q (q (ReplayFast.packedGroup 6 0x68708000812f025c5d8852f177d025e29d8523176d01de03b8b710a5e2db203bc52d0a862eda03ac599039d014e02480fb01a5000e63a8ced032230d2000c003190a01dc66180f500a600046be80750c3a16742cd8cdf08b6042485b809680ef01dc631805300ea15f42ce859b219e337c6ba8d7101860fcc88f84671ef5025e624807718c6014c0008d7d00ea166c8678d7525d635c42338fa880ef014c0008d7d00ea15f40018c85008e205c6618077037632942ce8cdf025a025c62492eb1fa5025e03b80010c3a116c186407780a6166c03a4053800235f40018c85012e007407a8cc300a605fc0c08c491a9a0b9c04f807680a735e40018c8521fe329402980b3012e03d4661801d00ea02c42cf8cde8167130c2638142816301d42be8d2b017e032462484930141025e00086870006321487f8053035e32946bc8d7d00ea15f430e90690222337c03790d9027a35c4263809719861464078817513aa13b42928527135e345494e40979af200040018c8521fe3294029811100de436409e8d71098e052469d809720d2337c0d78131008235f403a857d0346042463188390186409a029c00100a616a403a40538002187422d8d7d000632148ad86df0fb9000603a80010b32337a000c075000632142d885b300a6330c8998d7900020fc41ff83f51aea35c424683e8800301d400085971ae900060018c8500a6330c89980ed08fa000c64281a318c6030c6bc8615036232940588003190a068c63180b30f4e03bc46c8001022d03be01f85b10b6a1e9c3d6905d11b2409408d811704220bdc002820b015a07c4686405381da01d42cb85951aea35e41ff80d100a602ce6bc8d7507fe01d42be8003190a185427890ff194a02c6185865a80a702c43d3905d0eea000c642810b05d233ec87b80530422084c10d8d0d1a522ffc14b827f016503b600180ef190901e633d8687009201342714075800632142d885b303a2140407681f70a22330c03a8cdf028e01e42b881a9034a0fbc6318ca51ae201ec078815d0e521cac38f87152232447c6bc8d75082613fa03cc56d03a101d60e8856d0006321403a8ca5062a03cc09f8f0f024d01d618a8d79027607440fb8511198603b4280856d061e16f46b884c713ae40242c6807500f235d487c8c48861f42fc1f883151af207440fb8511198616c42d98d750b1a0c3c2b883ef08310c560e88003190a052c2b684ff0826185486041f79afa0c5466f8589000632140e886870c3a146407680370b6a16cc4228f9281db074430e868701da35f428c810922a6337a084c003190a06340c58d4d18924ad41738d29076e34ea076c0ed03a2000c642867b0a22330c0849115043e337c0b98d4d05ce1b02084c1d10a22330c0768003190a007487c8c4902e2087c66f40ed800632140fb8cdf028e04240e883510a22330c0018c8503ee337c0a38c4902fa35347ea8d2905ce03b21a8c1f719be0c560e8861d0d0e454a0fbc1d10006321430e868703ee35f428c845b031603d485b8c4883ef07440018c850a22330c0b981f71a990c3e09d80f1061613c461090da861716c42d984c3098e450c6b841f988ae155a0e8c1f90006321433d86150dd206ac66f81d103ee1b820e8c55103a214846be42b581e63ffa111c93320ed087e0a3916c842f47347d941f9843e153c111821f0006321433d86150c3a1a1c2ba8217257217f42fd81f90cc2429c2f084e30d8201247e441f983f212548a44217842e1542111c21f0c2a18742d885b30af6153c3d8925d244e121c8a1847b09e606a46a683b519bd087e0e88d7d0dbe14820fcc0370b6216cc248848708ae15ec1f481f921b2012407981b112a1085e33d86bf03f70b9c37041f98cf61a1c2bd81bb09c507460e88d7d0aa207ec66f81f90dc107ee88881fb12c6000c6428147043e31240e785af0b6a01a407181ed1a52096467d41fb83a235f40fd821719be153c00182231909085e88881c3042e312486882b188ae45ea10bc003190a05c420141fba222000c6428a45042e31240488b8b0446337c0c481fa844718740a38d6f039d085e8888003190a085c66f821f81ba3ecc00e9068842f247c0018c852172330c0b981fb9a9a07e60018c8503ef0b9c05841d1839207448ac41e18a7214ec5c741d19d2a072628d86de8347011c40b41439ae204f62d885b3259d048651e8091170504660a3810981ba073a077c12d21fe3292069c5b50b6600d4962407781da34a2001c00301a6337a001c0771a7603bc0018d0d1276069418a40ef9a5201dc076c3b91a75024e03c80cb0125034e03b80b1877634ea04bc223044235fc32c8d28812b07d4413407780ee34a4158819f012d01de04b80770162025c04a8183030e31248b58d7c80ef025c08386890b5e16d403b8c491f6a4ad41794077812e01dc058c19f19bd01de06980b1150e03bc63180770126095404a80e704664bb467d82c304fe19646bf821f0216420c0178133021203b465284d90e061c4c95b40ef812e02c4841819b19be04cc08480ed035a3292069c0970192030466f819b18c5025e0588cc3012e31240bb80ef012a420c0848137025635e48908ca4812f330c06980968217010c09086f31a19034e04a80e10162420c82485a70b4a35e40858d7c812f330c07780b12106337c87483d6812b025469480970561) (ReplayFast.packedGroup 6 0xa141418f2a84a7386c70a82811c4907160e28c1f0a7227e20e2c5370a8627ba0acc021004a05b2032c2cf05e5018e098811680c3003c0398bfb046a1afa02fc00f01ce3e845fd86be80ab17d42e4403ba4f641048d54039801e01240ac40378d22149c66a919c806b190424885ef0cb500ae11d8357237a11ac427400f801e015200ac62508b9004e2518508802300442c5858f1c95004673785911c99003e370801300c6018402f81cf038a0dac3c68367006a0044007887d1186216c41681c7055e0fe46e6816d0122118445a401388ee00ac0e28013002a0194201854d0bbe1b3c031806100be073c0e28013001e0d9c1b582530f1a0d3c01586d1006e00d401c803b00ca1b7c08686430cc206dc2bb87e90c4e13fc4728859058e0f422a6c1c506d61e341fe802a88870dc48ea4439830605bc6de44038c921aac85485790aee0f9a145c23f05150fe601b803510e500ae015890900560fe212bc5311fc2487a031c6d10056071400780151a2a018c2d586df0a36151c21c8443008a224c4738257125218ac36685b90f2223dc21a863f0a9a11f47cb823904764294201454da13e15322dcc0631a2a00ac22188e70c561b7c2a3892910a610e4030805f0bbe3e2c048911125e11536015894d038a224c47b854d0dfa1a9c35487b7123222c481c85a783ea3fba2a6c5950dfa1af43db85df1c15110e36f81c50c86165c33091110f1910e601585671211018e2e5802b00c6018402f80650ace4182201c02b0cba1c6c321887687fb190c32e43058b2e198212bc02b11ce0f4c484402b80aa095c0159111060900ae015825700aa071436f83fd10ae21ac4b8863d0a8e21c443088670d2e33721fed11100a900ae12b80550b961b940e2803504aa1e34182802b1116211c1578438860b07143c680550dde00d401d86df12e2146c18288dd12621184913869711fa247420188ee860b146c02a8d150b4e1f4c46b88e3094238a446a402b80aa0714030805f00c60194370834f00560c1415788250dee2202182c1c504aa1e3401a803900763c442a68de08057015436f825700560c1212bc055038a0ff43bb402b838a0154377802b055e095c40d88870a8e22042218884860b071412a878d00aa1b94030805f006a018c0328305104a10e60488fa308ee0e5c6f4430580aa1b841a781c504aa25c421c884b1f4611dc34b882d060a20a221cc23b0c7a015431685ab038a09543c686d10d9600d400780130076485404887451bd637a461e900d087216e420d8ded1be2194c313833904a517361c0823f245516de2948c828b4f152c2a388da8a9b0f4c04888348a27144c0b645218c821752202c5270d2218bc66a86fc8807128491b43998cfe17b420286be838b071402a430f859647c20e2c4030dde0c3c37280350076172c0e284611a2a247449686df09421c64913851b10d623bc31d842118f21be43848fa3118507162e584030dde0c3c38c86df0dc20d3c0e288e111ba217c2d586930a8e236c250847711321a6c7d1854d1169071623b86e1069e1b7c28d87190b96100c377830f0dca018402f8037006a00ec1cc8547039e210c452892d10d602441bc83d30c5636bc6ea8fa3038a1cd44618d77047a1cba1ccc6df08061bbc29085cd0732153a2a6c23d0a990e6635386e1069e1c642e5830f080616dc2ef8fa3073220842d3886710b2216c349869b06f20b1c8e34399861e100c1cc88a1124220fc45f8c6f24ae43321ccc30f080617941cc8847118e0de495f45e58c6631bc7c587c501223e44414876b1059173636f851b0e32172c1878403113a2444431890f121a1a6c1bc862b094248dc41d88eb01221e442ef8f8a8a431c642e5830f093e14844508867124216ac34991ef1f4622fa290c4030d321b7c28d87190b960c3c20f86fd0f6e1e0c290882910b222a42d1c6332059148618786fd0f7640ec3db8783083e1b841a78719080600ac1bc8cdd0c1617fc81a85210b4e2064221c6930885148636f851b0b960c3c7d1882d205a231a187c403061e172c480871910c218b42d584030d961b7c370834f0dde23f468a85cd0a8e235c41a88fb0a42168a2f0c1ef077d169e01d80510b4d17362018635120616542dec6a50bda1af22d1c8b90b4622222d3c71910dd169634d854c88c300d401d84608b470d9c45c4461884e15242304521847a184a279ce4d1bb605dc751440389b2100a276d0b50a091366351915e8983393c9038ea4891b15048fc440585b21b82201c90900aa0fe6429911110ee0d742e589450d2611dc4588fa311a21b7c3b5823d0a361dbc22488e7192a0fe449443fd86ce22221fcc4a10ed61dc437c850502ae214a1fbcdab1c8e05c471b43d78d3a139c1e0c3e11fc50e662e588a886a31a4c65443158d660b24252430f8dda2412185c04b008e189430c82aa8613151c36f42b5880a0f02109c15f05ae1ffa108cc591d92081a104c2651a7d07de34f927083e31bb44d441d19d2a14848ac41a38cf61a1c0d184e2835f1a2417841a3880e436208ac7270229057630a861f0b6216d4114820904163ef418480e71a79050e4fa89cf0a4e278a09fccc702de323208dc11b02ea05cc6ad413d80920ad208dccc7031a32f2085d29d0a82149c4ea410980b2073a077c12b1dc503b637689dc81a706ac37440b38dda2712058c49f0981)) (q (ReplayFast.packedGroup 6 0x40d43b786cb255e0b7c4b046cb938611cc4b942df88424abc4ec8d8312ed07de4af87a90f0a25720f8c2df0dc1002e16581f1134e19fc36589a10dc21bbc16c82df13521afc02a85df1346002c4cf8c950ade266c4cb87851331002e16482cb130a07c44d386cb13420e64146869f2222256437082df00aa268c31685ab0dde26a433f82d90d7e177c321810d0dbe146c41788d3059a0b3c34482c50d0a1b3439689970e4e189c4cd823909421a4c00581f70fc625bc21082910f622662396c6cd021a107c39688d48d970b2c36588d78ace26a2365c2cb03e2269c68a89970592261433f82c50d961a6c37086df13360b6416f851b0a8e1b0402a899f09ca268c250861283e30b2c0f882cb0ace1bc44d048d5872a25ba453c8a70519234e46982cb0592261433f837706f225bc8af89a891a70b2433f88d511a50936313824d0ef123561b8837322be25b2469c37105920dd44ca48d18946338c95745dd8d4a1772463c14d01ca02ba425c52724163f7c66242db881e1ae416d884b0d19230e30e861508f51c366ea82591d8d00be017870c8ca3053c27f428f8ca20a3a45fc51103810d4629f8350917327ac68a89b6916f38e474f81831b8522d677e8e6d02de3afa0ecc1d9041522c678084411bb122b67068ecd05063b6a454cf151bfa096479f48a783ea4b62452c69b0d2e1a6457948a1838202ec2bd489d9d821644751489b9c0616446ed489982ee05c4724489381b201ca33bc4e30aea4ae2115c04b045601ca058c49f0cee02c23cbc6930f2e46b243ecf8f24a921864308dd31dd6063c724486190fa0614430437f93ce267c1bf898a9117222c5ad8b0706fa2ac2445c88b14ea0e0c561488b87020dfc532488982ae42ca443c5a10c052216442858f0b223d8a442cefb0b163be2441d12d225e05b2038c07100da13fa111c63b0dce3e7c3b1869b15e502b67bf900502ae02b42828611044522061b386e290fb3cb473048779fb6310408f486b859a07b2433c86714b61bb44358a5890cf219c26c8a0290cf461450585670aee15cc5278867148d21c619086be90df1a449274333847e0e04199486b8dc21c441b38a148e2321ac523887114b621bc5278d15144228dc388896690df21ac523886f10e31a8c2b386430aee457c3568a4f1406219c505486b90d615cc52d486b8dbe151c435486f8dde296a435c6ef149d1f2e21887ca90cf09fc51f86f114b21b7c28d897114ae07d496c857914551c46294815706a60dd48d686f90e21218e0f682ec868f0b5c0af834690c339240c48dac90bf08c411b82f090b7123c15e866090b31bc460a48579e1e2c1a429c4750af51046208884b878a0f62423c2412511210e07082690c9b448c8a5460782620fd426384f0822b0d2c837868905ae1ea2056c5232311002e304860724b5001e284864d19f1001610a800b0e2602b40028007022920fe0a5913a9077128c96c83e10606133a41cc3811f4d20d620f852d0a0520b611682ec8bbb17b43e8909f0bba1afc35e841302a2017a414c1571aa51c464098771066219d438844c98f62153a1b4c6a50a4217b41ef86bd09ca132219ec3690dae1914211848724ba1ec411a82c300d60364853882508f633948b0833d09b51c4627683330cde4b42302d1db238917c62938421006e4714302918282b7056c38845d7844a47d20ffc1ff0be2175a412c423214e03643e1847a904318cc3a5878301223e6a40fc6cd2549206e21283cc903300940884031814a029c00e8f5c805b00b40188033005e39546d184591ca5205e35186c090170de491b47e189320b0433147c986f23e7a38ac1cb039a01ca19ac3830e29088e33a83348127032c10a87c90125057611181e11811003e007815c827b003c09e47df801e207a258c00f09611f5e00792f88f9f003c45b47cb801e484a3e3c00f1349158600785608f5b003c82147a9801e39923d3c00f1f251e760078e568d63003c3584791801e40723c6c00f20c91de600791628eef003c5fd4161801e05823b2c00f21291d7e0079090894f003c2534759801e2d7a3a9c00f12a11d0e00788ac8e7b003c441473b801e226a39cc00f18191cde00787e08e6b003c405472f801e3dc2395c00f12691ca60078f748857003c2154727801e400238ec00f1f6d00a6007802880e7003c039471b8c7a1bf238cc67f0d811c560fa87008e131a3c6354703801e1a1416b82d5048a3992380cfef1fe63e7a37fc20d1ad208ac36246018d92180219bc699066d1bf634c8b1e8def1b345ab46f38d221f7a36cd209253517fe32285fe8d071a0c1e841e18a460782336c63d0cd914ce2998f248d67037482446ab8b66402a340c14902961b12224c693089119261ae872e8c271a4c3ce460d85923f32305c6cd0c1917fe21192168bdf08948cc45e58d9247f22ead1f323d5172e1b8927a8b73003c20b823518191536137916e82d3003c0b48c2a8a6f3774784843d1e05147635384e28a131bf43e58c6e890342b4914447785724472235d25d0f6208d424386450846470422d80df079e000480b901f05850f8e0a583d10d4e13fa0ebc001188a10f46b140358a420efc2d8804f0fa2427c01a81d71f8a4292057c00f0a39002638a8779015e00241f144618b9e12042344403817619441c48d0687f33d8471284671ec90f460a5912a86af) (ReplayFast.packedGroup 6 0x280e2fa91690f9d0a6e14d845e8983011c2604429885202f214dc42523a10a46148829b0c4d27a636886a709f2040c030801702d91d4e35384f900bd06e6024812303721d4a4d1ceab1bda05dc72d494f9d7637f40bb8e68929b188422e4949877a253a3f2ccaf0fca045c0788e2e90b715b42a847038d121c0a2d1c53f0b450b366b482cc8f2f1b3490d45258a4a1e5a289c08b0a251e16323885a8d0703744a442b38c2a0aca099c1330f0917e633e868283cf17e40f344498a7e112202fc41300bd118631b84608d631b543584911991e2444677493382ea05c4628485f80e61de442f4537a24614da26bc4d7038108ae11582a28fc70e3c16487e3023d102620483e891631b5c739453790e63eca215cc1b0a5e301a1d9c3b3085615042978ba0887f14dc21f88b09223061c0b78cc887ef0fdc48889331c9e05cc71f4933929a0604717491187ee268c0c2893287ef0fdc723894d1ccd0fde4d18ef502de3ae20c6c3f702e6063466443f79aba05d465f42cda10e083c16682ec875f356c0b98cc683230fdc1d789111b720644717491182fe05ec6d0490d921a2444725490d921a060c0c38e0493b3060c0c38c5283cf079c2e4435786da0d5a4adc0f502d9252686f90688d970db413982f088570ecc5d28529176d0ece4de89c50a4e26fa1abc3b306ad0f1635d82e50856256a065d243078a032a2e2c6cb130d032e2e286be8183032c0604943883e00da1abc3571291247648e817102de36a2472c8e51c76250c75048e591ca250c0b88db091cb239472544638826118a21fc43f087637524dbc77905e50ad620782b5224e11ea4d2c3c5095d268e0c9894d02f63a72085c10b139125668e1895906be269a439c26b0c4d10e621c8872932f108c8b84991882e1afa300c6910c011f9e3ae8aae875f1f9c1fb81750316367a065c0cf01950d5e1da83af1da5094e1298356923308d448c8ef492cf037c030493185ce1afa129c2531262392a4aec271234d256e34682d90d7d094e12983568983036403043f787ee13021abcec31ce205bc7844253830e05d471d41e186ae094c0f08f4292a348341b6494f87520eec79a494d830e06340ba8e36928b0db44774005825e0012471d18d1269237677288e311b9246e16592b0846b246c11a8dfb02e23ae20cac181032a36e248dc173031a246a0eccfaf03b20bc2490c36106ba286221cc921087205c46d3494382de060c6e2493b84a202f249ac61d08b521ae43582ee896742ac1a384b290d721ac17a42b38c3e0aca0f0c2891e3505760f0815d0a8614bc5c543a187360e847a4493382f23a92498c17b1d4124b63bc82ee81e703cc936492980ba016427f44cb85de0bd4344914c800b0bfc002442b881e0f148be43a5874a3d3a1fbc7e71c7e05c46da439988560e641fb84cb1c5d248621c8e32923b36fc0c18e3486370c6c61a8c73185a05bc6184235831605d46e040cd846a033248dc1891b9124666ee817d1d4924466ec81911e11243e6768cd7030232ca1abc35704a524366d8818b1ce12426175827684f7187c13d49059bb205f4750490382060cec044490184ca189a47ec61f04f123ee22d80a091ef398c0b78eb491df23ec47788f71b42065472748fb91f606240c2818d1b6923ee8dd8187031636aa47bc193236a3772477cdd1236a391a475c6d3020615cc04448e988120fb2473c2670c4d23960bb8dd891c70edc1d28f4a91c33a0c7a383031e39234e4698f4b1d160bfc79348d391a63a1417d8e8091a70bf41818f1e912715e4876403f807e381a068c5910b1e3d12066c0471125032605f80c9008e01ca060c8d31c1203046e640c98192034406680c71b3103466ec80c11c19032606480d10186367246ecf3707423cfa46dcbe308f521c6354887091b307b417848d5845a08cc17848d38192030c6cd47e3862e31042f581e487670ecc4a4412b826604aa3ecc1d91f5e0bca065c0c501963662095c137025639ea3c2c12d027638b207dc0fb024d1c460ab89948c13187422e45cf9bb605f475142e385c61a3225ac297044f089c10344b39b1600a2215c399031212ca1fbc17902fa36821ccc4b507ed0016141800485bf3e6444741f792f61d744c640d38d46190c06941f1a22207c436f86e105b219fc87141f183e2002c36782c90cfe07dc4c689650dc20e6402a876b05b227ac4f4876f0eda1afc27085df139a0b146378693136636dc64a84a113c107de16f8c950cfe1b8416c86bf0bbe15cc16485cf0dc20d3c0f880550016234c16682cf0d120b14342842b065e1dac11c88230e2207dc4ad442b8ede138437789f3137631bc4e942df8cfe1b8416c86bf0bbe0e640f8800b059a0b3c16482df0e5a10ac2e7c6ef132910ae21586ef13ed10ae02a842b0dde25aa215c69f0dbe146c367823d0ed61dbc3b890390df211cc377898313e62154316921b138e10ac05d85cf0c121f642ba89de8b9f40e42d685cf103e0f7c4dd848722e11cb637789e685bf0e6400582c90cfe0b7c4c589e30aee15e48af89d5137e1d744bc42df8dc20d3c0f880550732002c36788d305920b1416f89571322263c11e862d0af20cbc4c3921b0edd0b7e370834f0016234c33f82c505be40ec197915f21150b7e33f86e105b21afc2ef86df0a360d3c0f880550732002c3ea87bb0d9e15dc2bc915f2116))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ce05a84bd1ebe3bd409d83a90dda0ef41dd8f0f1eae2fe449e89391e7a3d24583839704660ae414c82bd052a0ca48fc8e1f077e3c8c03980c3183a07cc1f88704897b41f45fb8b591812307c1ba8f0f160a0b1c25e44d783d22d6a25ec33702ae27b2241c4bd073b14bc4f740b59e1e135c1da839d1e163bf42bd81b7037a06fc1cb84651d4a39f4708827f01e201ec05a87130e2e1c7c3ca91191e0a214c78483ff018e120a26bc6db16b213461a989ec897b1bb46054463929a41ec8e540e9892a03a2220ccc919de05c4629443b9cda3afc0bb8dfe878b027424a8a4e874b2e540488a54840b17541028ee885770004220843b189908ae3218660840b17541d28f388373090485d86470455069e20b84130cc502b6207846280c315b40dc80ad034e005c02b806122223ecc27b8ce50c3a153c22e8057111e006427c8111002e3ecc02d86a70c2a15dc02282050d76197416187df02da0c6c3778844840b1afc32c84d6834f15b403081a70dbd06e636f8060834f13dc0568ce50c2a187427c86a70a9e12f450c4061815a00042d7834f040a018449b88ff125e18a41e988df112e23c437982bb123d018627b80ad09f21a9c26880610ad205a42988ce50c2a0f148c086bb034e42f2030c1d109a2081427b80ad0c3e1a2427c86a70986144c851853100c2259c67684b1069a02fc0dc8cc7196224cc695451383a21854330865d22ca1aec69744d78c2a1974269c6bb217913462ab80ad09ee339427c86a7078b18741e284bda14e01821e2c6150cba198424a877c875b36442c88cec85771bb42b58044840b02b42bb8134815b15b489880ac83d31bb45ac40ad89a6148415d86a70aea15dc25e86d107a202b4102891f11e223fc36f854f086e146c1a783ad03d102b625e857709a202b427c86a709ee018415e92a3078907a65ad8c0b03d22f0225ec2bb015a13e427b85510a62005c00c884502da027c08890a303210eb61ba84bc857744c415d432f82ae181215dc5770dde0cbc1b5856d065e1a9c36883d1015a13e427b82bb1216018415e84d6857702b419786130dbe0eb428d84f909ee0d3c28982bb057a01cc43c892b047a27a42a7885524d2225c0ab836f0c0a23e2289c32f0d4e1b441e884d78fc60f1605686df075a13e435384f709821b441cb84d7256a040c8e585130a9e195432b845d078a1afa309c6df075a1a9c36883d109f213dc10280610ea60af484f8a7d051a1f8c4d483971f56413456481c71d95164e15d82bd00e50cbe2b686ef065d14c615f836c865f14c405684f90d4e13dc1a786f1009e254c15f8a5f00c20af426a8b6715720dcc11e82c5065e291c2ba8bc8857f0afc1608072815b15dc05645318de22fa2292c3d3182d0f9630c8660832f1bb45eb40cb8d36202a056d1310ada02b205bc647016e3b22056c1970fa21b7c28d80ad01961bbc59b8bd317ba0dd41f284c917450f9634b9255101a401444489cc819702b40cb87d10dbe146c35386d107a213e41a780cb07ca153c3d888f113822ef45d88b2b1432055c31a84a106ea191c8eb8a910ea20dac3f18a291b962b6a1f2c7d10dbe146c1a7854f086e0f941ba84bd123e301c50c864715520dac1a78a450fc60abc1458af8897b128464192370f7619bc34b903b0662055c45c43e58fa21b7c28d8b4b051a128434b923706de0de445d8ac281971bbc056c1970dbe146c1a784e501962cf45f08bd90a9e274c05687b1174d02b60ab81c7255202b43dd87c12076164c8f4847d20422a7a065c1970d4e1b441e884f9019624fc5ad8c0b03d228ac5e041e993de47dc3dd836b0fc640ec52a876b160d032e0cb87d10dbe1a9c36883d109f213940f4854f0f622f1c4e38bb916621b34250836b0fc62b8416385cb0eda36dc34980cb178507a636f851b0a9e07a41b583e48897112c33043e58fa20d3c3f183e51256304c5268aff0c6e0dc43b5876f0eaa372c5108aac87cb487c3dd901b20761efc1f284bd0c8e198432e847d092a164c3e781c710a912f64c184738b9629a21f2d1e9109e1c420f4c7d10dbe146c5a989a9051a487c0e387b7203640e43df836b0fc6164c564847d0cc619842ef864708e5065e0cb8e9117d21bc45f041978ada13e427b84e511e607440cb84bd07ca1bbc0f443e5832e15d41f244bd8f620f943778a5a87cb2f243788bc0832f0db46ef81d109ee13941f28197097a27bc5ad8c0b18322e540ab8524897b216490f87b70de21e0c612853117390f963778a5714b1065e1b68ddf069e065c60f89ef16b6302c60c8157084218a401b419786da377c2a881d1069e139451b8859243e1eec80d87310f7e065c37889f8832f071c0ab8593032e11f4047829a83d3296437681e8865b488c58e41e997262d6449b8bbf0c8a0f9460d85ad0c6a1a5c1968c1700aa17d40f4865f091e01ca196c4a10d260f4c31585250c2612f4196881f0f35296e3d886ed177d29663768c0894af320c37c88130dda1f445ac8c1b06ea1d8a527d07b0cc11bde38486290dee200a523c7710df2487c42c4a3f864e01ca51bc6f116cd28863238a18819701540288a21019528ae32287a10f9e1972324c0910c661922510c6bb078a3e1a276c2c706e213b23f1c6a7024a0c8443887e32101286632e8661092a1f3a50ac5411f3a1c244334a0b8c52219a239c47314f9) (ReplayFast.packedGroup 6 0x335a0f4c80f101a40fc37a82d517ee2efc60d83e103d1026e2ab850d1f3224a42b8815f05be058419b845901350cde36a831b1f720cda04dc4570136427c474881b0ef21b1c49689b70d7609bc3314161a1fe052c08887cf003a42ec43881608d8f1b2c13881a70ea10f2e32382b90cc1085e10b883f08b20e6210bc05110d6052c8a4821708b90d7634c869717e90cde405839711162262199c0711f3220fc8a4845a83d32fdc3638bde82c302f425e415f82be27bc422816113421b5c0b384b10af61bb44f686e10dbe0d048b0854e82c306dc0d8815f03d227bc4eb815506ea058419b89e083d30b1c840898c82c3144436f84b682bf06c40db8155125205842bd864503d201145f08c0b0a523a9c3dd903b06662d6c36b815f14aa0d744258703183d07a616f81b712523e640b0857b0c8a44cc0d881e90dae12c40af915107961c0e37086df0a9e0d047df43cba11221741bc90810dda2c120afc4b102be1b5c32287031f820f2c07f913483d305842bd8645036a05640f486df0bba153c3b38423090e4a120f4c16102aa24bc41481e8925f06dc0b081b502aa316c49e892f12710cce2e5895a82c344cc7cc8929036206dc0aa82df0daa14442b881670a2e058436f894506662fe45f08b5b183e16ec961922f23f2256e8408b06928b48c43fe8944866707a47e886ed06ea2fdc5df8333155d25660e283a5232e37ea4a6cc69247e485249ed1e71fa120a6376837517ee3024529927f105124e65a58b59168229d429788b6925f1bb45fb8c0920aa2aba199c3331f3d232e1de83a90f6e1bf43a592d6916f0dec38d460393ae27bc34c84e51382180c7cf909f101e27ac81f83c0913322dc44c8dd302de36b243ec43911960ee43a9ce451b9e05dc74d43339f020cca25bc4b713d90b5650a870917b506b606f826f18f9036612782d503b5021604280d9035a1d4c05e46718d3221f433840c5858e35ca002c0c50009186630c865a92430bbc48fc67f0d7d242e33e86be91fb14bc47cc3e111a123c67598e6102ee37d246fcab106e62d6a46dcc0b02ae2d6a45dc6d50c32109c8d448b98b22389a447c13302563932444c7db05220b0a304c001079e182243cc7650a310b8e47e82e304f90ec61d88f4307363b7a3d9c58f0f6508c6118886a90b3075496d48578cfa196435e48538c8a17b446d481f8bda32da405c6a921191f8e35486c08f831adc34647bf8c36197a3dcc58b1cf11ece2c58ea0810f1b542878571010e189a3cdc5911d811e565df8b05155e0cd460d479380fe256a3a9c2970621120e2418c1e8d6337440bf8e9c838b07145ca458da2aa2e4c9208bde8b07064c937457fa29a04d6070813522f5030e0618edd1c1e3b9c73d80051d9d04d669f8318819f038480940b5826a02d42bf85831df1030e2c680cf018638622c6cedd018a383a240c645216217fc89184810fe1161e32386b088ab3ecc22a801f22e904565d28115153914963188a0a826b02d47b185871df504565e78ae9066a2f9205acf671eca163477e407b8a4a04d403d86e3016a074491d8d5a816b149409a807b0dc607446ad81150169149603d81611855135e2c78d94826b04d403d44d18d321a6c577446583163baa0f9c6a9254501ee371807a817f02fc7b5407b80f611940f944b78dda27ba0f9c1f309ae12dc0f984d102d6356403d852517f2307c52a857117821e4c691805118322f84347849f23de215a292c6ed0ae22fdc3a98bbe89a307cc26b807b0ae212dc0f984d10a4a1bb45fc8bc10f26348c7ac805118321c243fd8f9117c20f4c5ca84271f723f0c5588c5d168a47a23c9cf5b0a42288a292cf5f17ee307c1ba8f57037a06dc7448525098e109c7c28f5b1f863172292cbf717262f7c2638f5b1a463d64028852489a30d5426844b783e6135c25b81f300f61e4c37685ba84930924596479397ee307c3a98571177d1d4e52983751f3e20347bf876b1e1e2c1225bc1f309ae16ec376807b0ae21d4c0f98bf7183e2efc1ba8f9f101a3dfc4f687950f2605d47798eeb037a39d42638eef1a463bb425b8bde8f2b05540db81b523d2316c55747939d6647a46bb8aaf071e2c123a9c1f324951d461948a3e8e6725648e189208e530ca419384908c271f3c35e45698bfa0c9c3624491892a1244039451380de4a5a27bc1d5259512f61cb81c083e701ec0f9846582ce1ca20f9c1f30c250ed632f85ed1f5d090e121802883e715a4289415b8b12160477d40bf8b0a16242c08f0680f707440f983b5022a15ec2328ef506560ea41dd83bd1eae3d2479e81bd037e06dc1c491b71d12387c75c80bf01be03c43c9807b1232056a1dac3b5247607cc08ac1150af50ed60e884bd09ee07440f9857b022a3dac8bd83b50dde1bc46ee8b9d13f2024452f41158dae091438181150e3f06dc6a744f789ee07ca38bc1dd00a91c4e8b0857a8e231a643da86f9207e204c1b4876318351c1621087b324a913de235857a83e707cc27b86138ad212f22eac6ef182915a637792c289ef13dc0f985690dde2d9a2b4c1f30ad2144a2b5c5fb140515a60f984f706a61bbc4fc45138b02162477944f78de207ca25ecf5f0b1e3bd214cc5ed241d07ce05a84bd1ebe3bd409d81f317ee2d646048c1f0d32128c1ba92371eae1ee472081bf1c3e030c399879283e707cc14ac6ed16b5)) (q (ReplayFast.packedGroup 6 0x91436b835d0dda2fdc49b8c090d3212c48b08bbf065a18ec21087b70df21e1c4098c691f3e2abc1b7846c86bb41d43768bf7181222dc55786470572312c85d86610bf6126c1c480b6867b10847f692ae842f04847d18121002a15c416591f11e1e16f410b432d97ee30248d78bbe85330e1c7ed429589a20a641ae415f8dc225c419e4121802a0a540908b5b16822cdc24f86df0a3616f4146832d0a922d2c8888f0f158649140658b2b0c8a121c92e84230f62177c2fe8941104a057a196cb5b166e16f414686350dc22c748888f0f14262b0c9228091089229d43239249065a177c2fa8b5518de1f14404842a865b191c462865b22ce1b14172875100aa1d3c2068407065a2cac1f08e00889348543a38dca824311245f08121181614a41a988db17f23f1c00a8f0f09da2c1a224c121052a005436f86e10a3616f41a7835d06ea11245e68beb17ea49940ab863523ae2034373444986ea16f4370834f0dbe146c7208bd3180e49942d691111e1e291457c91ef0d26301402a85f514f1048614a801502422fe45f0849f06a61b7c2a485bd172a30742d691111e1e2954583823d23de1dac349876f1832097e3a584be82430a5464a8295002a12e45e68b8306a6444451e8121047a18cc7878aef219a1dbc3a5844904be1c5c5f944b9802a0a5425c86e10b7a3c3c9228571069e141411e85190a6e43343b7903b0e9620547cf8b6f08923df438b8bba8a6f08f45688b0315b618cc2d685c28a332de45728bdd174643342d6863524f114163678a3514122944514849f058e3e7c1f0880f0f9a36dc172869300aa219a25fc7171ef912e68888294890b0f84230442b96b649143b185bd05190cfe0ab91ae866f18d43b941b9871e0ae405b81b8852b00547e8829517ee24dc5ac8bdf093e3c3c582833f0c8e16f460d83370d26305c2fa80510d8a459c32d840d0ea10cde1638c1f06ea2fdc34c87eb101a1d8a14ac2951fa210ac3768bf917c216ec19b442b802a3c3a19fc5bd18362abc7878b050886213c18e876f0d8a40e4728433388860ee414542df83de3fba147c541166d081e24f902883e324743a94083814e3ecc09a9073089e020c22d41618cd214f2062c24b24d5026e0b088de802b139400a86a30af2026c8af810d0dc21b7c8c280c5071a0d3c28d81f10ae615e41038bab17d62d04577842102ae09366bd85ca840f041c5958b4b15860a3435088f883e70dcc455409b802a15cc2bc84e5021a46141b7838d072a031404d81f193ae27044c689a112f61d744f5409b9fa2026a062c10d077e148489b802700e241e204dc09716822cac5618b4b16b20a3435088fc812f025c5f58bf7018a2bba04bc1070136025c215852f0fce2c12083c09b0946055c28287bb207647a48f18a6481372be45548c070eba2ec200ac09b1f4600544f7809b1f32444436f80710da226841ba81f1020e15ec2a7874f24ba108c3d884870d6a214c0afc0bb0585041e04d86df002a27347cc85710a92180a04dc4b7002b041c36f81071f46026c0af8a5500e23e6408386d1008a2d6c37081f30af6153c32287b10846121c8b085370bba0b0c14787c3002907ce11e86cf008a15c42868549178207cc5ca8887083a2c1c319909f0ed630748ee876e82bf4444083c09b17f224fc0af82df09ca307c7cc807117c216ec348849f040e093452a8363198a20043cc84bf020e06441fb80a706da1eb41618ab1055e228a126c4e5040e2f8460f85bb0666127c348835b049a20043cc84bf020e06441fb8273023e0cde583837123f1081e5f08c1f0d2216ec36485510daa15c42868bc1040e4b5452a824d0667479c5ad424d8d224b5452a835b0e12377c60c4207893e011440087fb207e202c58386a11fc60f7c1f08c1d0d4a176c3468c19058a16ac3cf41e98df22014384409b81363e8c04d815f05be09347cc807103d2081c0c8814b09fe044410982c3034d081e0af809b049a07a40388f9912520b7c0538fb30f5a007c04190070666081c1fb83bf0fe217fc2bd8519067e0cdc178890b0bea07b21eec4010bce12e424241e980e23e6449482df09ca146c2a885570ae2143c28687ad24661b1c37a8399069e25c416183dd06ba1ad4331914708a64834028836f03d21b9a37ac0711f3220fc8a4845c8d8f15442b889290aae1eb4919851b1f32139422c8fb300a20084803913709a21484363836f0dce48ec0f446c79a7e483210bc6ed042d120616582f087bb0c6c6a5424da3ce026a10bc79517ed026e0af82df013615ec10b86d10dbe1d3c888854f09fe1ec42118487028a3aa414788a1219e0a4210bc09b0af6154410b804f049a470424388e30901093616f815f03a23e64053836d1231085e04d857b0aa219140af82df1f320744027874f09fe052c0c883f704e21ec48d4813f827e33b204dc15f05be1b542b889291f32026c36f8c950a1e1434443909f11d2085c05386c70c8e196c2fa83dd0f9e0f340a5831b049a03fa363c0711f320b0c0b081a70cc6198427f86b50c2a052c95183971131085e888809a82c348bc91a409b80e23e64494815f05be026c615816106da0fdc0a591490bf21f3c30c851882c30b7c0af8f99013630ac494857102c206441fb88bb24ce1b1a04dc0711f3224a40af82df0a1e155c04d836d042e0cde35d87510e5248b432d42d5a1e6) (ReplayFast.packedGroup 6 0xe047cf88110c7a072c68c91932222281c43382958bea21c20e5c80f207e1a64567836906420a545c6402b83ce0e0411f832d0396127c7209111144e0abc0158ad91e1e21c427285df0bea0d445d941e7870208fc0f3833716ea2f2c20e81570cda22aa19bc3810d3239045bb894d05bd0cb65d491cf16d5079e1c08ba103ce2e7a16fd11114650a1e5dc91df174d096e5468e41151d07fe517921516e507ce11f8b7317222e240ab84a3084207ca01dc4a1007507de8279056833306740cc8de483cf055c38d4121811e159409041618ea21b020afc37b04b504860478567011e157c090815f02c2300c5e48b67182a0cfc3dd903b0372172c589416182c2079c5a38b2f094606e45638287019502a61f085ad094631e4645833d0f6e02a411c903905be0aaa0f3c1610372413c0f38bad15ea1a6c2e58f8124a9079e827867102ae191c1a983751c8249fc6af8077190e28b20b0cbef176e2d441ba8f9f101a3dfc408903903722bf48668a4b057242ec3e8816082bf191c2af815f0dda2d4c5a48b310a5e25fc3db86f90f062014961870916c217d402890970cb60f3c591847d0a55057e2af835b0dda079c0ab81b902be2ebc57b82c70be22f420afc1570a5e0d6c32381f712fe1be47d283590b96025c0af8a0e83ef2b840ff85ca83cf1bb42af8bf103722bfc0fb8bd883730b241c7908110e21da487f85f50bf606e443b4121811e157c09081e716ce2cbc53d8b51168e128c34c837b246e0a1e2948b3a83cf0484047855f03ce2ae46018bc9182a0cfc3dd903b258647b20f3c1e702ae0a1c5d68aa5084219b41a985cc850f1a64143830b867e1be440983751f3d0a1e549835318bd079e5f78aab176e0d4c34c8839101a3dfc407903f102240e41c0823f1fca4a5457e867510e20da40b0c5df0fea3042090c08f0abe04843768a7d16a62d24598863f0a5e10844bf87b70df21e1c81c880525861c245b080511a46148414685ad07c21fd47f78e9708d2086414380ab0bca0f72090c55f06b61bb40908aa7175e2fc411f852f02ae0dcc3028bd082430d6c1858161024214bc0ab8fa523da11ca0b0c35b0d5205842978157067e3e9437c880506b21c248f68895140a2ad40f385f512261f8439e41618d5201141ad804f12562ab41b98fc717b21a442a081611722124c0a98c130d3a21ec16288711e1e0c8440585f50bf613f41e8841104ba1b2c2988a4e82430d6c0908afe86170d6c5dc8a9523da07fe0ab852f06b61dc481d86f9100e21bc5d341cb8d322db462f8a7e816316b429f849f06a60b1c34c86cf0c561a4c1e985a51b6e02c4308876d0f02478c0bb844682a707fc2f6909f0f1a1cd4192811d03961a040a941fd877e07f42f985bd09fa1cd42c990208603177c438429587c21f320b0c35b0a860582147c75d1531080624f83e10d3a200c4009039207e3fd43fa8fef0602177c65684cc810b08041518085055509763548f0f07a23dba10bcf9106e6183c8dc41f786e249420f4cf8f067d07162d586f682432f640e28aac812f2bfc5708b0d0a5e07a44bf408f811e15e4047909b002a27044eb808f1342085c4f5810d07260e540fb4015812e3e8c00a410786ee18e42244015811e15e40478097002a041c595857316962d0432181210bba0a32083c08f012e005412e857306a6461408686df072a205c28d831d020e0a54577425d8c861772090c6a30842128c35e81210bbe2ce2090c1c90a05025e04b909b011d025e7e8812116b2085c0478573230a04342bc836f072a025a090c08f0d46023c3ab808f042e04847e8810d0af20dbc1c98395012e2d045a5828f16562b0c12e889f255d0a565a08bf508862a8a12ec28d0b4e29d210bc0150b7907161be848c824315cc047c1211f46048404789ef13ae1a6400a89a106ea44444b292211e1e16f44c689eb066e462a0afc2b92271048625b808f82423e8c0e2815f17f2048410b8a5505960a5419687ff156208ec1578c1f0616120c6058c1f06c618c440187fb09c21d2c80d825d1bce4abc04781dd1782489c02a83cf18321a3c8ae85be865b057c0908217052a302c60f8a5506c605544258be0852b0b2c60f8a55008a24fc8f88be115623e744018755052a2c1c196863f0ae22f02196c3771b9619e42f08c1c852b1b5c1c387651015085e0af8c1f008a2fe409091b103d605540b38c191816120c314868f06c21b743fd901b00264abc20d8bc10c8a3f020e2c1211f46057c5ca8bf90242307c10b8a55052a302c2a984a3059607143ff8ab1242a1d2c401830b9f3a2f820e2cc1f14aa0d8c1d281c5172a05548cb895923560cec3dd8dff0e620ea47b94295983e29541b18b950c5e1b240e285711782107416591f1156208ec90a863f0e8a1d2c806880319c1085e0af893f0242005492685532362350c1b2819d00f5057e090842b08d6057c3ef8389203e0c2c3d6415f842e0a542158121065a057a235c121042e0a5421586e1065a1b5c1a0815f0fbe1c4a0afc15f0af510ae14a8217193d0d767c78762865b444414ac121002a0d7419682cb052a3c3c2de87ff0dda294c60d8b05155e07d43f9432d842e048400a81551e1e16f421586ed17ee302460d8b05094618d41bc86fd0e22146c235832c88573c3c0aa90750dda2fdc6048b0509461e2c1bc871086bb085c09091b102aa))) (q (q (ReplayFast.packedGroup 6 0x46c41b781550df9054e36c8be8812f025c2508bce812f245c91b80cb119a054c57a40138162140401d808f0a5e025c3ef82cb232a1ffc1a781630dda004c0ee870903962ff20eec52f05961ffc5d78155084207fa009c2cb0ffe058c0aa9195069e0e246a187df0a5e004c4bf86f9100a1c2432383890fbe14040e58867128e18c40fe80a91845072e32385f500a2407c84b83c2802714bc51780130df220140f940138026106c80f4097816200ec04786ed0396025c0f28a4303ba200c7ce8bd083bb18c4553823b055e1084366874b1b061e5c6f38bfd180207748d241e5839625fc37c880503ca28147ce8a9e83cb072c4bf86f9100a1edc81c80450a5e079c1b0870910ce079450785a714ba17cc35285db0792352a0f2c2cb0dae0e1c43883211e1e1aa47ed85eb07a2079204bc03b039610842978d4303d646c41c38155012e2ff41b0870903ff4aac3fd40978a5e25fc37c8805012e2ad41b08708812f25fc37c88050f6a40fc3db9039094614bc2808361012e1c2435085a706d2308a0e5d1e7145e072c0f9cf9d174d072e8f38803152a28bc11d82af0e96379c0ee81ff0eaa072c57081e9006a2f1a0f4c3770c72372a0f3c4210a5e1b3431892d503ce199c3db8c78815710841f087f51fde3a5c234821901560f720f3d2d50cca3192058c03b011e02c42af8c15176e2fbc493863b03ce1f7c125838903e6191c042901f15fa106c0f441f3982a2edc31d892717de2e3c20e864703722bf40f4c7c9102204840fe8c1083cf157c60a8bef0d322edc55581e703d22bf419a8035182107a61c38d4314961fcc0f78fda83cf305434c8aab176e2e3c4a68a4b048a350c1b291b1221e0e1c8438afd066a0efc60840b180761b5c04782cb0dda01142af8bb917e202c40f382130712350c5268bd91f3a06e432386ab006a2bfc84b84af18261f0410041e78abe2fc45dc8aad23ce2934157823b17b23e74401874b2072379c0ee89711826169c57f81cb870e484408f41c98926117a058c36117720b2c5c885430162092c1c487ff02c607240228709181e01441e1901e8393107449588030c8e07f46098637024102c65dc8b91083a18bc2a186c9155a18fc0588a4d242a08ec3a2874b201a200c33292d481632ab45c8854306c22ee4022824506ca07ac8d88fe9181e025c0b187091006138481c85a7221e304c0ee86410b823f042ef80b082430f843c3903908de49647f740a98d9a18dc054402b805620d2058d10f086a421c1e385d8810b191c16587ff232a0e24109824b0fbe407c3c8872703b60b94042403b811e1594003402b8e9a4852003c08f0ace00ac090808f000e2cc459e855f16a610842948c830f6e1e0c68a86e116460d3c01d8b6100a201541e781dd1042444450d403b8b460dac50d4007805604840478d15016200ec59388bd16662c6425085b70a52032c37c8abf10261aa40a98007051a2d0c34b856118d2191c538403b9a2a00ec34c84a3039218ec0e585b70a521edc3da92370f0e40e481f8369051a0f843fa8fef1916234423484cf0bbe0c0c14484e508fa1af432d86a90c8e29820e5c4a30d322c5c2968835246e1ed41b78abd207e044a0e4c4a30d322c5441a87b50df240fc409836918d20a34536876303720de455d40b1839202c41848b3e816302c424f855f0dc2072c5a685f500a201546918521051a0f8443882e515821f343e441cb9a2a2c6c20e86e10d320dac50885a3129a1dfc539880903721f2456041c986122cd2058c309165100ee210841f162900ae04785670242023c01d855f005634548888353016207248cf81cb02ae47dc3db87bb0e961cc481d85cb03ce47940dc8ad483cf06e450741cb9a2a1b3c9468b910c8e17740dc823d0c6610746098aff23ba19aa0e4c35317b22f4451c81570842128c0dc823d157a22aa058cbb9174e2dcc5178157037208f457082c7239100ee2af802b0076079c05881c902ae14a425091f70f7640ec1a98375066219bc91b41c9a22234543678a3b17020d4c11e8633083a191c2ee81b917da2bb48ee876f231502c631d81c90161044e787908109ca044a058c49f0d3218ec8888d1506a60dd47cf8811101e20343c39039207e3dfc30781cb083a464c43288690c8e17740dc8a49140e0f8438087f5016211bc2348fe30432031c20084e91f9d072e4068f7f143e43340e541e7a22234541ba81e7179628c45ba81571abe08f4296864883cf3e7c0f482df16ee0d4c1ba823d0c66191c2ee85c30b5a2f5201dd1111a2a191c36f86e10bba06e428d834f03ce0dd40f98ba916d62b5c0ab803a83e70dd47208a2716da2ed456c823d231602c43b7825f1765079e5cf8217174107260ab852906ea1bf2015c55f0056072454a8aad153e47dc0ab85290f6e1eec3a587312076444468a8a0523ca2a220e4c1c903ce17dc29481f30b6e1eec81d911102ae0dd46af923913f9085e1ba8e4083e70d4c1ba825a83cf2a84547835306ea18ec7cf8811101a3dfc3078d1522222a148c989fe83932a2c54c830b152d00ae2af802b1a2a07240f3835303e6477c1a982172519079e1438b7283932e9c5e88bd9067e1eec81d8bd902ae1b841a791e8805734540e4855f06a60e0411f81e700560cbc1968b81222228ec10bd2150c66085c3a2432d870208fc24f8f9f1c8220347bf8fe50c1e) (ReplayFast.packedGroup 6 0x4e601c8003013210a400083cf00fe187447d861521a5026609986df07b900e6099867b0c2a0264091831b036e14442a786bd0d8242fc3748659092a08dc01c87b1034615ea091c1f922220ac204cc13300020f3c33d86150d0e0264288908922221b841e1916f0cc1026633d86bd0d821ef409986870b6a16cc18d813900f215b42ba83290a9e4ae42718123005202643e74139802a04ce0ab813f0266165422581388267117c33d861f0d121b0409982e706c504ce33d813f08be055c00083cf0d0e063c001831b0a22165c0998fa30aa904fe00083cf0cf6185409f859509fa13ec2cd893521de259c330413f82ae119409f85970c3e117c344834b0cf61b0430a866108d3185404f80df002e43043a8446588be187c344836302ae119403f90f90c2a4ad433042d585aa43cc659817918e904fe36f8c2b0cf6185435e85a90d82105411b865901c24a7c87787dd1f9204fa232c67b0c2a1af42d48659253e033a143d107050e30d40be8cb2827304e461a8ced02fe32ca22fc57d0ac600ea225c003089319ec89991b30d81055e00083cf0cf6187434385990b3a167c36f89250d8224d411b814d0892112c06e8683227e0c3438e8b5d11861f746638d911b2a32346c48c6d0976119c5d081571649112e2ce867b0d8211242cc8001079e167c49a86df08be1fb430e868716ba112c3ee82e91ab609ec39944498b3200041e7859f126a167430f868908920d8c22fc001079e24d436f82e70fda112e30e868716ba1f746638c5102ee3232224cfad227e46c2032c6430da615cc3c991d300ca15343308843234109be1378c7085f743b425e425b803201640884181831a33bc65a818119b107f612d82fb03fa057c5344447a50211946fa41399266331c0c58c30825b04b4669812f192504b60968139193510d63238ce6885f0db44a882cb0ffe24ea031c72100c510b632a86268857112c31341018a1a154204bc09707720212044c68502020222214c001079e465c8d0893487bb30ac1ee43f58c8a189c2388660831f43ac61a8cd7031e31d2001d0c700050d6e3d9889c8427007c00b801d048e1ea20b7c213148205bc008858b07e90a1632191a901c2434a111c28514820d6c3d9858b0445101e1cc851111dd1006216851282df05bc00843ff9bee05c475a4285850a173c0c481731b8d0fd60bc8ea287bb074409f43c99a4e318469c8d0b000a328a11ec4b302c600a20fec23d03f908061ff906d04010f1e76e858b1db50f0e099854e8783162c47243a59d5e397c0bc8f4687031a9c27a86c086fb1a9c37080610d810da6125904a86c742841a242fb85f6238474382ff1e41060e0c184f286b716442c78e0302e21e6a1acce8d1c463d3479480051e810d4635382a909c50cfe472858b0b2213ca19bc58f09de0fd41fd8efe82df16442c7816f1d8107ce06f81f285f7238417e82fb1cfd0cc623b90ec83e707cc8d4432fa01e3d5a196cd1123c2083a140c0e10c9908f6140823c84b73d1c12d8f3a826718244588462825704cc09542998532207211acf431c4a3d3c74780051e55065648c8235032a1ac20bdce9f02f63922098ce111da239f477480051dbd04ae095888f026238aa0c1c1831b6605c471e4183830605bc6e34299853236940b88e308533060c0b78dba8427084c14c42859de60a1475b430b9cd605e475e4309a44a10a422e42df9dd63acc0b78e60853323dc7784287a20e335a142c1711bf1097e6fb8eb502e23bc212dce1d1d0e0014790423d850a384a111c17d1bb1085e0b981891b89057e1ba815e8427084c0b981851c75084e75081791c9508267918f570512387a100c3ff09e107fe03592ac83fb3c6470b41f381be082483941f1843e051c7ea866083d70ee40f841e78a2645b20f2c6472335077684f84072301072e21389070b0d036e2d985b51856036c3d3410980ae04220dccea91fa9054e34e83c0822708f436791d8816319042ee40ab8a6a14e45bf40a9882e13fa04bc0970152062c0ba8dbc81533ab40b88dee812f3a6476f817f1b9902166f98085031605d46df40859d3605fc6e74077885e196a015c4fb0eed004e0478565011e159c01d808f0162004c015838900ee300c5e48953094610841658d430ffe297c0aa850b0f6e40e43238097173a021484b85df0fea00d461340978c8e300c5e489530a5a18cc05481fd184d01de01580130162023c03b8bad012e203480285b7179d025e5d68917037207f457a8379044501de015803b0162004c32382cb0ffe05541c4824b094601dc210863b0a161edc3da86f9024240fc409869903720da43e48b0e80ef1a6425182cb0ffe05548ca834f0712350c3ef88f5145a01dc80f808508362b7c28583790f6a1be481f88130ec60da45e240778a0201dc5b8878b1196141a015c0130162140401d808f012e300c5e4802b02a64aba015cbc9157218fc21084a30d9a1edc3c390390226297c0158d83173a309424989550156309a089c7b5207e1edc81c8ab91792350c1c38b130d42169c1b48c26812f025c2948bcf0a522a748f38699094614a4634880f207e1a644b88115070e044a04bc1cb175a2a941bd8096839749d425186990396077495792370f6a1be41b7837b207e204c3e4811314cd077634c8a93145a1fcc63481ef10220efc3aa8bc503d20a6456f41cb9a86)) (q (ReplayFast.packedGroup 6 0x47ec41698002136a0adc00109a9055e0008fc082a300043fc413f8002189a09ec0010d1904ce353816081d703ac2a280db026627942b385450dda279a099c56701b604cc4fc813f134e0dd44e884a10a36427c2b2813d13e904fe4e884a113f2146c84f856513ea271434b86350842320c91b87b706de0dec84e85630496191c09089dc82671bb406d89d302664b0c4d4909f13ee04fc300869d0ac6277a09fc2c71e1e2652099c0db0ac6274c4ef909f13ee1594099869d138e180437982c50c6218a44b589f3048a0154562826d06c504f634b9237138904ee30586dc8273186c32d413386be479c4b5412da15608f208dc2410572242476c40e385920c5a06dc57d0ac6004a05cc00105ba1f0205bc57d002502be1ba89848147000435b917e8133089c196409386ee372a046c38106f901e615c80b680a70b041e2404384c2216201cc6a1107500ce2448824801f1444441400381ce104c3bb40018066003c0018001079e00e42cc859f126a024a01cc0330212003a019c00f007245940194039a5de00cc00786150b721982019c925001e00cc33d88c70d8100ce33d86c1001e4b84071867b029a184a007c03300721a24177825b008619ec01c86bf001e105c019868905de0bb40a5906a8073010c019800f000619ec0a886e10072017c029800f0b3600e2029c8450de22142019c001079e19ec01980430132014c03c893480a7010c04c867b00f2026433d8931001e014c01986df008602644ae814b00061aec20b808d057641d441881690a6102360518cec80a70264021867b00a601e632c893080a7185432d800f006602640a5867b008613ec26080530afa44cc30f861d011a04f461586df0d7604b43ee80788133010c019800f00c219ec04c88e30cb21afc20984931fed02660198043001e0184001867b0dbe026449480b90d7e054402f80ae817300cc04c86df0086000c32c80af827625741d68533057626b204cc00f0132010a051c3bb1a89026627e92dd000619ec30a86890126017c32d86bb05e1024e00085af0265014e27d84fd0cf609c44b380170145010e30a865d09a6003a019c00f00c219ec021814b05ce00cc029406189ea0182029c99109fd010e33d8043012604e402940938086024c30a80988127010c0d74053a17a010e00780390b4201842098ff68073003c35d92ee80671654007d2e300a6052480a8053029200e485f800f05d219ec35e8659000602bc17380330dc209ec30f8689017100ce00080331aaa32f406d8c4319ee348468283fb04b2010c049403980a646cc01c4079800233b46c88cc718a210f47e94039800600e403c87bd0236187c344834b0dc2014c174827b00020f3c30e845d136605ac6a8411b85ce014a03cc05300721ef433d92e90292000c422861280a701e4029811b19d21604676411b8b12135a04ac38d0af5014e03c80950dc2444401c80530246000c33d82e50d7a196455b83bd02360c4c4af40958072155c0298079000619ec30a861f0b6216d435e8659064242bc39490c9109a248c04a882a80f300e400189cd0236014c00083cf0cf61af432c83bd0365014e3de867b0d7a4b8401c800300a6012443a8079027700042d79247139901e600083cf0c3a429c3e740538cf61af401c8053011d00e633d86c100720ca423e80030cf616c435e85df0cb208dc3e984930f1a213403c883d106620c434e83e1083a1182057c92501c2052412d80ae8267212441b83d3106100e633d86c1007216a205cc34b0e6500e605c86e1007200041e7861d08ba03ae2af855481b7335c09d8d54807300e40a492e901721b8433d86bd04b61df2022c0df0cc100e6492857d008a02e437085a900020f3c30e845d0c3e1a242d785b50aaa1574288834b01d60c849658ed90071011605c86890b5e16d49708fb505e500e6022839702be00e205cc67b0d820b9c33d86c125c21af42ef85a9000618542d78f0f0652159c2af8045017234541b3895d218204cc2c9839702be036a099c849108220c42848836817300041e7861d08d202e208dc001079e131206dc001079e359c9028d6303ae1fdc66d4039800600046b38c8103be3302001c0390006459400180390266428c97040038072000c09f80db22660a1a06dc13f0006036c01c8133024644cc08d890e827f000c06d867b05ce4b4c498400381b6000c0c7813305aa45ac3718157027e07420abcd5b19da0614646413f8ada000c0c780db05aa468401c8413026619ec4948ff7220a04e632c86be800704e436f80390266036c209806102723fdc00180e10d120f7461c82f0827304e418d867b0c2a06c40da81b70e9204fc374804521020d9c159815e827f04e418d8133211104e6099812301b74bbc01c8417026604e40a584ff00721aec099837d00c215b4224855101b504e601c86bb0c2a1a2417880999166198201cc67b00721b02029c67b0d0e19da01cc0530cf61b0401c91b30cf61b0401c809905ce0a1a04cc039026607ec04c8c2b05ce036e0e883af121d026601c81fb0cf61af40a4813301321ef442d80148133115c07090ef015d00e633d86c10072014e029806b00ae03943eb892480a704cc8244039827200e4001809900a6068c067813300020f3c33d86152566036c865857a81b715cc0998687008a06dc00a8f3301b63c3c0af815b1ad5) (ReplayFast.packedGroup 6 0x15cc5728bd30d461f1c2bc915f17b62e8c54d824d8b56108431f8288838b1bb40adc8ff17be02c43708bdd069e023c3538061011a084c35e8f0f063a0ca41938c9f15ca110c24887cf15360af481041258ac615dc2b68575049a2c1c0928bc1181642041c78ab102b6307c1aa839d038a0a5460c415b85920c84368816902b60d42126cc0b17820a8460f8c0b08421b7c605832b0a3627bc46d824c85430b1c1b88d7313dd0a263678f78848f11a4009421184222c641038247171108461088fa3170d06760ce91b0848f0cac377803b135d08463768b89040f1a8c2b38b8322be2a0c0869185071a2b3458c86f1170e1b84058834f06662e12054c2c91e1e21c43b480a883fb16b434e82070fe9079684c918512da15dc4bb86a112de0b1c0f1897b0d9e423c413857912e615cc4bc84a30f8e25f42d590670f6a487c4ba41e38d2a159c233418980ca057e2c58358824f0c441508064813317dc399401d80ca23c2003c007034a06a40cf81ab01b607fc8a78109003a026409383290ea2446c072815e824f001c0d5819f034a036c0d4801d229e026408481ff024e0bbc10f81472236057e2f18278824f001c0d5810d033e363c0d2908101b606a400e81e500ca453c04c8d3504220f2408481ff0cfe1a2c093814722360b8a093c0db000e453c04c81ab033e06a40d2801d210234d4108810d1b1e07940fe8065021207fc1d2812722360eac72c4127829e1c6204cd0a3199e3f540a38462803b453c00e90a3199e3f540a3808b90d60bbc2fa91fe803b363c37087331f5a4204086801d00ca37d4759817f0aae3d5a032d04d048d00768a786472096339c2f685210f7e11d40f34007800e01948cb801d00620fda00ec00700ca029c033806900d60294040801d003e00848cb91a701160c3406d86e10aa6143436a85710ada15cc20b83e7024e148417d820b24f9019606d86e10aae001c1868065030202641438c5b0c8e0ae493b9031071e0df41da4099800e01940c0828507ee0264354841705920c8478683191fce1b0c0f1881e8133001c045830d072e0fdc87f81c080cb036c6ef800701160c3487786e1036e06c4067901300ca0794840806b058234d404c83bf02be07f4144815d03122d9412342898daa15c42b687a70a2a145c1f6807b079a0b6c383415f836e022c87792c302be06242b6807b2266160c197418982ba1e4c197408ba3ce246a003c0db0dc2001c04583450512154c0ca81b707364a02045c00701b61b84181855302ba022c0ca8189036e06c46ff810d21021ccc9618ed902bd0c0e00380db0dc215cc39992c31db2155c0ca81b703624a04840815e81170a2400380db0dc2154c0ae819511de33bc0db81b101ea043477e908102da1ccc961808b050e057a144c0db0dc20b2c1b1919523ce093c1a2855302ba06546ee81b7036a06c477e8e11210239f49668ed106060a244fd809114c50d1606d86e102ce155c0ca400781b61b842ab83a101b61b840ca8ef5036e06d40d89075088e043484083450ae215b4003853909050e8606d8489032a23bc0db84850dc205746ae8f57038e023c353827b07410d16840810d0dc20b2c1a2824b2156059c966815d04123c8c7ab8e89060629a453386eb14c9036e22f8fa301b512263708553090b157c2b681c70029120e29d81f7164111de8f38287072d11ce01d82c91a3d11be4a4846f07460e9c769446f92923b5a234c8810075119e4c08982848f057c2344243848e090a004c0c708ce0022236c5e3054911ae46a82c288af0dc422b438193520dc44ca43578b2a113a04ec9e7138e27dc47c89de80a7013c33185e3158a1aec35a87cf06ae0274029827904ee10441c0428f97aa2f2c5718ba1051e2cd2148c2910cc111a6534837114f9118e38c82ee88c31a9c2538258889f159c1bfc461089e152c2a384631e1e279c2b289bf0c7626c47d1899f06fe02c42b189e313aa16b47cf881123264a4a230c56708c6113c2a5851b08c211a42b280b10ac611ac250846d1e1e12844528375246e26ac4e1863519b911b64cc80cb1e1e2612235c99b137a273c4e483750d2e128c91b4469935226ec2b289c70162158c4fb89df0b5a18dc95787b723264a3a232c565138d118e22f84619f46113a22bc35523f1113e2cb80ea8237046c1b642bb8d3a1212109c6a70d820b6415d40018002084a225c00120a501960008064885b0004216428180020a02044c001011110ae000842a850b000414243f580020fd20f9c00103e51126000887281070004041425d8002097221ec001111110a600087c0810f000404344178002202a124c00104910fee0008b2c87c700044804135800204d21eec00108c50f4e000908c87a300042bf429180020a421e7c0010fb503f600080fc878b000448143c38002239a1d7c00123950eb600088ea8703000492142db80020b6a1bec00110850cb6000844e8637000480f4319800217e218ac00107c50c4e0008314860f00041e842e9800246a216ac001258d0aee00084a4856700047dc42938002137a143c001246109ee000917e84c300048b042598002352a11ec001224508de0008292820700040814227800244a20fdc001060d07e6000912a83bf000485241d7800231da0d9c0011d8906be0008f6c81ff000407f41a380020c6207bc00101ed063e00087fc82d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c0868339012a09842a786df0de22f5a0cbc367032d06ce0d9815a851f15e432185770d5a13642b380b1021a025414741b38dde2f62016c02d0365003e00782be8487003c1214311801e1182096c00f0259000e00780028267003c0994161801e0582181c00f118d0bee007887885b7003c39442d1801e184a166c00f0ea101ee007807a8533003c2484295801e164a12dc00f14310856007885e83af003c4964183801e1582095c00f0b71017e007805e8213003c3e740e3801e1f2a064c00f0f8d0306007878c80eb003c3bc4073801e446a02ec00f0ec9016e007875e80b3003c2534057801e1d62026c00f0e79012e00787388093003c39b4047801e1cba01ec00f0e5500b600787268053003c014401b801e01ca00cc6f113b9005e00b858f0f71005e14a8e92801f038c06d801720fe003a00bc567001e1bc4144400f801e0134290894b05a222bc00d8017071a15e42bb8395119e23d448b875d1121005e00b800f0031006e0078017126e043416d4019859a24da00bc0db01c5003e7d180e300b2015c00b805b00ba006436f85470a920424050825b0ada0054494800f0ae2060c24d83c080331b7c02b805900b63e8c071805d11061b4400c801b0a3601d406d82fb0dc2225c01689290af612bc7bb881705b210a2016c0e300ae005c02480db0dc20dac7d9825b086e0164026805b00ba130c03086a7011a138c35e812b0306244c1728411005a00f442b80c903ae239201ec0e300ae005c7d9804b053200f402380c108720854181886d24060ef4386430381c6012c14c8439042a011c060804d007a012419b858f09d61f945cc42fb81c6036c2a7407580b2015c03a40938dde024a168c6a905a10b8e4088f9e85a3012c02482d085b741fc166c6ef12a50b1e323846c81c7038c16386e110a1038e166804b00921aa40718321059b0b1c42882cd06d6208a15bc647056d0b3641582db105e0b343b5876f20761d5440a82e310fe0e5442681e903c90b8e166836f009a2154290876310990b6e163836710a10b4619080e2859b0b34168805900ae016c02e800f00ea49a2168c2c710a2016402b82d1039e166436f42d1a4d205540b38841059a146c168810d10a90b4616888330c7642cc37c881305b61a6c34c882b118220f216dc04b008e1b9c6348379104e1e3c41542d18096100c2ba81e5116e20f2166c2c70dbe2142163c2c70ace1bc442242c5804617ba15fc77902790ade1e590bb050e0ae43e882b7082a1fa2150c59506fd032e065808e8537018410940cb8aee056c4f786df0162146c4f586970ada278425080cb0aea2702065c0cb246e26341ba88c1134109be35486e10bea244c2e386bf00c20c9427f422d8c5e250a104c657087908060308f9883fb018427f41fb8206474a0f1c1b32239075e2c5820082871264869410b8dda2df2075c51b0dbe00ac3ee40538d3e0a82015c5630ace050c085802b0bf617f42fa8493213e345402780b701d613f435a81c903ae1c544b3929f06ae3974208825900a503ae24981c903ae1c5407541d7802e015c415884d1066215441e8fb3066a0f2c0f241c9884619143d8823d07c642b20a1c143005617d416692a0828700ac2fa8142835b264c4fc89dd138a0cd44fa410b821600ac2fa84931a2a06b40a180ea835b1664085802b0bf617d4249829a82871654950410b8286042c0158493009e06b42d487e30a8a158c02c80570032006c35485fb0bfa12bc0fd81d7001e49a20d6c143112e012c00c801b0092042c354802b0bea177c249909f1a2a013c27a86bb060e390c18b9283058a0b4448a91d3035a16542498e5d07ee0b5494f41ad90a220f44268849106e20cc34781fc828700ac249810b0bfa050c06f929f0d5217d402783571cba10441e940eb81d616a20a1cd150e861cf4075410b805617ec2fe87150b3200ac02c810b253e0374249856b1cb9042e354802b0bf617f439d86551a2a1ab406d82c710a100ae43892730926186416d81c90cb6191c01580b381be09ba015c493213e49cc32d86470c320b6c0e480df035a00ac33f85d3045a497422d8c4f21da4af468a804f057e0824842905f0d72157c05b87ed03c646c423b8065258602cc1fc810b02861c040fa86db13250afe04f8271004245cc8be402b8d7a00ac35f42098ba608b40d68493213e49cc32d86471f56497430c82db08b6313c0e480df21da4af468a804f05da08cc82f873d0abe02dc3f681e3236211dc03282091ea2042c0a183e1076506b693984930c320b6c0e4845b00ba006c8be805900b601740d6422da4e6124c30c82db0392116c2d484fd09f608b402d801b1c8606b402a422da4e6124c16d85a909fa13ec15f86190392116c06f873d045a17241ec802121590b6e2ca82cd8926345407542c78dda2152160c0610e7d0a8631c81f50ba10a562c88e7a82b7056c59b809321362f82049c15b166e0b2c14a8a9b0c7a23fc04786ed11822f7c57283670d360e0c2b686e717a6203480280930f3a1abc0aa8f8904b2421c24e864b0a1610845d14093811e1bb45ef82951536056c59b88c115ca0e0c31e869b0dce20443aa836711fe2f741668093146a46c48c7816308c10a560ad8b371f462f7c0ad8b370dda0e2c5f042898aee023a0e2c8711ede3c3c2fd905a82b7056c1aa81c517c2190c1c888ff0d5a) (ReplayFast.packedGroup 6 0x7b201dc98f01b62c04051803b0aee2bc201dc0c116161bc401d40c1807602c4584869d15ce031464a80c115a5031601d8ae709ce02c4584869d0dbe146c57d86ef11f22c342bc8adc818301343778add0ade2c3201dc4c3131e004e01d8fa30025028e3778b0c8007000c05185e30181028e09682cb00061b5c062834b0c3604e48c3804301460bb2062c12d0596031c80a8067018a0d8a096c2cb05e6000c0968137069504b616582f3000604b462381378c36461c021412d86860306165836280af0944014400380060ca46b282cb05da479c03686810bea07b485581b720dd000e001856901821a9c02b40c181820b2c09b801b081a122c028809500b646541b191e70586093c0968862826f0b2c24780e7012a016c09682ed06c6479c30d824f026d02562bd8095021904b616586d70852451c1b14003828604b4001814b1031000e0a18c470c3642ac6a182cb0005050e0db859b08260b2c36b91b1069641bc30d831500070bbc1798003045e04de89c81ec818f08cc41640b7829601ea057c38106f202ba059c1090cc5015e165805706c502862438996809b127c3f783e109ce1e22024d20f0d861a940ec4041a5322dca017c56506ae00ba01fc57d016e0724370402f838607340e1814d009e00ac2b18109005e0ba405086470c8200841f7859f0cc60124059841900aa0f6a017c1c3034a01040fb81c3029a04242b386df0ac602dc1028233009a030409c81a9035600bc43887d91f5e1bfc3878950805f03ac01f81c3029a08cc060813900920fc40fb821704aa050c9078d4300ca39b47128f651ed23cac7b38dff026e031c10c802e842f012482f9173055508160e1814d021208143314041833e070a01fc041007d07de0fb81c383861264102c497059907de0a4804f0056158c0518111064e424c2de802501820f6c3318049083215941f7404d877e08a4352804d02c103ae2af80ea83c71bb44dd41438c8e42ec0a1810883930d9c01d41c3889e16a20ddc04f039106ce37780ca83471bc406541a19df639dc2638ef6831b1aa4787830710ed06161838f12830312ac1e6417d8ac606ca0b8c6d3050905a610b83fe8217042c16f4151830a0cba097c32b03ed04061ab810082570d5c84441178ace0a2207bc5a1089d03c6070845481ab1b3419e40858892132a041c86b0bea248203ec7190cfe04ac35f40599a7e020a016c1bb037e021488e802d04e21eac0d4812f0aea018402c8ebf1ada3a3c0ad8f171e86045c7b382e705c2086c0788f4e80b30214876802d00c21a9c88e81bf04e209ac03e80d5061a03dc146832905b20b3402c8169053e068c1968109083103de042911d005a09c448882e701ed04be12381a9022e021488e802d035209c409782e7074e228a097c1a9010a44740168271037e081208bc1bf038e3bf202cd18f0546016430b813c81ef34c41cf8d46805b04bc08b8085223a06fc1a481a91dfa3bd40b8802d053a0ec2016d11d061a0d240b8821d017606a41fb818108be01f406a8151005a03dc0be86a30af504be08b8085223a06fc1a4830d00fa070c0c683f7025e117c0b880bb0342193c0f18425043a00a435180f6843b34d414b918e834302140e183f7031a0c340be857b00f60c647c2417d8d4e0c1c13d86c082e3224c032412f9d7e05cc7ab4117837606fc840408584ce02140d48ea5032a0b9c1dd8eb0810b06fc04240f181e204bc26181170e4a1dd4150816905fa181c7b04085810a099c6ff81711dfa0684747817d1eae0b9c7a7821d05ee0bfc7958267028e0a3c25a80230221087604282671bfe05c477e81a11d1e05f47ab82e71e9e0bac78b821d054303c4391428f87723d0a042c1a9032a099c17383a301090a3635380610d81099e0d4819082ef05dc88b400987e6002212bc1d504ce4b2a11cc59d0ca1081e2b6808e8327038400d41878826408a0c2d26f030e064c775410b821605cc0c28e3881970a244f786ed019502d60db80b48197032c4f640ed84e234fc8db86470105006607689df0032159c4eb40198032267407689df040e03b426c89de840f081c0f24213895a00a2076c0ed0dca1bbc4eb82a10dbd081e321827f222225842fb82af0d5a2624145897113b504b61a3812c820b04140144077890e191403b87b0832f1e14084416182c201bc16841218c6e477411c812082f7065c53a817b0dde29f20cbc57d0ac600ec0f2417b82f615e4536417b82f6159c53a417b8ae629cc53780c914ee095c535921f0f6a40fc8c28577006a29c41eb828c82f309ac0d1415b916a40bc0bd410b9d3e05e472440938216190c35680b116f62b2c0498a810216056c5b481970aee081a0cbc5a70eba1f5458b86fb03d228741c68d4282b715e4085cb7f02161b440498a8116fe02c45bd86e1069e0d9c1b58b17143a26b4157828b15960c843548f0f060e047c2eb86ef08e5024e0cb815b012615cc5bf89ad0dde00ea0cbc30f02b7056c0cb838b16fd065e0ad8fa30215056e0cb809316ea2c5c0ad8b7f0dda0dd45be86e10dbe26b41a7851b1c81056e0ad8b7d0ace327a0adc56702b506ce37080610426327a049c0930aee2dfa049c5630125065e0cb81b30afa158c01d89ca83670a3c0d9415b8de2056a15fc5e30606451a0cbc1970dc22f5c376909b17b1065e15f819717b10afe2bb856702b6)) (q (ReplayFast.packedGroup 6 0x309a053c0111791028e0088b9c8143004452f409d80223052049c0110aad02360088a52810300444f840478022154a014c04725920bec1a6843108660b5c0144009898e002203bc011013e09c4040895080bf01641908f1300be09cc13680770252023403786a9059204743b4838f062e175c320852108f20f0a046c01106420b2417b86d50aa207446478d471a62314c110831f0ec20edc8418cef02ee066466440779e1e017c19080591e2609b40d384fe80b31aa402c8f0e80c7051c05b405f9e1e0c8416482f10d52016602783068083178c04091fa801b128c31f80d50cca19cc09d4009801200340314033806632d40bf8c36806705d40c58c328037004400d8a0f0dda283200dc01b0ace282200dc0110de2283200bc0110de21752008c01700361a8c0b080110066042402f92bc8067444426c8ea880231b440089111002e006c321805901a61a8c0b086e1060e010408683c507fa10e435d81ea80371b8400b8053008204b400d80330af5014e353806102c1006e00b8041025a15ec888801b013a3aa2026c06700d60dbc046401780a6019c03486e106ce1b7c020812d0a9e080414c8f0f03a6005c03b8fd501421e843318ac5082201342bd407780d2019c36f812d0082153c14c86e1040201ac0588077036e2214046c0650c8e0a5493040178dc204b4008805306ce005c5ad8125002901de03480670dbe04b4020854f0dc20804035808d21fe0b9c14686c50af601dc3d0408d85321b7c0088041025a0cfc0dd857b014e0132029c06700d21b840088041025a1b4432180d30d4604342bb8289078a014c7cc81f90532096c16a833e80671b7c020812d0991005e3709111025a1b4400b86a905923c3c191832101260e3c1838fe705e2080416180a2802f1b841b386df0dca4444020812d0da200cc2bd86a7011a018406283290d7a058448984a909ba17ec208854f05b6005c050807704b6293c323911d097901de14a80cd097900ce05891110c8a15d404e80530f6200cc03b401b8e9e191409686d1059a006c08486c50cba247c18a88d4813b1b7c8888041025a1b4405d80ab00ce063c04e40ab8e9e0a540cb88c8813b02742a740a78022444436884dd067e447422881c1007704dc1cb40178082474c1ee4011825a014c06586e100761b447d180190d4e018404686bd04f60ca4062816105b6244c20884dd0142005c077801081433f541f28d6e80a701040968c9e807700ec1b7810d01263e8c057403b825a032c02080530e5a00ec086405380a600ec09680cb0986444436f80b1021a146c377896b13ee024c4ca876b0ede1dc43aa86f903d2147c95781e51376271c05d81bb013b121c92e80a120224892049d1110da2024643885f50319014e7d1812d019600ec08680908077024c020803b13ce014c1568041072a079437080b1069e278c1c68393133e0a2c4c54053808244444b1839503ca08ec15780b107fa278c2ef80530726262a01dc03b014e130c05889f70d3a3e8c36f851b0162010409683971e1e139404e854f0846047a053d111007625ac09680cb071226a41c789950d421dac3b68771207e1be428f89bb0dbe146c4e992af1f2a271c1ef8fd7014100ee1ca838d2222026432181e50af20e4c36f86e10a361a8c0588183014e00ec4c288a7133100ee0f2908b0c1e213c4ab8987007618fc31680d4814f02c432184a3025a130c3688771014e1be42ef85031eee197432d841b1f3201c410440a78ede1dc481c86f9255e1712049c12d0365024637789a8809b1b44353813c808301343778040809b04b41034041825a081c02085730ae2271c4e98c9513763e8c0488995016227dc34f804d0ada0062048c0410ae615c464a89bb13a6271c096831313be285c13789f2808315cc3708c9506d604b4020856d0062257405280a722f6007c7cc836b0da21b7c56286630a1a074c965842905e101060c4836b06ce15c436880910dbe02c40be80ab008211fc04982111736127c273863707c2041c18087a2820f11fc5128093164608445cd8ad50ed6139c3d28152815711f40e3858b113623a4287850d1bae105c055847f04220f845cd40ab945e2b845988b73178e0dc40838dd3026e2a52048c0ab06d60d9c0e3812d016205f40e281c9012237645b18ddb22f2375c0898ba709ce2eba089c633088a10743bf81d51692044c60041d589ce0f845f341c9947228bc5218a5d0d3a01320e2cb73012608445cd84e70ef6054a0c4c1c5031206940cf81ab025a07fc2b686510ae2079c1b58fad06ce1b4436f850f0a1a074c0e4894f074e01944d18647199e461c09f918104ae0bc20e4c12d229e0dac1b386d103e241a40a382e705d6191c1698fd500ca234c4548a0e831307140d281a9035604b40ff856d0ca215c40f3914f06ce1b4436f850f0a1a074c0e481f120d2051c173864705a63f540c441d385b21c620e4c12d229e1b4409e81c90d6e07366678662839302c41b583670da21b1417881d90bea07b40ea842d024e057a0e2c12d03fe15b43288f0e8387006c10a88d51191053633f86b905dd050e7fc828081fb051407e411f8d5204b43688645038a060c09f88711e1e095c183811e80af4b2402b834c822f15f408b41378c8e0a42096c3570dbd031e1728d6903b5031616c813c818314e429a80928147074c11285d724a6) (ReplayFast.packedGroup 6 0x2c2af81770276128c01581070d321ffc0aa87050aca0492006c00b0dae054c1c3801b001900ae84d80108037479c008400b8dda068c00891e70dae002c1c3800d81920632005c117005626ec2af89e7083e00448f3801b0c62002c4ca800d03ca48040aa803713a5003608b856313be1a842af89e701d600448f3801b0c62002c11d800d08c902de2f6852108ea198a058c0d1078d02be1498401027d02b632186a3075900167458f271c423cfc0028f4a811b047c04640ab86320aa2053c3f7032205e40a1403fa136029c37886ed1562158c01f81e480bb1b5c1c3805d082d029e05380ad021a02aa056c0a7071a02ae05b812d03c9029e2bb80b70ac61bbc05d40a18182074204ec0df01d901de95a8076813703dc09140918862060203cc36f024d016e078917a807306dc0864035806a00e402d86ed06f20dec06d801103ca0e140a9405b8072159c06d802b020e26ec2af809d080a274a01cc035021a00e4323920100f202443768b5b06e2016c583409181aa0dd408940798c8e1bbc37880af025e016e35481830d52013c0c2818c8073043401c8079118202a201ac05b02aa00d40868091042600ac04d809d020e26ec11689d281371bb41bc837b02a6079432380ac812300d4008407982661bc404d4035821a01e436b8d43006a036c048803980721bbc91e403983aa1bc45588377160d00d603c816300b6055406d8647015a036400a8647015a350c0c583a90dde005c29186f1014203bc058803521aa1a9428387b50156028c81f80390636108c05340d98c8e4654146831100a60b9406c8203057a498201acd430dde1bc405086470306062431682590a4602b412580b121aa141c3db80a30636486401a841b014e048405540ad9a861b5c0c686a9030501e602d83a707460ea4056807902fe013c07386ef0de202bc12e812e81cf013c056864700261a9c1d740ad82661bc40098563013501e662d82b903363b4c76a8cd105ca082202dc167002202b42b9805b0196316c1e582b3217601e493140ad8752067c1d3816702fe3b548b783a31dc208cc00880ad0586039c0038511243902b61d4819f074e059c0bf8ed5057a0ea41d3816702fe3b548b783a31dc2004402d82cd000e144405681f683b7178c320842a839b09ec154417b806a0fb2096c6ef002502c605886ef002604ea014c167005103962ce812d01ca104c166413383b605ec1bd80ae825b1aec0e6404b9f32012a02dc57d00b50326354821480b71564009401b80361bb42b380db12d5006e37686f10016295402d85790ae61a8c8c280c90aee28a48af801b012a14944338a01049a284a08fc6ed14a9016e2b986f10ace2912005c05b023e0d7c1b08355069e002c09990a106c2047c1af805b02660e34122812c82670d3c099919503ca311c8558d8f1a8609440aa89630422006c188837712c21c6c086896a82670e1c35483210c19016e08f836106aa0d3c005805b0e3e46c202dc361023e0d7c02d812d8dda25aa02dc34f0d46016c12c411f86c20042065c36f00ca0c4c054408186720e5a025c071058500460ee80110196012c0f1401980de019c27c8132802300ac025801103ba041a008c04b023e04b437285630032081c09280810d521a94008812903ca16b410c42078096047c2b182070ab605da103c019025a0dd4025841f0946020407586a50a060d74094404b83ba04b437886ed0196012c2b186a9040e00620eec6a30097012c0f28081019604b410b86430de2086c2bc8153024a15dc00c875d025217b4290803503b9086e8c282178102084e06586f103c50616027805f1e1e0c84146818483c71bbc083404b809602040d1404b8102032c377915f020d00be01786bb064e13ec8b2804b0cc502062b282150ac6006401580eb025a02044da811f135618a434783550dba1fec80d92af136215740f14081842a158c00c812d0426049420e80810b5618ac10b81e50432159c0834219883a18ec1ba8f9f1022464c0ba83cb217611f42ef85ed057604a210bc6cf047e18fc1b985670f5e0b8c08342138dda159c10a821313e50856015804f00a201542fa8913081e1afc1ea82268427159c376812d06aa158c00c868f1912157c4f3412d8426032c46b86ed0259084e378812c8423258c0ba852712bd0826323824107960a043874207932a274c083845701d6065a04ec09d13cd06760ce8d42813b02743788c0b0ac6004a066c0cd00d608e2066c59d21f9028e0518b950dda0332051c6f10dde028a102c6d30d460c1a0c9c27504fa1c1c3ad865d082a064a0fbc5730ada01ea0bec36106a605f20d6c6d50426003a004ce1d1d0e3d547a880091ea5004600881ac8237004408d41eb802241420f4c011085d04060088100839700440e541e78022216a0edc01120e1075600891a2825f00440974115802204520e8c0110b1904ae008812a8393004436541c5802225420d3c01120e90666008914082bb00440ae4197802216ea0c7c01103a1062e00888f283130044612417f80220db20bec011168d05de00889e482eb00444b441538022264a09dc01113b904b600889a6825300444fa41258022271208fc0111371047600885508227004460f4107802227e2077c011162503560088b58819b00445c940bb80222aba05bc011157102c60088c02815f00445b340ab8022))) (q (q (ReplayFast.packedGroup 6 0x5fc16586d70022071413f801d000a447401d82f1210e008400282530b0a16440de81308043036c8bd844d07a2194c010401f803e005a010c05b00e21b1200fc17f240200fa00ec005002e007415880db223a00440bf82cb0ffe00fc08e80930ada002414980150c8200b40e388ad01be11aa00ec0db1f5a44f43598459003e01440bf914f03da120200bc005002e0e641fb82b1223a00446f180db007600741938329009e008433180b30d7617b40b787d9051249f40268397021500860f9917325e5007600282f5124217d4118401781b600148a7801701ba40cc824808a802f034c0088de3003a191c06d914f0022001401d808301ca333c82485bd01ae1f641524011800a188c30d80170042009c0088398804f008430d86230022005c002834f004205fc19c80351131008600b86250c36188c0028157050e0084135826303220c140338025800a00ec1cb806511310086312861b002e188c002839904ca09a4042832903250076002803b072e026400e4017800a189430d86230042005c0128027199e01f417740278bc60afc8b28462804b189430d86230786098c2f182bf22ca008e0e982f08043189430d8623002e00840bf861b049e092c165914f037244e415f88d88043189430d8623002e008466782be8043453c04140179f9600bc2ce8036802304d40204005802e0d5c00b8005020200ec01186d50ae215b4079802102920b9c16e8327008602e400382990d72004409c802900b1008600b8093004615b42b98017000a00940a581870041009601d80230ada03cc00b850f0ae21b5400281010d8a17f42fa85ed208e009c229844b05321c6440d810f0486009427b82ec804f00242b680150a1e15cc36a8031085a19540f9808700b222fc013833902fd00c62fe85ed006615cc01d8031117e01141cb803f115a02c42c7805d117101162fe85ed058e00ce01d820d04920be2018c1bf11b900b601d820d058a083a014c57300760fec1a590ed072e22fa012c24302fe0ce402b4023823a005a002c0170202051c7ea8005043e047436a80b90cc500160148119035606a40d28017023a087c8a781ff028e3f5400b803b0ae6109c004845d20d2009401183d90bd2315c21a800500aa01941758d8e8053024c00bc0170052036c08c401781b600a401d8033008a03cc00b81c1005a15ec0dd80450066005c01d80f300520704016857b0c8a023c0ae800712ba00c4135804b05021982025c1c719dd00b601686d51f0a19f418c81cc805b1b54014803b000e00c48f3826b072e191c14083ca802f00a4186802d00660114047853b0a6a005c2b881cb21d9005e0478523002d0116353804f003207e2019c6430da600a411e86a30c861b4c0198171014900ce0198495008900ce1838160805300cc0ca82e70102036c019819505ce00a48e0828d0af602ac7c2403381b600a410f904503e100a606d8029032a017c03782e7006601ac01d808121fe07041cb83651d5207e4353808f00961b1432c80be8103081440b40738b2210fc051405f8052065417380968053036c0a3802900d6001c08882e7034a009407c80730aea1a9c03082c10a3a17b402f407385ce06ac08681471faa15ec066864500e607fc10f847b07d644942f686c280e7188431283f48053051c2af8fd50356001c01482eb22b61d040bf406b805a01ac2af80a080d7036c0d3403380661102033c5730239017e20483e908161b0a02ec2831e5d016612f81691209010e36a827a8077036c01d403d8d66072201dc03d11820e1c01d83650dae0b24354832100ba06bc3b4816b134a07e40288876807b00ec0bf86a9030900ee02c8f6e804f0d94143839703ce017a004c011001215cc23e80218a1a1b5420b84270042009c001856d0ae23e6401e8043007622fa021d0ff029a03f201ec00b084e1b541988237061220fc203402780c2008428686d5082e14442138571004e04dc1cb91e70095009e10080610016109c36a807708ba103c41f81fd1132051445f81e9046e493406540218a1a1b5420b851100161ec4331866101fe1ad432382cb060e032c1cb810b1132018487680fd117d00462b6808f0b2215cc00580090a2215b42b8808f0daa143401e80110d4a074c20b847d00420cfc020802700d60bc40de82730389009e35b809d0cc50086213847d21fe0b9c17586c500aa17ec2fe806b08ba0f640108025004e04441058067008601be900811a80871b5405e88bf00860204216406b8d8a109c36a847d00820fec21686ff21da010e2c580c2807b11f42b6808f001214441ad8573001600f428686d5082e2904111816f02e643fc001804107f605f40658397034100f62b8856d011e143428880090daa11f4005803d00d601bc20586bd0d4a0fbc010802502220cfc0b7809f016500f620b817a80570fec14a87be801306940d585710a1a06a40cf802b0ada07fc328808f084e1b5423e803d0cc6076c2f19021208e02a437f920d001615cc36a847d0196010c00480110d6e057a021c58b061500f60ff86510daa333c01bc7190d8a0bc42fa8043085900ae2139069004a051c8a781ff00e63f5423e845d0cc62b148a2401b884e00f2008c1d302790036215804680170044005802b020e06cc2b1800b059600ac083801b02ea04ec34c800d06f200dc0f287f303de07d41df8128806f) (ReplayFast.packedGroup 5 0x12200bc005033e005c0028009003601fc0e4902b0cfe1a2c03a80e3111a07f200dc01b000a144408e401b802e05fc002803b036e06d400cc85d18b6019200bc005002e00640cf88ee80330bbc167868b0012001403f91d303ae145c446856d09fd005e0958004801301b4194800902fe020c002812b065200240bf814b102e036c00c80628013036c01d801b00120ae4032928b0652001400b8655009e007c0a7814b0d6a00741d7868b01c602141e78860803f002400b80050032196401d801b057201941948719003a051c00a812b0169005e19480170d890076178826d05dd005e00483290296247c38589208013006c194806d000a00ec06d8017077e17b432086a5108e197c361814f0296007408e8089031e00241d7401d8daa02ba00dc0ad0009005e194806d000a00ec0db81b50362316c032820d025608d40c781970ae215b400a853b0a6a0452008c19f00090036002811d236623ba004c2ef19de323c0e489d8800b036c00d811d00360044027801f04c2005c006914f03fe0074002803b0ada0a4c2138641041a0fb48c780091ade02440e78141035214348ab8020801300ec00b800d033a00742b98065072e006c00f8009000a1164229894e804301d4082401b803e003400e80170042006c7c2864103521a2c33e84ab005a455c8c781ac8043008400b80110046009c13b82e50049009e0118017001a0674002803d2066074a012c0230022013c00f8261001a034c146857a8047008400b800d0022001413c80dd206641242314021801a001466790a308c600348518ccf002e00141368022803f024c00f800d004205740698017001a067400e800500760e5c032843a8043007c00b800d033a0074002803b0ae60e5c03280a10875007e00b800d033a001406e90332092001c38c803c803b00340088647002e0ae40d481ab054d003600f800d002e00148d8801d0ae604741fb81eb0321007600b800500764a2c012806500ee042a006c01f009e005c008800500760fd400691b100ca0e5c085815b003a0a6c08e401f809e005c002803b0c8e0adc05383ca803b0054027800d002e46c4002803b004a01941cb90ed0382056c04d804f0076198c44286b501f9003600b8011000a15cc321822b001a029a00bc011000a005c00e80db02fe1b5c00f8191023a024c213800911ca0b6c0ef887c803f005c008801e803b005c008801d003f06ac0e2401d803e005c00e909b02fd007e00b800501be07ac16587ff08d5007600b8021051a00740138029003e007400288a301b60abc0464021803a036c00a8021004e00a605f86bb0cc5009e16d917a8043036c00a8017003e)) (q (ReplayFast.packedGroup 4 0x6d404a8261008e05740038369016e00fc0f08d6908dd001e008800101b600140b386d700060d0404a8261008e004c0048007017d002600086d708e2077a003c0012136036c00281670dae000c1a0809504c2465c0238645036a004c8c382b52266004406d807312190006002800101ea002408840018036036c00b83270012001401d819f036e003c00080070532013c00686470c8a01942bd88610d4e07ea006c005075e1adc32d4001809e00ec00d80db000a06dc0da817f18b6019400b82d9001a003c0ac819f0012006435380150af6221447680010916070a00cc03b003600140db81b502fe316c032800f033e07ec095885c801b003c00d80db002e001435c804f020605b4006817f00c200042bd400d800a003c00d80db002e013c35c81fb033e0032007c01b01b600140d881b5036e067c00b8327001200ec36a81650a2a22fc28b80190d721aec062800f02a2001c4468065053200aa00cc0db003615b400a8017000a067c0db81b1036a22fc01d80bf00f60b6c0bf80cf0031006e01c8004802f005c00d8719003a05fc177401b803606d4002401b802e00447c68015003e006c0028009007603ec03c80210212008c07088848047001442e80e90331008600b86c4803f06dc002401b803617f411291ff05e1006e01d81d90bda) (q (ReplayFast.packedGroup 1 0x48f38001000a058c165803b00060d0419d80070622014c146806100d216f40638647057a497a003c001000a0044001833b0682036c0b386d70076) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29511 : (runProg 6 (evenMask 217) (s29511,get4 s29511 0) p29511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h106 h111 h118 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29511 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z5066,Z954,Z954⟩,⟨(R u4 Z1837 4),Z5810,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6856,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4214 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z5248 u106 106),Z1134,Z1134⟩,⟨(R Z2054 u56 56),Z6134,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2939 121),Z7221,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4566 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨Z2295,Z6402,Z2295,Z2295⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩,⟨⟨Z662,(R Z4782 u78 78),Z662,Z662⟩,⟨Z1568,Z5672,Z1568,Z1568⟩,⟨(R u64 Z2466 64),Z6630,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5132,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z5855,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z7003,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4338,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,Z5277,Z1176,Z1176⟩,⟨(R u57 Z2089 57),Z6198,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3015 57),Z7301,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4626,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5530,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2351,Z6454,Z2351,Z2351⟩,⟨Z3427,Z7588,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z736 79),(R Z4819 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1612 32),(R Z5709 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2491,Z6733,Z2491,Z2491⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4020 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z5163,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z5988,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7069,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4392,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1224 120),Z5423,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z6258,Z2161,Z2161⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z7383,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,Z5552,Z1481,Z1481⟩,⟨Z2367,Z6510,Z2367,Z2367⟩,⟨Z3503,Z7655,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1689 65),Z5737,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4150 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z6068,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z7128,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1320 90),Z5463,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u111 Z2233 111),Z6320,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7434,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4759 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1516 32),Z5576,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 Z2433 111),Z6570,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3582,Z7778,Z3582,Z3582⟩⟩,⟨⟨(R Z885 u26 26),(R Z4876 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,(R Z5773 u106 106),Z1782,Z1782⟩,⟨Z2669,Z6794,Z2669,Z2669⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z5095,Z966,Z966⟩,⟨(R u68 Z1853 68),Z5821,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6934,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4228,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,Z5257,Z1146,Z1146⟩,⟨Z2060,Z6148,Z2060,Z2060⟩,⟨(R u121 Z2943 121),Z7253,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4586 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2320,Z6414,Z2320,Z2320⟩,⟨Z3359,Z7475,Z3359,Z3359⟩⟩,⟨⟨Z666,(R Z4804 u78 78),Z666,Z666⟩,⟨(R u79 Z1593 79),Z5679,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u64 Z2470 64),Z6638,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5141,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5927,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z7027,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4346,Z281,Z281⟩,⟨Z1180,Z5285,Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z6208,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7334,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z546,Z4646,Z546,Z546⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5534,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2355,Z6462,Z2355,Z2355⟩,⟨Z3445,Z7600,Z3445,Z3445⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4825 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5717,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2506 u128 128),Z6737,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z5167,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨(R u117 Z2843 117),Z7073,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4400,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5430,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u47 47),Z6280,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7411,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4702,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5558,Z1497,Z1497⟩,⟨Z2382,Z6534,Z2382,Z2382⟩,⟨Z3530,Z7693,Z3530,Z3530⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4859 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1700 65),Z5752,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6775,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4159,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨(R Z1998 u47 47),Z6080,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z7139,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,Z4512,Z384,Z384⟩,⟨(R u90 Z1328 90),(R Z5471 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2246,Z6330,Z2246,Z2246⟩,⟨(R Z3259 u128 128),Z7440,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z644,(R Z4766 u78 78),Z644,Z644⟩,⟨Z1535,(R Z5653 u106 106),Z1535,Z1535⟩,⟨(R u111 Z2438 111),Z6584,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3589,Z7792,Z3589,Z3589⟩⟩,⟨⟨(R u90 Z905 90),(R Z4883 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1814,(R Z5788 u106 106),Z1814,Z1814⟩,⟨(R u120 Z2693 120),Z6820,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6942,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z4248,Z248,Z248⟩,⟨Z1157,Z5261,Z1157,Z1157⟩,⟨(R u120 Z2068 120),Z6162,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2952 57),Z7274,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4598,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨(R u111 Z2325 111),Z6424,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3384,Z7504,Z3384,Z3384⟩⟩,⟨⟨Z670,(R Z4808 u78 78),Z670,Z670⟩,⟨Z1597,Z5686,Z1597,Z1597⟩,⟨(R u64 Z2474 64),Z6658,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5148 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),Z7055,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,Z4366,Z304,Z304⟩,⟨(R u32 Z1187 32),Z5297,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2138,Z6218,Z2138,Z2138⟩,⟨(R u121 Z3040 121),Z7349,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4654,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨Z2359,Z6480,Z2359,Z2359⟩,⟨Z3458,Z7619,Z3458,Z3458⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4841 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1620 32),Z5725,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6742,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4044 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5173,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨(R u117 Z2848 117),Z7086,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4418,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z5447,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2216 111),Z6304,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7419,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4730,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),Z5564,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6546,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3538,Z7734,Z3538,Z3538⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4866 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5760 u106 106),Z1726,Z1726⟩,⟨Z2635,Z6783,Z2635,Z2635⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4170,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,Z5226,Z1116,Z1116⟩,⟨(R u111 Z2005 111),Z6094,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2926 57),Z7159,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4528,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5475,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2267 u60 60),Z6342,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7447,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z654,(R Z4772 u78 78),Z654,Z654⟩,⟨(R u32 Z1554 32),Z5661,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6602,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3595⟩,⟨⟨Z922,(R Z4892 u78 78),Z922,Z922⟩,⟨Z1818,Z5795,Z1818,Z1818⟩,⟨(R u120 Z2699 120),Z6827,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5113,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,Z5842,Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6977,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z258,Z4322,Z258,Z258⟩,⟨Z1163,(R Z5269 u106 106),Z1163,Z1163⟩,⟨(R u120 Z2076 120),Z6186,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3011 57),Z7295,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,Z4618,Z517,Z517⟩,⟨Z1392,Z5523,Z1392,Z1392⟩,⟨Z2346,Z6436,Z2346,Z2346⟩,⟨Z3413,Z7568,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z732 79),(R Z4815 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1608 32),Z5700,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2484 111),Z6716,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5156 u106 106),Z1023,Z1023⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u53 Z2819 53),Z7059,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4382 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u120 Z1212 120),Z5312,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2149,Z6242,Z2149,Z2149⟩,⟨(R u124 Z3088 124),Z7358,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4669,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,(R Z5546 u106 106),Z1475,Z1475⟩,⟨Z2363,Z6500,Z2363,Z2363⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R Z4847 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5731,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4130,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5181,Z1088,Z1088⟩,⟨Z1968,Z6044,Z1968,Z1968⟩,⟨(R u120 Z2904 120),Z7109,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4476 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1315 90),Z5456,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2224,Z6312,Z2224,Z2224⟩,⟨Z3158,Z7426,Z3158,Z3158⟩⟩,⟨⟨Z618,(R Z4754 u78 78),Z618,Z618⟩,⟨Z1509,Z5570,Z1509,Z1509⟩,⟨(R u111 Z2428 111),Z6553,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3546,Z7744,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4870 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5767 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,Z6787,Z2662,Z2662⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4188,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1126 u118 118),Z5230,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2014 111),Z6114,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2935 121),Z7196,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4552,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,Z5481,Z1343,Z1343⟩,⟨(R u124 Z2278 124),Z6368,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,Z7455,Z3337,Z3337⟩⟩,⟨⟨Z658,(R Z4776 u78 78),Z658,Z658⟩,⟨(R u32 Z1560 32),(R Z5665 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6610,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3620⟩,⟨⟨Z940,(R Z4903 u78 78),Z940,Z940⟩,⟨(R u4 Z1831 4),Z5801,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),Z6843,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z5067,Z956,Z956⟩,⟨(R u4 Z1838 4),Z5816,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6869,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4218,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5249,Z1135,Z1135⟩,⟨(R Z2055 u56 56),Z6136,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2940 121),Z7238,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4570 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨(R Z2316 u47 47),Z6406,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3353,Z7464,Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4783 u78 78),Z663,Z663⟩,⟨Z1571,Z5673,Z1571,Z1571⟩,⟨Z2467,Z6632,Z2467,Z2467⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3980 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5136,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z5856,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z7004,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z4340,Z277,Z277⟩,⟨Z1177,Z5278,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7302,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z532 79),Z4630,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 Z1429 124),Z5531,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2352,Z6456,Z2352,Z2352⟩,⟨Z3428,Z7593,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z737 79),(R Z4820 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5710 u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2493,Z6734,Z2493,Z2493⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4022 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z5164,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7070,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4394,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),Z5424,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7384,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4688,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨Z2368,Z6512,Z2368,Z2368⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩,⟨⟨Z758,(R Z4854 u78 78),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6770,Z2585,Z2585⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4154,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,Z5210,Z1104,Z1104⟩,⟨(R Z1976 u118 118),Z6070,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z7131,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1322 90),(R Z5465 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2239,Z6324,Z2239,Z2239⟩,⟨(R (R Z3208 u118 118) u128 128),Z7435,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4760 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1520,Z5579,Z1520,Z1520⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6578,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3583,Z7782,Z3583,Z3583⟩⟩,⟨⟨(R u90 Z895 90),(R Z4878 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,(R Z5778 u106 106),Z1787,Z1787⟩,⟨Z2670,Z6797,Z2670,Z2670⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5096,Z967,Z967⟩,⟨(R u68 Z1854 68),Z5822,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6935,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4230,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5258 u106 106),Z1151,Z1151⟩,⟨(R u120 Z2062 120),Z6150,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2944 121),Z7259,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z462,(R Z4588 u106 106),Z462,Z462⟩,⟨Z1373,Z5497,Z1373,Z1373⟩,⟨(R Z2321 u47 47),Z6416,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3373,Z7479,Z3373,Z3373⟩⟩,⟨⟨Z667,(R Z4805 u78 78),Z667,Z667⟩,⟨Z1594,Z5680,Z1594,Z1594⟩,⟨(R u64 Z2471 64),Z6640,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3684⟩⟩,⟨⟨⟨Z35,(R Z3992 u78 78),Z35,Z35⟩,⟨(R u68 Z1006 68),Z5142,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z5956,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z291,Z4352,Z291,Z291⟩,⟨Z1181,Z5290,Z1181,Z1181⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),Z7337,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4648,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨Z2356,Z6464,Z2356,Z2356⟩,⟨Z3446,Z7601,Z3446,Z3446⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4838 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1617 32),Z5718,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6738,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4030 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z5170,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z6004,Z1952,Z1952⟩,⟨(R u117 Z2844 117),Z7076,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4402,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5444 u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2212 u47 47),Z6294,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7414,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4704,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z5559,Z1498,Z1498⟩,⟨Z2388,Z6536,Z2388,Z2388⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4860 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1703 65),(R Z5753 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6780,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4162,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z5223,Z1110,Z1110⟩,⟨Z2000,Z6084,Z2000,Z2000⟩,⟨(R u57 Z2920 57),Z7140,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4518,Z387,Z387⟩,⟨(R u90 Z1331 90),(R Z5472 u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2253,Z6332,Z2253,Z2253⟩,⟨(R u64 Z3267 64),Z7444,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z645,(R Z4767 u78 78),Z645,Z645⟩,⟨(R u90 Z1544 90),Z5654,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u111 Z2439 111),Z6586,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3591,Z7833,Z3591,Z3591⟩⟩,⟨⟨(R u90 Z908 90),(R Z4884 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1815,Z5789,Z1815,Z1815⟩,⟨(R u124 Z2694 124),Z6821,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z5108,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5831,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6961,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1158,Z5266,Z1158,Z1158⟩,⟨(R u120 Z2070 120),Z6174,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2954 57),Z7278,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨Z3385,Z7522,Z3385,Z3385⟩⟩,⟨⟨Z671,(R Z4811 u78 78),Z671,Z671⟩,⟨(R u79 Z1598 79),Z5691,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2476 u47 47),Z6666,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5149 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z5968,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),Z7056,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4368,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1190 32),Z5301,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2141,Z6234,Z2141,Z2141⟩,⟨(R u121 Z3041 121),Z7353,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4656,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,(R Z5542 u106 106),Z1471,Z1471⟩,⟨Z2360,Z6494,Z2360,Z2360⟩,⟨Z3469,Z7633,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z745 79),(R Z4842 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5726,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6743,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4046 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z5176,Z1070,Z1070⟩,⟨Z1961,Z6016,Z1961,Z1961⟩,⟨(R u120 Z2891 120),Z7087,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2220 111),Z6306,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7423,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z595,Z4732,Z595,Z595⟩,⟨(R u32 Z1503 32),Z5565,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2398 u78 78),Z6548,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3539,Z7735,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4867 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5761 u106 106),Z1729,Z1729⟩,⟨Z2639,Z6784,Z2639,Z2639⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4182,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z5227,Z1119,Z1119⟩,⟨Z2007,Z6106,Z2007,Z2007⟩,⟨(R u57 Z2927 57),Z7173,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5476,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2268 u60 60),Z6350,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7448,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z655,(R Z4773 u78 78),Z655,Z655⟩,⟨(R u32 Z1555 32),Z5662,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6604,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3596⟩,⟨⟨Z926,(R Z4893 u78 78),Z926,Z926⟩,⟨(R u4 Z1825 4),Z5796,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),Z6835,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5114,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6978,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z4328,Z264,Z264⟩,⟨Z1164,(R Z5270 u106 106),Z1164,Z1164⟩,⟨Z2078,Z6190,Z2078,Z2078⟩,⟨(R u57 Z3012 57),Z7296,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4620,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1393,Z5524,Z1393,Z1393⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3422,Z7574,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4816 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1609 32),Z5701,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2485 111),Z6719,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5157,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,Z5978,Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z7062,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4384 u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u120 Z1215 120),Z5420,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2151,Z6246,Z2151,Z2151⟩,⟨(R u124 Z3098 124),Z7364,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4670,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R Z5549 u106 106),Z1476,Z1476⟩,⟨Z2364,Z6502,Z2364,Z2364⟩,⟨Z3498,Z7643,Z3498,Z3498⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4848 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5732,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2579,Z6766,Z2579,Z2579⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4134,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,Z5182,Z1098,Z1098⟩,⟨(R Z1971 u118 118),Z6052,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z7112,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4482,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1316 90),Z5457,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2226 111),Z6314,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 Z3174 64),Z7428,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4756 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1510,Z5571,Z1510,Z1510⟩,⟨(R u111 Z2429 111),Z6554,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3575,Z7750,Z3575,Z3575⟩⟩,⟨⟨Z859,(R Z4871 u78 78),Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5768 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z6788,Z2663,Z2663⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4194,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1127 u118 118),Z5233,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2026,Z6118,Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z7197,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4558 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5482,Z1346,Z1346⟩,⟨(R u124 Z2285 124),Z6370,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3339,Z7456,Z3339,Z3339⟩⟩,⟨⟨Z659,(R Z4777 u78 78),Z659,Z659⟩,⟨(R u32 Z1562 32),(R Z5667 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2448 111),Z6612,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3647⟩,⟨⟨Z942,Z5058,Z942,Z942⟩,⟨(R u4 Z1833 4),Z5805,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6844,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5072,Z961,Z961⟩,⟨(R u68 Z1848 68),Z5817,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6870,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4222,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,Z5250,Z1137,Z1137⟩,⟨(R Z2056 u56 56),Z6138,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2941 121),Z7242,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R Z4582 u106 106),Z436,Z436⟩,⟨Z1363,Z5492,Z1363,Z1363⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3355,Z7470,Z3355,Z3355⟩⟩,⟨⟨Z664,(R Z4799 u78 78),Z664,Z664⟩,⟨Z1590,Z5675,Z1590,Z1590⟩,⟨(R u64 Z2468 64),Z6634,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5137,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5862,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z7005,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4342,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,Z5283,Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z6202,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7303,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z538 79),Z4642,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u124 Z1430 124),(R Z5532 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2353,Z6458,Z2353,Z2353⟩,⟨Z3430,Z7597,Z3430,Z3430⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4821 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1614 32),(R Z5715 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2495,Z6735,Z2495,Z2495⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z5165,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7071,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4396,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2193,Z6276,Z2193,Z2193⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7402,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4690,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5554,Z1495,Z1495⟩,⟨Z2376,Z6518,Z2376,Z2376⟩,⟨Z3527,Z7673,Z3527,Z3527⟩⟩,⟨⟨(R u32 Z772 32),(R Z4857 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4157,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨(R u57 Z2916 57),Z7132,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4506,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1325 90),(R Z5466 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨Z3211,Z7438,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z640 79),(R Z4761 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u90 Z1531 90),Z5580,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6580,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3585,Z7783,Z3585,Z3585⟩⟩,⟨⟨(R u90 Z899 90),(R Z4881 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1808,(R Z5781 u106 106),Z1808,Z1808⟩,⟨(R (R Z2691 u56 56) u60 60),Z6806,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z968,Z5100,Z968,Z968⟩,⟨(R u68 Z1857 68),Z5826,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6940,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z4234,Z225,Z225⟩,⟨Z1154,Z5259,Z1154,Z1154⟩,⟨(R u120 Z2064 120),Z6154,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7260,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z466 u26 26),Z4590,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨(R u111 Z2322 111),Z6418,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3375,Z7492,Z3375,Z3375⟩⟩,⟨⟨Z668,(R Z4806 u78 78),Z668,Z668⟩,⟨(R u79 Z1595 79),Z5682,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2472,Z6654,Z2472,Z2472⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5146,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),Z5958,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2760 53),Z7048,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4362,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3038 121),Z7339,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4650,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1464,Z5537,Z1464,Z1464⟩,⟨Z2357,Z6474,Z2357,Z2357⟩,⟨Z3451,Z7605,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4839 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1618 32),Z5723,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6739,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z5171,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u117 Z2845 117),Z7077,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5445,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2213,Z6298,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7417,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4706,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5560,Z1499,Z1499⟩,⟨(R Z2395 u106 106),Z6538,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3534,Z7700,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4861 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1706,(R Z5754 u106 106),Z1706,Z1706⟩,⟨Z2623,Z6781,Z2623,Z2623⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4164,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5224,Z1113,Z1113⟩,⟨(R Z2001 u47 47),Z6086,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2921 57),Z7141,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5473,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2264,Z6334,Z2264,Z2264⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7445,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4769 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5655,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6588,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3593⟩,⟨⟨Z913,(R Z4887 u78 78),Z913,Z913⟩,⟨Z1816,Z5791,Z1816,Z1816⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6823,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z5109,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5837,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6967,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z250,Z4252,Z250,Z250⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨(R u120 Z2072 120),Z6176,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,Z7279,Z2999,Z2999⟩⟩,⟨⟨(R Z514 u15 15),Z4614,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨(R u111 Z2334 111),Z6428,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩,⟨⟨Z672,(R Z4812 u78 78),Z672,Z672⟩,⟨(R u79 Z1599 79),Z5692,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2481 111),Z6674,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5150 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1919,Z5970,Z1919,Z1919⟩,⟨(R u53 Z2817 53),Z7057,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4374,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R Z1205 u56 56),Z5302,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,Z6236,Z2145,Z2145⟩,⟨(R u124 Z3086 124),Z7356,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4666,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,(R Z5543 u106 106),Z1472,Z1472⟩,⟨Z2361,Z6496,Z2361,Z2361⟩,⟨Z3470,Z7634,Z3470,Z3470⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4843 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5727,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6744,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4048 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,Z5177,Z1076,Z1076⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u120 Z2892 120),Z7091,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4470,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5453,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),Z6308,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7424,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z599,(R Z4751 u78 78),Z599,Z599⟩,⟨(R u32 Z1504 32),Z5566,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6550,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3540,Z7736,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z843 65),(R Z4868 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),(R Z5763 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,Z3792⟩⟩,⟨⟨⟨Z175,Z4184,Z175,Z175⟩,⟨(R Z1124 u118 118),Z5228,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 Z2008 111),Z6110,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2928 57),Z7192,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5479,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u124 Z2274 124),Z6358,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3331,Z7449,Z3331,Z3331⟩⟩,⟨⟨Z656,(R (R Z4774 u78 78) u106 106),Z656,Z656⟩,⟨(R u32 Z1557 32),(R Z5663 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6606,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3613⟩,⟨⟨Z935,(R Z4896 u78 78),Z935,Z935⟩,⟨(R u4 Z1827 4),Z5797,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6839,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5128 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5846,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6992,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1165,(R Z5275 u106 106),Z1165,Z1165⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨(R u57 Z3013 57),Z7297,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4622,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2349,Z6450,Z2349,Z2349⟩,⟨Z3424,Z7578,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z734 79),(R Z4817 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5707,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u111 Z2487 111),Z6725,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R Z4016 u78 78),Z88,Z88⟩,⟨(R u53 Z1032 53),Z5158,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z5982,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7063,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4388,Z330,Z330⟩,⟨(R u120 Z1218 120),(R Z5421 u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2157,Z6254,Z2157,Z2157⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),Z7365,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4671,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1478,(R Z5550 u106 106),Z1478,Z1478⟩,⟨Z2365,Z6504,Z2365,Z2365⟩,⟨Z3500,Z7648,Z3500,Z3500⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4849 u78 78) u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5733,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2580,Z6767,Z2580,Z2580⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4136,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,Z5186,Z1100,Z1100⟩,⟨(R Z1973 u118 118),Z6060,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7114,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4486,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1317 90),Z5458,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2228 111),Z6316,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3183,Z7429,Z3183,Z3183⟩⟩,⟨⟨(R Z621 u15 15),(R Z4757 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1514 32),Z5572,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2430 111),Z6556,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3579,Z7754,Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z4874 u78 78),Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5769 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6789,Z2665,Z2665⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1128 u118 118),Z5234,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u121 Z2937 121),Z7198,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4562 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5486,Z1347,Z1347⟩,⟨(R u124 Z2287 124),Z6374,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3341,Z7457,Z3341,Z3341⟩⟩,⟨⟨Z660,(R Z4778 u78 78),Z660,Z660⟩,⟨Z1564,(R Z5670 u106 106),Z1564,Z1564⟩,⟨Z2454,Z6614,Z2454,Z2454⟩,Z3651⟩,⟨⟨Z950,Z5064,Z950,Z950⟩,⟨(R u4 Z1834 4),Z5806,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6850,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,Z5094,Z964,Z964⟩,⟨(R u68 Z1851 68),Z5818,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6913,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4226,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1141,Z5256,Z1141,Z1141⟩,⟨(R u120 Z2059 120),Z6144,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2942 121),Z7248,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4584 u106 106),Z440,Z440⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R Z2319 u47 47),Z6412,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩,⟨⟨Z665,(R Z4802 u78 78),Z665,Z665⟩,⟨(R u79 Z1591 79),Z5678,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2469,Z6636,Z2469,Z2469⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5140,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5868,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7022,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R Z280 u78 78),Z4344,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,Z5284,Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z6206,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7332,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z543,Z4644,Z543,Z543⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5533,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2354,Z6460,Z2354,Z2354⟩,⟨Z3443,Z7599,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z739 79),(R Z4824 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5716 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2498,Z6736,Z2498,Z2498⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4026 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z5166,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7072,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨Z3105,Z7403,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5557,Z1496,Z1496⟩,⟨Z2377,Z6520,Z2377,Z2377⟩,⟨Z3528,Z7688,Z3528,Z3528⟩⟩,⟨⟨(R u32 Z774 32),(R Z4858 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1698 65),Z5746,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6774,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4158,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,Z5220,Z1107,Z1107⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z7133,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4510,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1326 90),(R Z5467 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2243,Z6328,Z2243,Z2243⟩,⟨(R Z3237 u47 47),Z7439,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4762 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u90 Z1533 90),Z5586,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6582,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3586,Z7787,Z3586,Z3586⟩⟩,⟨⟨Z903,(R Z4882 u78 78),Z903,Z903⟩,⟨Z1813,(R Z5782 u106 106),Z1813,Z1813⟩,⟨(R (R Z2692 u56 56) u60 60),Z6818,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5101,Z969,Z969⟩,⟨(R u68 Z1859 68),Z5827,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6941,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z4246,Z228,Z228⟩,⟨Z1156,Z5260,Z1156,Z1156⟩,⟨(R u120 Z2066 120),Z6156,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2951 57),Z7261,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4594,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u111 Z2323 111),Z6422,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3382,Z7494,Z3382,Z3382⟩⟩,⟨⟨Z669,(R Z4807 u78 78),Z669,Z669⟩,⟨(R u79 Z1596 79),Z5685,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u64 Z2473 64),Z6656,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5147,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z5962,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z7053,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4364,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1184 32),Z5296,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2131 u106 106),Z6216,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3039 121),Z7344,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4652,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z5540,Z1469,Z1469⟩,⟨Z2358,Z6478,Z2358,Z2358⟩,⟨Z3456,Z7618,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z4840 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5724,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6740,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4042 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5172,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u117 Z2847 117),Z7078,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4416,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5446,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2215 u47 47),Z6302,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7418,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4708,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5561,Z1500,Z1500⟩,⟨(R (R Z2396 u78 78) u106 106),Z6544,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3536,Z7701,Z3536,Z3536⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4863 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1712,(R Z5759 u106 106),Z1712,Z1712⟩,⟨Z2634,Z6782,Z2634,Z2634⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z5225 u106 106),Z1114,Z1114⟩,⟨(R Z2003 u47 47),Z6088,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2922 57),Z7158,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4526,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5474,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2266 u60 60),Z6336,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7446,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z653,(R Z4770 u78 78),Z653,Z653⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨(R u111 Z2441 111),Z6594,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3594⟩,⟨⟨Z917,(R Z4888 u78 78),Z917,Z917⟩,⟨Z1817,Z5794,Z1817,Z1817⟩,⟨(R u120 Z2698 120),Z6825,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3889,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5110,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5841,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6972,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z254,Z4316,Z254,Z254⟩,⟨Z1161,(R Z5268 u106 106),Z1161,Z1161⟩,⟨(R u120 Z2073 120),Z6182,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3010 57),Z7294,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4616,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1391,(R Z5522 u106 106),Z1391,Z1391⟩,⟨(R u111 Z2336 111),Z6430,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3390,Z7535,Z3390,Z3390⟩⟩,⟨⟨Z676,(R Z4814 u78 78),Z676,Z676⟩,⟨(R Z1601 u96 96),Z5696,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2482 111),Z6682,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4012 u78 78) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5151 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z5972,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z7058,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4380,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1211,Z5306,Z1211,Z1211⟩,⟨Z2147,Z6238,Z2147,Z2147⟩,⟨(R u124 Z3087 124),Z7357,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4668,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5544 u106 106),Z1473,Z1473⟩,⟨Z2362,Z6498,Z2362,Z2362⟩,⟨Z3471,Z7637,Z3471,Z3471⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4844 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1623 32),Z5730,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,Z6749,Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4122,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1077,Z5178,Z1077,Z1077⟩,⟨Z1965,Z6036,Z1965,Z1965⟩,⟨(R u120 Z2895 120),Z7095,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4474 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5455,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),Z6310,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7425,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z609,(R Z4753 u78 78),Z609,Z609⟩,⟨Z1508,Z5567,Z1508,Z1508⟩,⟨(R (R Z2400 u78 78) u106 106),Z6552,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3543,Z7737,Z3543,Z3543⟩⟩,⟨⟨(R u65 Z849 65),(R Z4869 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5766 u106 106),Z1761,Z1761⟩,⟨Z2661,Z6786,Z2661,Z2661⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4186,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1125 u118 118),Z5229,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2010,Z6112,Z2010,Z2010⟩,⟨(R u57 Z2929 57),Z7193,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4550,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5480,Z1341,Z1341⟩,⟨(R u124 Z2276 124),Z6362,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4775 u78 78),Z657,Z657⟩,⟨(R u32 Z1558 32),(R Z5664 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6608,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3614⟩,⟨⟨Z938,(R Z4897 u78 78),Z938,Z938⟩,⟨(R u4 Z1828 4),Z5800,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z6842,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5130,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z5852,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6997,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4336,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,(R Z5276 u106 106),Z1174,Z1174⟩,⟨(R u57 Z2086 57),Z6196,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3014 57),Z7298,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4624,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5527,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2350,Z6452,Z2350,Z2350⟩,⟨Z3425,Z7582,Z3425,Z3425⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4818 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1611 32),(R Z5708 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2489 111),Z6732,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4018 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5159,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,Z5986,Z1939,Z1939⟩,⟨(R u53 Z2822 53),Z7064,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4390,Z334,Z334⟩,⟨(R u120 Z1221 120),Z5422,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2159,Z6256,Z2159,Z2159⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7366,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4672,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨Z2366,Z6508,Z2366,Z2366⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4851 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1627 32),Z5736,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2581,Z6768,Z2581,Z2581⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4142,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,Z5192,Z1101,Z1101⟩,⟨(R Z1974 u118 118),Z6064,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7119,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4488,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1319 90),Z5462,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u111 Z2232 111),Z6318,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z7430,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4758 u78 78) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1515 32),Z5575,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6564,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3581,Z7759,Z3581,Z3581⟩⟩,⟨⟨Z877,(R Z4875 u78 78),Z877,Z877⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨Z2666,Z6791,Z2666,Z2666⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4200,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨Z2032,Z6130,Z2032,Z2032⟩,⟨(R u121 Z2938 121),Z7217,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4564 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨(R Z2290 u106 106),Z6394,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z661,(R Z4779 u78 78),Z661,Z661⟩,⟨Z1566,(R Z5671 u106 106),Z1566,Z1566⟩,⟨Z2465,Z6622,Z2465,Z2465⟩,Z3671⟩,⟨⟨Z952,Z5065,Z952,Z952⟩,⟨(R u4 Z1836 4),Z5809,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6852,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29511 ok29511)
