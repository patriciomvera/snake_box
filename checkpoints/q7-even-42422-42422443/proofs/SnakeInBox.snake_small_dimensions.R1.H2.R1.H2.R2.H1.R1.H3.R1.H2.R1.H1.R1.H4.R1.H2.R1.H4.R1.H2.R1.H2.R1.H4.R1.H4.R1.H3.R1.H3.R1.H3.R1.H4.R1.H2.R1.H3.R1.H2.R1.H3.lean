import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31801 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539325) (lf 6789077440436839301140) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1035953265466703877) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573325) (lf 139646432886830) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 1130506870092955662) (lf 811091) (lf 811091))) (node (node (lf 42333143965709) (lf 927828393717252126) (lf 7674566193072293806102) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 98959670804508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376022091) (lf 9150548929844295155764) (lf 6376022091) (lf 6376022091)) (node (lf 8389566557) (lf 1022418281220735008) (lf 8389566557) (lf 8389566557))) (node (node (lf 3825410071) (lf 136348368306222) (lf 7305739403486046912544) (lf 3825410071)) (node (lf 11732412989545260630046) (lf 1144052852273938460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 8486430117691059191866) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 138001997414462) (lf 3440925) (lf 3440925))) (node (node (lf 52229017165839) (lf 1008908580172857402) (lf 891816085010497596) (lf 52229017165839)) (node (lf 13758980291) (lf 102258474139692) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 9372062995410194464846) (lf 893027) (lf 893027)) (node (lf 3359055) (lf 6789140486433576091660) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597603) (lf 86870344319004) (lf 6789122476433113088020) (lf 1597603)) (node (lf 3154485291) (lf 1144040757645852677) (lf 3154485291) (lf 3154485291)) (node (lf 1728709) (lf 1135020364117164078) (lf 1728709) (lf 1728709)) (node (lf 1859763) (lf 1022418280415428628) (lf 1859763) (lf 1859763))) (node (node (lf 927828394254614662) (lf 98965106622508) (lf 8117414151631694954518) (lf 927828394254614662)) (node (lf 11511308765289750364184) (lf 125351036895260) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718491165) (lf 9372080995515052818484) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884494345342271550) (lf 1130506871569350692) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080612379) (lf 963869285229969460) (lf 7674728328156437577760) (lf 2080612379)) (node (lf 11953832472922519257092) (lf 1008893184392478750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 9150611983537613340730) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 1022439174492110918) (lf 3440941) (lf 3440941))) (node (node (lf 88521357582479) (lf 1008918475777507404) (lf 1044957166320730174) (lf 88521357582479)) (node (lf 100344827939107644646129676) (lf 963882476215304236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056431) (lf 9298185957018279116896) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 8117414146134136815628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 112155286536197) (lf 8117315071340380995604) (lf 1237127)) (node (lf 34637770711055) (lf 927828389891653660) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104422856248672278) (lf 1144052852273938478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 1022408384944848918) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 126450682658821) (lf 6936723453919357091866) (lf 14161191059)) (node (lf 103916399583387) (lf 1008918473160097820) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701855) (lf 1144026463994478646) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1144013269854748677) (lf 846766894060372004) (lf 18143888236565)) (node (lf 127008023060679) (lf 8265069173412979130398) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 9150548943038434689100) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 5682263784414951669772) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777233) (lf 1035941173053407310) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707800064226900869260) (lf 1026943867054456876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 1022395190134030348) (lf 1941733) (lf 1941733)) (node (lf 3457383) (lf 6789068429939049660430) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109961364422788) (lf 138546786828293) (lf 990873288056487956) (lf 109961364422788)) (node (lf 1482805) (lf 126450682658844) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 9297996781644673400884) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 1022407285701640218) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 102258474074117) (lf 8117504225823265783834) (lf 1237015)) (node (lf 68723570745373) (lf 1135024762163740700) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025097375) (lf 1144039658134208566) (lf 123710025097375) (lf 123710025097375)) (node (lf 3244303) (lf 1130517868027969592) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 126452897726518) (lf 936839987327385638) (lf 33537050976269)) (node (lf 13490512069) (lf 102258474074156) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 9372081008709192351820) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 6789095450437302304780) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 1135024762163740679) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945487) (lf 837768490630152238) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 1130524462145044492) (lf 17114718439) (lf 17114718439)) (node (lf 3424627) (lf 8117288046444081840142) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 7674521155976508391444) (lf 1138821)) (node (lf 11208507526) (lf 1117018060839911524) (lf 11208507526) (lf 11208507526)) (node (lf 14027432137) (lf 1008908577555300398) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 1022431474152505358) (lf 2023669) (lf 2023669))) (node (node (lf 9463480452) (lf 1035914784774340638) (lf 738672806421889046) (lf 9463480452)) (node (lf 9002857885867424645268) (lf 963869282075574300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558296054108602394) (lf 8486511179185817124916) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 14020088509751603462204) (lf 137999447212064) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10268893333) (lf 138546786975751) (lf 846764695037116448) (lf 10268893333)) (node (lf 1548449) (lf 1116979577059901470) (lf 1548449) (lf 1548449)) (node (lf 6510321697) (lf 8265105217603160948794) (lf 6510321697) (lf 6510321697)) (node (lf 3522847) (lf 124809468690494) (lf 3522847) (lf 3522847))) (node (node (lf 52228882915351) (lf 1035930177937129530) (lf 1044938474622795836) (lf 52228882915351)) (node (lf 927853687049044106) (lf 136347495350316) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909387) (lf 9298167937122211463254) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 8117306059743079727116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 9060057116) (lf 7674566191972782178324) (lf 303109)) (node (lf 3959808043) (lf 1135043454465704056) (lf 3959808043) (lf 3959808043)) (node (lf 2007261) (lf 1135024762163740718) (lf 2007261) (lf 2007261)) (node (lf 8389599349) (lf 137998641905684) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731791) (lf 102263507337260) (lf 8191246163922941165590) (lf 2214731791)) (node (lf 12416622745) (lf 139646432886812) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 1008908577555300406) (lf 16980353229) (lf 16980353229)) (node (lf 140204511707358) (lf 1130511269615927332) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 3959676955) (lf 1008905281637974068) (lf 8117504229121800667168) (lf 3959676955)) (node (lf 13758931139) (lf 7527109338470707314718) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 9298194943326812946490) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 1044959922079203408) (lf 3359023) (lf 3359023))) (node (node (lf 122606218076311) (lf 1035940073541779532) (lf 122606218076311) (lf 122606218076311)) (node (lf 121509793849541) (lf 1135019264605519916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 9371981940512506298464) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 891789696731430924) (lf 3539291) (lf 3539291)))) (node (node (node (lf 204817) (lf 117656804573212) (lf 7231952420594004721684) (lf 204817)) (node (lf 91277957943849737030778894) (lf 1116979577059786780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577716439) (lf 963869282075590708) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 1130504671606538262) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136348368306220) (lf 6936804518712649908250) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 1135019264605519900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604047) (lf 1135020364117164086) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 1130524463889874982) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 102263641554998) (lf 1044925280483262500) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 8412724190796216795166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 8486511192379956658252) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277113) (lf 6936642381429482881036) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164884652048) (lf 1135020364721520718) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1695823) (lf 1144037459110920236) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1022405085738827788) (lf 15906676941) (lf 15906676941)) (node (lf 3228009) (lf 675618013592076302) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1812062219) (lf 139646432673797) (lf 8560172037099036901396) (lf 1812062219)) (node (lf 31339638464533) (lf 98959536537628) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255833) (lf 8265060178308352278580) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 124804905025562) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 112159246352430) (lf 6125057710773940551712) (lf 84023517546404981246148614)) (node (lf 16980091061) (lf 1117015860944044060) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579551) (lf 1135043453861691446) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227925) (lf 1022424880169648188) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 138547391594550) (lf 8117504232420335550502) (lf 85837127663781805736280076)) (node (lf 14027399365) (lf 136347495284780) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757368004648) (lf 9150548944137946316878) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162439) (lf 8117261023746805940236) (lf 3162439) (lf 3162439))) (node (node (lf 29140078338083) (lf 1026943869269082208) (lf 29140078338083) (lf 29140078338083)) (node (lf 8191291231262545068174) (lf 1035926877187244078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958097) (lf 675618016075104270) (lf 1958097) (lf 1958097)) (node (lf 3252619) (lf 6936804512115580141582) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3277185) (lf 6125012668180596998164) (lf 1204359)) (node (lf 126455045701766) (lf 1144039658134208517) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 1135009369000722478) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1044959917650018318) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1134993976576671774) (lf 8117315072439892623382) (lf 1171471)) (node (lf 34638307581975) (lf 1116991671687872540) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389402717) (lf 9150611980239078457396) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1022438072430329888) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780629) (lf 98964972421172) (lf 8560136014899087638560) (lf 10805780629)) (node (lf 13356277955) (lf 1008893184392413214) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 9298122885732774887482) (lf 15101321425) (lf 15101321425)) (node (lf 3277089) (lf 1022425980218163268) (lf 3277089) (lf 3277089))) (node (node (lf 34636696838159) (lf 1135009369605242938) (lf 8560280145480326545468) (lf 34636696838159)) (node (lf 42336231399437) (lf 963872580610506796) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 9150621006130030886998) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 8117315066942334484492) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1351813) (lf 98959536390151) (lf 6789140490831622602772) (lf 1351813)) (node (lf 102266058326154) (lf 1144050653854679160) (lf 102266058326154) (lf 102266058326154)) (node (lf 2007189) (lf 1144037459110920238) (lf 2007189) (lf 2007189)) (node (lf 8389566517) (lf 1022438071625023508) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436088337) (lf 113258757996588) (lf 6789122479731647971354) (lf 5436088337)) (node (lf 1531963) (lf 1008908577555300380) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 1135009369000722486) (lf 6510338127) (lf 6510338127)) (node (lf 8523817057) (lf 1022439172210409508) (lf 8523817057) (lf 8523817057))) (node (node (lf 102815008776339) (lf 1035926877187244037) (lf 6789149506826970382372) (lf 102815008776339)) (node (lf 15369609413) (lf 9297996769550045495326) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 9372080998813587701818) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 1044959923018727518) (lf 3522863) (lf 3522863))) (node (node (lf 8191075032088930599054) (lf 1135019264605519877) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912724033677) (lf 1117005965339246636) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 9298194966416557129828) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 1044912086343729164) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598057) (lf 125353251864604) (lf 8191183112428646236180) (lf 598057)) (node (lf 3557187603) (lf 98959536521244) (lf 3557187603) (lf 3557187603)) (node (lf 122609976631495) (lf 1135006070465806388) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 1022424877619511318) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 138547525812268) (lf 8117414153830718210074) (lf 29139004497941)) (node (lf 33539064504349) (lf 1026933971449659420) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232641437727) (lf 1117010363385823286) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326217) (lf 1130506872911527992) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 117656670355510) (lf 7231952430489609371686) (lf 51129237069837)) (node (lf 8486466157489704943750) (lf 9371954882630858309662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 8486529206778466173004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 8117234002149041668108) (lf 3440955) (lf 3440955))) (node (node (lf 15100813471) (lf 1026938371710943318) (lf 15100813471) (lf 15100813471)) (node (lf 52232104501263) (lf 1144039658134208556) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 1022418279878557708) (lf 7449927759) (lf 7449927759)) (node (lf 3441003) (lf 5903651735997144842254) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13624254603) (lf 86870344450078) (lf 6125012669280108625942) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 113254932529180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843353) (lf 9298077846437966217268) (lf 1843353) (lf 1843353)) (node (lf 16712130793) (lf 1022431474957811738) (lf 16712130793) (lf 16712130793))) (node (node (lf 711652314142883974) (lf 123154228576302) (lf 6789149504627947126816) (lf 711652314142883974)) (node (lf 69823216705591) (lf 1117018059967332380) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621446814) (lf 7896125300132025040954) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162391) (lf 1022431477239513148) (lf 3162391) (lf 3162391))) (node (node (lf 18144022454295) (lf 918836583665713157) (lf 8191201146618365050936) (lf 18144022454295)) (node (lf 15638077641) (lf 837768490630152236) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 9298167932724164952142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293511) (lf 6789122472035066576908) (lf 3293511) (lf 3293511))) (node (node (lf 88255274414891845003001860) (lf 1035951068658057312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 102258474139694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723298000) (lf 1130488178395004942) (lf 130857723298000) (lf 130857723298000)) (node (lf 3187075) (lf 990869989521604622) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 98965106622469) (lf 7674539170375017906196) (lf 1335435)) (node (lf 3825541157) (lf 1117019160351539302) (lf 3825541157) (lf 3825541157)) (node (lf 1761491) (lf 1135019264605519918) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 720657310883774484) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 9060073516) (lf 828744798969462806) (lf 81605370723237347941498886)) (node (lf 93696104730988573316399126) (lf 112155286749212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 9298194940028278063156) (lf 8389369885) (lf 8389369885)) (node (lf 8523800639) (lf 1044959918857977888) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319065) (lf 918833285130780677) (lf 990879885126254624) (lf 1319065)) (node (lf 8338874188302428700867) (lf 9150395795362336374814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 9150593969139103825978) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 1044959921273897028) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572064459407374) (lf 927853682484691020) (lf 990906273405468734) (lf 86441664369572064459407374)) (node (lf 51132727140365) (lf 1116994970222805036) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 9372062999808240975958) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 7674674273965792755724) (lf 3473751) (lf 3473751)))) (node (node (node (lf 188423) (lf 9060139036) (lf 6936723450620822208532) (lf 188423)) (node (lf 11068532865973856059404) (lf 86864505847836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 1117019159478976558) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 1130488178931875862) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 123151745122311) (lf 8117288053041151606810) (lf 1812127763)) (node (lf 11584834534455803985946) (lf 1135009369000722460) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 69825498701911) (lf 1008918473160097846) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 124805710331942) (lf 3260675) (lf 3260675))) (node (node (lf 102265185853586) (lf 1116991672695062580) (lf 8560036937906308562980) (lf 102265185853586)) (node (lf 98530627489893313900199942) (lf 8412634118803669221406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 9298086866831360507980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 6124958620587021942796) (lf 3522869) (lf 3522869))) (node (node (lf 999886538786652302) (lf 1144026464464650316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130305886822541) (lf 1026938369496236076) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 9298276032309361573990) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 8191291194421656813580) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646727) (lf 126452897726492) (lf 8191201126827155750932) (lf 1646727)) (node (lf 12148170899) (lf 113254932512796) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 7896044232040197341236) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 1022439171270885398) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 98964972404782) (lf 999883785980330010) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 1144027563506122780) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162959) (lf 1135030259721961526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260685) (lf 1022424879901212728) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521685) (lf 123154362794038) (lf 846767993571999782) (lf 51129505521685)) (node (lf 7047028807) (lf 9372062969021915398174) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 9150621000632472748108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211583) (lf 675616914080448524) (lf 3211583) (lf 3211583))) (node (node (lf 2617548835) (lf 1117010364258517078) (lf 2617548835) (lf 2617548835)) (node (lf 122609573945547) (lf 1135043453861691436) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 1022425976460066828) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 8559982882616152113166) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476885643) (lf 86870478733342) (lf 8117261029244364079126) (lf 11476885643)) (node (lf 103916265447573) (lf 126450682675228) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950489) (lf 9298086853637220974644) (lf 16711950489) (lf 16711950489)) (node (lf 2072827) (lf 1130525562596212762) (lf 2072827) (lf 2072827))) (node (node (lf 963857191810515078) (lf 125353386082350) (lf 7674593220167616217120) (lf 963857191810515078)) (node (lf 34638307647519) (lf 1135033558256893980) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 9150503897146556252218) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 1044959920737026108) (lf 3293463) (lf 3293463))) (node (node (lf 18144022421519) (lf 963872580610506757) (lf 999900278654746680) (lf 18144022421519)) (node (lf 5167996995) (lf 1035926877187244076) (lf 5167996995) (lf 5167996995)) (node (lf 15638241481) (lf 9150621001731984375886) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 8117288045344570212364) (lf 3440973) (lf 3440973))) (node (node (lf 1026919682161262724) (lf 1135030260326170720) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 101553310987325458780586000) (lf 123151745204270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 1022408384407977998) (lf 958515) (lf 958515)) (node (lf 3416479) (lf 8191345238716696985614) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155659) (lf 3359103) (lf 6936651393026784149524) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1035953267547095140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448525) (lf 918836583665713198) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 1022424877082640398) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 963857190736281630) (lf 8117288050842128351254) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 837768490630152220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154291384394) (lf 9298122882434240004148) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 8389566525) (lf 1022420480244023328) (lf 8389566525) (lf 8389566525))) (node (node (lf 2214797333) (lf 136348502523950) (lf 7674674284960909033504) (lf 2214797333)) (node (lf 11732696719070832541726) (lf 86865042833438) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510338081) (lf 9150512904345811009594) (lf 6510338081) (lf 6510338081)) (node (lf 3473693) (lf 124808529051710) (lf 3473693) (lf 3473693))) (node (node (lf 52231030448159) (lf 1026922978548154426) (lf 936852081955291196) (lf 52231030448159)) (node (lf 13758980235) (lf 112155286749228) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 9372081009808703979598) (lf 893003) (lf 893003)) (node (lf 3408207) (lf 6936714439023520940044) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 86870478536732) (lf 6936696429023057936404) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 1144040758115811430) (lf 3020251171) (lf 3020251171)) (node (lf 1728661) (lf 1144027563506122798) (lf 1728661) (lf 1728661)) (node (lf 1728691) (lf 1022420479438716948) (lf 1728691) (lf 1728691))) (node (node (lf 113259295359110) (lf 8925921324) (lf 936831191234363414) (lf 113259295359110)) (node (lf 94300641405253634983526424) (lf 126450682740764) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305037) (lf 918836583665713206) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 124805576114212) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946378259) (lf 963869285364187188) (lf 8117450185926272122912) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 1026907583170396190) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843875) (lf 9298185936127558189114) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 1044959921408114758) (lf 3457325) (lf 3457325))) (node (node (lf 122606352326807) (lf 1026932874152804428) (lf 8117504250012521594950) (lf 122606352326807)) (node (lf 100344827939109294114897932) (lf 1008918473160097836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958091) (lf 9371972933313251541088) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 8191201122429109239820) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 112159112134684) (lf 8191102047635353419796) (lf 1368199)) (node (lf 11142328850567594852390) (lf 963857187447488540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038389123694614) (lf 837768490630168628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 126452763508780) (lf 747682204699901978) (lf 10403111059)) (node (lf 1126003273486450858) (lf 1026932871938015260) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6376054863) (lf 963883575726948406) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1022431475763118118) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 1144013270325116980) (lf 882795691482005540) (lf 18143888236557)) (node (lf 127007486173379) (lf 9371873817837565493278) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 9298122895628379537484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178809) (lf 5903624713299868942348) (lf 3178809) (lf 3178809))) (node (node (lf 10625473221738958618640) (lf 1117005965339246597) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707854109071898132620) (lf 1035951066443415596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2072813) (lf 1022398488668962828) (lf 2072813) (lf 2072813)) (node (lf 3506535) (lf 8117234003248553295886) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1138699) (lf 138547391594524) (lf 999880487445446676) (lf 1138699)) (node (lf 29140480991253) (lf 136347495268380) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761433) (lf 9371783757939645825076) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 1022408385213284378) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 102263507337262) (lf 8191291202118238208026) (lf 47832447049751)) (node (lf 12685107381) (lf 1144031961552699420) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862815) (lf 1117019159478976566) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 1022438074040942648) (lf 3326223) (lf 3326223))) (node (node (lf 51129237020685) (lf 136348368306230) (lf 990883183661137958) (lf 51129237020685)) (node (lf 14027399367) (lf 112155286683692) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 8265105228598277226574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 6936669403027247153164) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 1135024762902249558) (lf 12013887651) (lf 12013887651)) (node (lf 131405666967695) (lf 918833285130780718) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 1022439170599796748) (lf 16040911055) (lf 16040911055)) (node (lf 3473779) (lf 8191075022739054264334) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 8117243013746342936596) (lf 1204357)) (node (lf 126455045701766) (lf 1135032458745249797) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206733) (lf 1026922976333217838) (lf 15101206733) (lf 15101206733)) (node (lf 2056437) (lf 1022438071222370318) (lf 2056437) (lf 2056437))) (node (node (lf 112159649513604) (lf 1116979577059786757) (lf 6936723451720333836310) (lf 112159649513604)) (node (lf 34638441930791) (lf 1008905279020367900) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297153620230170) (lf 9150593965840568942644) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 139104664395965) (lf 1022424878290599968) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780631) (lf 138547525812270) (lf 7674692299359418548256) (lf 10805780631)) (node (lf 1515681) (lf 1144001175226777630) (lf 1515681) (lf 1515681)) (node (lf 6510223393) (lf 8412679170193105797178) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 138003608223806) (lf 3178785) (lf 3178785))) (node (node (lf 34636696870927) (lf 1116994971095728186) (lf 8117459208518689669180) (lf 34636696870927)) (node (lf 1679437) (lf 138546787041324) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 9371954913417183887446) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 747674508118507532) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 8925855772) (lf 8117288049742616723476) (lf 565253)) (node (lf 3959775243) (lf 1135043454599921784) (lf 3959775243) (lf 3959775243)) (node (lf 1810581) (lf 1144031961552699438) (lf 1810581) (lf 1810581)) (node (lf 8121131109) (lf 1022424877485293588) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957263) (lf 102263641554988) (lf 8117504223624242528278) (lf 5435957263)) (node (lf 16711622837) (lf 918836583665713180) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295948) (lf 1026922976333217846) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678942) (lf 1022425978070679588) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3959644179) (lf 1026919677798285317) (lf 8560226086891635212320) (lf 3959644179)) (node (lf 13758963909) (lf 8264979101420431556638) (lf 13758963909) (lf 13758963909)) (node (lf 1892579) (lf 9371981919621785370682) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 999920070199853148) (lf 3408175) (lf 3408175))) (node (node (lf 122606218076303) (lf 1117004865827602437) (lf 122606218076303) (lf 122606218076303)) (node (lf 112713566560397) (lf 1144026463994478636) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395)) (node (lf 3244383) (lf 936825693676224524) (lf 3244383) (lf 3244383)))) (node (node (node (lf 335889) (lf 123151744991237) (lf 7305739396888977145876) (lf 335889)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1008905279020384308) (lf 14967038103) (lf 14967038103)) (node (lf 8523817079) (lf 1130506870629826582) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 136348502523948) (lf 828746997992718362) (lf 14161240211)) (node (lf 1126002723126591642) (lf 1144026463994478620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6375989279) (lf 1144027563506122806) (lf 6375989279) (lf 6375989279)) (node (lf 3227913) (lf 1022439172344627238) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 112159112134710) (lf 8560280132286187012132) (lf 33537051025429)) (node (lf 8486430125394151096454) (lf 8486511167091189219358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 9150593979034708475980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309881) (lf 666609714825691148) (lf 3309881) (lf 3309881))) (node (node (lf 10625756950164884619280) (lf 1135020364855738446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 52232238784583) (lf 1035953265466703916) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 1022407284762116108) (lf 16980484301) (lf 16980484301)) (node (lf 3260777) (lf 7305586271203111387150) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 139646903238684) (lf 8117504222524730900500) (lf 9597722763)) (node (lf 33538661720085) (lf 3624255516) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868569) (lf 8412634130898297126964) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 137999044558874) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 113258757996590) (lf 738678303980027936) (lf 84023517546408279848181766)) (node (lf 138551150198964) (lf 1135030259721961500) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699514015) (lf 1144050653250650166) (lf 140202699514015) (lf 140202699514015)) (node (lf 3277077) (lf 1130511271226540092) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 138547525812278) (lf 8191345251910836518950) (lf 85837127663780156267462668)) (node (lf 1646789) (lf 138546786975788) (lf 1646789) (lf 1646789)) (node (lf 13282196222757367775272) (lf 9298122896727891165262) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211591) (lf 8191048000041778364428) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 1026943869403299936) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781587041621250719886) (lf 1116991671687872558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941737) (lf 1022399588314824718) (lf 1941737) (lf 1941737)) (node (lf 3375481) (lf 828740400922951694) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 3342721) (lf 6789095454835348815892) (lf 1335431)) (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 712787) (lf 1144016568389681198) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 1130531059349127182) (lf 2056439) (lf 2056439))) (node (node (lf 43433863553039) (lf 1144001175697211422) (lf 8191102048734865047574) (lf 43433863553039)) (node (lf 93696104730989123407855654) (lf 1135006070465789980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 9298185932829023305780) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1130524463487221792) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393365) (lf 98965106638900) (lf 882793492458749984) (lf 12416393365)) (node (lf 13624713411) (lf 1035914782559289374) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 9371909862027747311674) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 1022431477776384068) (lf 3326241) (lf 3326241))) (node (node (lf 52228882882575) (lf 1135009369739460666) (lf 8560289152679581302844) (lf 52228882882575)) (node (lf 51132458688525) (lf 1008908577555300396) (lf 51132458688525) (lf 51132458688525)) (node (lf 13355938164704931299370) (lf 9298194958719975735382) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3342673) (lf 8560036924712169029644) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1613957) (lf 98965106622492) (lf 738671706910261268) (lf 1613957)) (node (lf 33538124849165) (lf 1144052852273938437) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482309) (lf 1035953265466703918) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 1022439171136667668) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 117656804573228) (lf 6936696432321592819738) (lf 1204243)) (node (lf 34638710399003) (lf 1026922976333217820) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620447) (lf 1144016568389681206) (lf 8523620447) (lf 8523620447)) (node (lf 8389599329) (lf 1044959919126413348) (lf 8389599329) (lf 8389599329))) (node (node (lf 102815008776331) (lf 1035926879268028468) (lf 6936723459416915230756) (lf 102815008776331)) (node (lf 8412634141899923931268) (lf 9371783745845017919518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971973) (lf 7896134317226884448332) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 1130531064717836382) (lf 3375413) (lf 3375413))) (node (node (lf 999887088878043286) (lf 1135019265209892940) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 121510062301325) (lf 1135020364117164076) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 9371981942711529554020) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 8117450174931155845132) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014184452) (lf 125353386082332) (lf 8560117993903508357140) (lf 79791760605869320014184452)) (node (lf 3959873587) (lf 3624239132) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 1144013269854765108) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 1022425977131155478) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 139646432804869) (lf 8191201130125690634266) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 1035941170838618140) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 1135024762163740726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178765) (lf 101161714040888) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569883) (lf 117656804573238) (lf 7674674288259443916838) (lf 51131384569883)) (node (lf 1646665) (lf 8486529181489698734110) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 9150611993433217990732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 8191020978444014092300) (lf 3473723) (lf 3473723))) (node (node (lf 15100813465) (lf 1035945568885194757) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929465414) (lf 1117019159478976556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 1022420478901846028) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 693632412101591054) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10403045515) (lf 86870478667806) (lf 6936669408524805292054) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 117653515911196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2040009) (lf 9371864822732938641460) (lf 2040009) (lf 2040009)) (node (lf 16712114409) (lf 1022438072027676698) (lf 16712114409) (lf 16712114409))) (node (node (lf 7895918115861830975622) (lf 123154362794030) (lf 747685503234785312) (lf 7895918115861830975622)) (node (lf 34638576082975) (lf 1135032458745249820) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144037465621381278) (lf 8265060181606887161914) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 1130517868296405052) (lf 3211543) (lf 3211543))) (node (node (lf 18144022454287) (lf 918836587491065914) (lf 882806686598283320) (lf 18144022454287)) (node (lf 1908937) (lf 927840484519739436) (lf 1908937) (lf 1908937)) (node (lf 16712016103) (lf 9371954909019137376334) (lf 16712016103) (lf 16712016103)) (node (lf 3342663) (lf 6936696424625011425292) (lf 3342663) (lf 3342663))) (node (node (lf 98967120789636) (lf 1117015861816655968) (lf 98967120789636) (lf 98967120789636)) (node (lf 1712209) (lf 112155286749230) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1022405085873045518) (lf 974965) (lf 974965)) (node (lf 3219847) (lf 999877188910563342) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 112159246352389) (lf 8117261028144852451348) (lf 1597579)) (node (lf 7046766629) (lf 1135033558256893957) (lf 7046766629) (lf 7046766629)) (node (lf 1728707) (lf 1144026463994478638) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1022405086275698708) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044522893318) (lf 98959536521221) (lf 7674674279463350894614) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 113254932594716) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 9371981916323250487348) (lf 68725987057741) (lf 68725987057741)) (node (lf 8523735135) (lf 1022408385884373028) (lf 8523735135) (lf 8523735135))) (node (node (lf 1515673) (lf 918833288956182580) (lf 999887084515213344) (lf 1515673)) (node (lf 1613893) (lf 9371756724247253647390) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 9298167921729048674362) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 1022431477910601798) (lf 3211559) (lf 3211559))) (node (node (lf 88521357615255) (lf 963882479503720524) (lf 999913472794427454) (lf 88521357615255)) (node (lf 51132458639373) (lf 1135009369000722476) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 9372081014206750490710) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 8117396131735627300876) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 102258473926661) (lf 747678906165018644) (lf 319495)) (node (lf 90673421238057828838834188) (lf 86865042718748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 1135033558256893998) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 1022405086409916438) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 123154362794028) (lf 8191075029336124031002) (lf 10134659219)) (node (lf 11584825526706189451290) (lf 1144016568389681180) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690001951) (lf 1035940071326974006) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326211) (lf 137999849865254) (lf 3326211) (lf 3326211))) (node (node (lf 102265185853578) (lf 1135006070465789957) (lf 6936804524210208047140) (lf 102265185853578)) (node (lf 98531217785703672605851654) (lf 9150503881753393463326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 9371873843126332932172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 6789041407241773760524) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 963883579015348302) (lf 1318945) (lf 1318945)) (node (lf 130306960629901) (lf 1117010363385823276) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 9372063008604333998182) (lf 8389501005) (lf 8389501005)) (node (lf 3359079) (lf 8191345237617185357836) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253509) (lf 136347495137285) (lf 882786895388983316) (lf 1253509)) (node (lf 12550824099) (lf 117653515894812) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 8264979113515059462196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 1044959918186889238) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931263069331460) (lf 98965106622510) (lf 1044919782925123610) (lf 10182836931263069331460)) (node (lf 33538661785629) (lf 1008923970718318620) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862871) (lf 1144037459110920246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 1022425979412856888) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477261) (lf 125353251864630) (lf 8117414160427787976742) (lf 33537319477261)) (node (lf 5436416069) (lf 9372080983420424912926) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 9298194953222417596492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309887) (lf 8117243009348296425484) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 1117010364392734806) (lf 11208532131) (lf 11208532131)) (node (lf 114912858300559) (lf 1144050653250650156) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 1022431474018287628) (lf 1958119) (lf 1958119)) (node (lf 3482023) (lf 6789122473134578204686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624369291) (lf 837756401035460638) (lf 6125039690877872898070) (lf 13624369291)) (node (lf 101716973625493) (lf 136347495284764) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867253129368) (lf 9371873829932193398836) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089211) (lf 1044959918455324698) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 126450682675205) (lf 8117315077937450762272) (lf 1253401)) (node (lf 69823216672815) (lf 1144040757645852700) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051153) (lf 9298077849736501100602) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326231) (lf 1130531062436134972) (lf 3326231) (lf 3326231))) (node (node (lf 34636831121431) (lf 963872583899070522) (lf 1044936275599540280) (lf 34636831121431)) (node (lf 630859) (lf 1116991671687872556) (lf 630859) (lf 630859)) (node (lf 136904835899593) (lf 9298194954321929224270) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 8191075021639542636556) (lf 3457357) (lf 3457357))) (node (node (lf 125356406513796) (lf 1135030260460388448) (lf 125356406513796) (lf 125356406513796)) (node (lf 12396576851988690042896) (lf 126450682740782) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 1130494775464869902) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 5903633724897170210836) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 675621312126959636) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1035953267681312868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448521) (lf 927843783054671918) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 1022425976594284558) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 1008893187010068510) (lf 6125057705276382412822) (lf 80999653353768227677749252)) (node (lf 9002839869819446395028) (lf 918833285130780700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154291384346) (lf 9371909858729212428340) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 8389501021) (lf 1130506871300915232) (lf 8389501021) (lf 8389501021))) (node (node (lf 3825410069) (lf 138546786975749) (lf 8117396142730743578656) (lf 3825410069)) (node (lf 1548473) (lf 1008893184392396830) (lf 1548473) (lf 1548473)) (node (lf 6510321745) (lf 9298086856935755857978) (lf 6510321745) (lf 6510321745)) (node (lf 3490077) (lf 138002668585022) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 1026922978682372154) (lf 990895278289043516) (lf 17044242358287)) (node (lf 13893198019) (lf 123151745204268) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 8486511197877514797142) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 738667308863750156) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106501) (lf 2953019397) (lf 720657308400746516) (lf 106501)) (node (lf 3959791659) (lf 1144040758250029158) (lf 3959791659) (lf 3959791659)) (node (lf 14832787605) (lf 1008923970718318638) (lf 14832787605) (lf 14832787605)) (node (lf 9224480056518695862450) (lf 1130506870495608852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113260302033030) (lf 9060139052) (lf 990874387568115734) (lf 113260302033030)) (node (lf 11511308765289750265880) (lf 136347495350300) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980386013) (lf 927843783054671926) (lf 16980386013) (lf 16980386013)) (node (lf 140204511772910) (lf 137999715647524) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1946378251) (lf 1008905279020367877) (lf 7674737335355692335136) (lf 1946378251)) (node (lf 11953940561512800755716) (lf 1116979577059983390) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811075) (lf 9371972912422530613306) (lf 811075) (lf 811075)) (node (lf 3506477) (lf 1022438075651555408) (lf 3506477) (lf 3506477))) (node (node (lf 122606352326799) (lf 1026932874287022156) (lf 8191345269503022563398) (lf 122606352326799)) (node (lf 121510062301387) (lf 1026932871938015276) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 9150621011627589025888) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 8560136003903971360780) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 112159246352412) (lf 6936804515414115024916) (lf 1630343)) (node (lf 11142328850567594852366) (lf 1008893184392282140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14967038163) (lf 918833285130797108) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 828744801452490774) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 126452897726508) (lf 8117315074638915878938) (lf 12013723795)) (node (lf 1126003273486450842) (lf 1035940071326973980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523604055) (lf 1026933971449659446) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 1130517866820010022) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477275) (lf 1144013270459334708) (lf 936838887815757860) (lf 33537319477275)) (node (lf 127008023044291) (lf 8265105202209998159902) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 9371909871923351961676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211577) (lf 6124985642184786214924) (lf 3211577) (lf 3211577))) (node (node (lf 87046200935750735069642768) (lf 1117005966346223694) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854107422429315212) (lf 1117015860944044076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 1022399588180606988) (lf 1941709) (lf 1941709)) (node (lf 3178857) (lf 5682272792713718054926) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006739467) (lf 138546786828295) (lf 1044916484390240276) (lf 1006739467)) (node (lf 33538930286629) (lf 138546786959388) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101255881) (lf 7600977391653600460852) (lf 15101255881) (lf 15101255881)) (node (lf 17114783975) (lf 1022420479841370138) (lf 17114783975) (lf 17114783975))) (node (node (lf 84022336846697872777953286) (lf 102263641554990) (lf 8191345245313766752282) (lf 84022336846697872777953286)) (node (lf 16980091067) (lf 1026943867054456860) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 1135033558256894006) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 1044959920468590648) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569877) (lf 136348502523958) (lf 999890383050096678) (lf 51131384569877)) (node (lf 1646791) (lf 117653515911212) (lf 1646791) (lf 1646791)) (node (lf 1908841) (lf 8412679181188222074958) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 693631312589963276) (lf 3260741) (lf 3260741))) (node (node (lf 8338730055520019054755) (lf 1144031962157006934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131406606491791) (lf 927840484519739438) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 1044959917515800588) (lf 17114718415) (lf 17114718415)) (node (lf 3506547) (lf 747675607630135310) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 8559964871516177481748) (lf 1335429)) (node (lf 126455045701766) (lf 1135032459349426276) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206729) (lf 1035930175722176558) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 1022439170734014478) (lf 2007267) (lf 2007267))) (node (node (lf 112159649513604) (lf 1116979578067157022) (lf 747680005676646422) (lf 112159649513604)) (node (lf 34638441930775) (lf 1026919677798285340) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 9298167918430513791028) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1022425977802244128) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393367) (lf 139646903238702) (lf 8117414157129253093408) (lf 12416393367)) (node (lf 12617973920) (lf 86865042849822) (lf 12617973920) (lf 12617973920)) (node (lf 15101321437) (lf 8486466146488078221370) (lf 15101321437) (lf 15101321437)) (node (lf 3211553) (lf 127558583386174) (lf 3211553) (lf 3211553))) (node (node (lf 52228882915343) (lf 1116994971229945914) (lf 8117504244514963456060) (lf 52228882915343)) (node (lf 51132727140427) (lf 139646432886828) (lf 51132727140427) (lf 51132727140427)) (node (lf 811083) (lf 9298185951520720978006) (lf 811083) (lf 811083)) (node (lf 3211601) (lf 7305658327697637818380) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 9060073500) (lf 8191075026037589147668) (lf 1155205)) (node (lf 12550758563) (lf 1144050653250650117) (lf 12550758563) (lf 12550758563)) (node (lf 2007237) (lf 1117015860944044078) (lf 2007237) (lf 2007237)) (node (lf 8121131061) (lf 1022425976996937748) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731789) (lf 112155286667269) (lf 8191345243114743496726) (lf 2214731789)) (node (lf 16711622809) (lf 927843783054671900) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1035930175722176566) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 1130517866685792292) (lf 8523849849) (lf 8523849849))) (node (node (lf 3959644171) (lf 1026919680013271092) (lf 8191345248612301635616) (lf 3959644171)) (node (lf 125907840344261) (lf 8486340030305348829214) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 9298276008120105762874) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 1022439175968505948) (lf 3440943) (lf 3440943))) (node (node (lf 122606218043535) (lf 1117004866700378188) (lf 122606218043535) (lf 122606218043535)) (node (lf 121509793849485) (lf 1008919572671741996) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 9372063005305799114848) (lf 2056363) (lf 2056363)) (node (lf 3318163) (lf 990868890009976844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598033) (lf 123154362794012) (lf 7674674278363839266836) (lf 598033)) (node (lf 3691421747) (lf 1144001175226662940) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 1035926877187260468) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 124804636590102) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 138546786959365) (lf 8117396139432208695322) (lf 7748434236364146507923)) (node (lf 1548349) (lf 963883575726948380) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 1008923970718318646) (lf 8523603999) (lf 8523603999)) (node (lf 3260681) (lf 1044959919260631078) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 112159246352438) (lf 6936804525309719674918) (lf 51129237069845)) (node (lf 8486466154191170060422) (lf 9150593953745941037086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164750401552) (lf 1144027564110495822) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535523106831) (lf 1117018059967332396) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 8117243010447808053262) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10403029131) (lf 139647037456412) (lf 8191345242015231868948) (lf 10403029131)) (node (lf 64324987297813) (lf 102258474074140) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843401) (lf 8486421107193269551156) (lf 1843401) (lf 1843401)) (node (lf 8121032761) (lf 1022424877887946778) (lf 8121032761) (lf 8121032761))) (node (node (lf 87421443301523) (lf 117656670355502) (lf 7674584212968361459744) (lf 87421443301523)) (node (lf 34638576148527) (lf 1144037459110920220) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621446862) (lf 1144052852273938486) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293461) (lf 1022425979681292348) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 139646903238710) (lf 846777889176649784) (lf 85837127663781805736230924)) (node (lf 15638012101) (lf 139646432821292) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757233557544) (lf 9371909873022863589454) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227975) (lf 8559982881516640485388) (lf 3227975) (lf 3227975))) (node (node (lf 88253503491431971867082756) (lf 1035951066443415557) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297806) (lf 1135006070465789998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941713) (lf 1130485979371716622) (lf 1941713) (lf 1941713)) (node (lf 3424633) (lf 846754799432466446) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 9059926021) (lf 6936669407425293664276) (lf 1597575)) (node (lf 3825541159) (lf 1144039658738401380) (lf 3825541159) (lf 3825541159)) (node (lf 680003) (lf 963882476215304238) (lf 680003) (lf 680003)) (node (lf 2023651) (lf 1022399588717477908) (lf 2023651) (lf 2023651))) (node (node (lf 43433863667727) (lf 1144001175831429150) (lf 8560036930209727168534) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 1144013269854748700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 9371972909123995729972) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 1022439171941974048) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253525) (lf 837768495663366196) (lf 891800691847708704) (lf 1253525)) (node (lf 13624729795) (lf 6862999530218191224862) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8412724206189379584058) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 1022438074846249028) (lf 3195173) (lf 3195173))) (node (node (lf 52231030431767) (lf 1144016568860000314) (lf 999906875724562494) (lf 52231030431767)) (node (lf 51132727140421) (lf 1026922976333217836) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 9371981935014948159574) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 6936804511016068513804) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 3624108037) (lf 8560027921910960783380) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1144052852743716988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14832672917) (lf 1135032458745249838) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 1044959918052671508) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 123151745122309) (lf 720660606935629850) (lf 1543675923)) (node (lf 11584834534455804051498) (lf 1035930175722176540) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338079) (lf 927853678659469366) (lf 6510338079) (lf 6510338079)) (node (lf 211114555015264) (lf 1022418281623388198) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 837756402512576650) (lf 1035926879402246196) (lf 747687702258040868) (lf 837756402512576650)) (node (lf 1630279) (lf 7896125284738862252062) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 8265069198701746569292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 5460875833932270125068) (lf 3424565) (lf 3424565))) (node (node (lf 999887088878043278) (lf 1135019265344110668) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 130306155323533) (lf 1144027563506122796) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 9298276031209849946212) (lf 8389501029) (lf 8389501029)) (node (lf 3457381) (lf 8117459182130410602508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1106053) (lf 126450682527749) (lf 846758097967349780) (lf 1106053)) (node (lf 12550840499) (lf 102258474057756) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 7527109350565335220276) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 1022431474689376278) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182728842672787832836) (lf 139646903238700) (lf 936833390257618970) (lf 10182728842672787832836)) (node (lf 33539064438813) (lf 1117005965339246620) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364353055) (lf 1026943867054456886) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195149) (lf 124806918291512) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 123151745204229) (lf 8117396146029278461990) (lf 18143888187405)) (node (lf 4899528773) (lf 9371972897029367824414) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 9298185946023162839116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506491) (lf 5903633720499123699724) (lf 3506491) (lf 3506491))) (node (node (lf 123156108132504) (lf 1035945571099918422) (lf 123156108132504) (lf 123156108132504)) (node (lf 100949364644900102929465358) (lf 1135033558256893996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 124803965501452) (lf 8523735119) (lf 8523735119)) (node (lf 3506539) (lf 8117261024846317568014) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11476787339) (lf 810734803271188510) (lf 693636810148102166) (lf 11476787339)) (node (lf 101716973740181) (lf 123151745138716) (lf 101716973740181) (lf 101716973740181)) (node (lf 2039961) (lf 7896134304032744914996) (lf 2039961) (lf 2039961)) (node (lf 16712016057) (lf 1130524463084568602) (lf 16712016057) (lf 16712016057))) (node (node (lf 963853893275631750) (lf 125351036829701) (lf 7231871362397781671968) (lf 963853893275631750)) (node (lf 69823216705583) (lf 1144039658134208540) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918370892693662) (lf 8412634134196832010298) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227927) (lf 1022438074309378108) (lf 3227927) (lf 3227927))) (node (node (lf 34636831121435) (lf 918836587625283642) (lf 936849882932035640) (lf 34636831121435)) (node (lf 1663051) (lf 963869282075574316) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 9298185947122674466894) (lf 15638257865) (lf 15638257865)) (node (lf 3375437) (lf 720652910354235404) (lf 3375437) (lf 3375437))) (node (node (lf 125355399856260) (lf 1117015861950873696) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412365) (lf 113254932594734) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 1130491476929937422) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 8117459183229922230286) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335443) (lf 126452897726469) (lf 8191048004439824875540) (lf 1335443)) (node (lf 7046897705) (lf 1135033558861054054) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 963883575726948398) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 1022407285298987028) (lf 2056371) (lf 2056371))) (node (node (lf 113810124955787) (lf 98964972404780) (lf 8117396137233185439766) (lf 113810124955787)) (node (lf 66524279136309) (lf 117653515976732) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 9298276004821570879540) (lf 53332555702301) (lf 53332555702301)) (node (lf 8523735103) (lf 1022418281489170468) (lf 8523735103) (lf 8523735103))) (node (node (lf 1269787) (lf 918833289090400308) (lf 1044923081460006944) (lf 1269787)) (node (lf 55530505150531) (lf 837756396002263070) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101206689) (lf 9371954898024021098554) (lf 15101206689) (lf 15101206689)) (node (lf 3309863) (lf 1022438074980466758) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615247) (lf 1008918473160097797) (lf 999920069864292414) (lf 88521357615247)) (node (lf 100344237589254090412032012) (lf 1144016568389681196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941675) (lf 8486529217773582450784) (lf 1941675) (lf 1941675)) (node (lf 3539287) (lf 846753699920838668) (lf 3539287) (lf 3539287)))) (node (node (node (lf 581639) (lf 102263507337244) (lf 7231871355800711905300) (lf 581639)) (node (lf 11068532865973856010252) (lf 837756396002066460) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 52232641372183) (lf 1135043453861691438) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 1130491477466808342) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 125351036813317) (lf 6125057707475405668378) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 927853678659469340) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701903) (lf 1117004865827602486) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 1022424878693253158) (lf 3416479) (lf 3416479))) (node (node (lf 102264984453258) (lf 1135006071070359604) (lf 828752495550857252) (lf 102264984453258)) (node (lf 98531217821732469624815622) (lf 9371864810638310735902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598382910851810972958756) (lf 8265105227498765598796) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424567) (lf 7674485122781442850828) (lf 3424567) (lf 3424567))) (node (node (lf 53328528793629) (lf 1008919575289135182) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854109071898132676) (lf 1135024762163740716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 9372081023002843512934) (lf 8389500973) (lf 8389500973)) (node (lf 3408231) (lf 8560280119092047478796) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646725) (lf 136348368306204) (lf 891794094777942036) (lf 1646725)) (node (lf 12550824083) (lf 123151745122332) (lf 12550824083) (lf 12550824083)) (node (lf 1843415) (lf 8486340042399976734772) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 1022405086678351898) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 8925921326) (lf 8117450182627737239578) (lf 12147957909)) (node (lf 68723570810925) (lf 1035945568885194780) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162911) (lf 1035953265466703926) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 1130512370469748792) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521677) (lf 126450682740741) (lf 882796790993633318) (lf 51129505521677)) (node (lf 7047028805) (lf 98959536537644) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 9298276018015710412876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 5903651734897633214476) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 1135024762163740677) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945543) (lf 1144052852273938476) (lf 122609573945543) (lf 122609573945543)) (node (lf 2089199) (lf 990868890479984652) (lf 2089199) (lf 2089199)) (node (lf 3359091) (lf 720654009865863182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7453250302387237781643) (lf 837756401169678366) (lf 6789122477532624715798) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 138546786975772) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376103963) (lf 8265105214304626065460) (lf 6376103963) (lf 6376103963)) (node (lf 2056379) (lf 1022407286104293408) (lf 2056379) (lf 2056379))) (node (node (lf 1677910037) (lf 126452897726510) (lf 8560036935707285307424) (lf 1677910037)) (node (lf 69823216672799) (lf 1135043453861691420) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690051105) (lf 9371864826031473524794) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162395) (lf 124807723647038) (lf 3162395) (lf 3162395))) (node (node (lf 52229017165847) (lf 1008908577555300357) (lf 8117504242315940200504) (lf 52229017165847)) (node (lf 647243) (lf 1135006070465789996) (lf 647243) (lf 647243)) (node (lf 16712016073) (lf 9371981930616901648462) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 8560009903114404757516) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 1144037459580928096) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502292496) (lf 136347495350318) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974931) (lf 1022418280012775438) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 6051207677487115059220) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7231799298206673846292) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1117018059967332357) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206735) (lf 963872580610506798) (lf 15101206735) (lf 15101206735)) (node (lf 13651122103079349665842) (lf 1130512367651176462) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000833945388945089052676) (lf 1035914782559158277) (lf 6936714444521079078934) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 927840484519739420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154291318810) (lf 8412724202890844700724) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 8389369917) (lf 124805307678752) (lf 8389369917) (lf 8389369917))) (node (node (lf 3825475609) (lf 138547391594542) (lf 8560118000500578123808) (lf 3825475609)) (node (lf 12685090977) (lf 1026907583170314270) (lf 12685090977) (lf 12685090977)) (node (lf 53332555735073) (lf 9371873833230728282170) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522845) (lf 138003473989694) (lf 3522845) (lf 3522845))) (node (node (lf 34636696870935) (lf 1035930177802911802) (lf 999902477678002236) (lf 34636696870935)) (node (lf 13893197963) (lf 125351036895276) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 9150593984532266614870) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 7231862344203410636812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 172037) (lf 8925839388) (lf 7305631310497920057364) (lf 172037)) (node (lf 3020251147) (lf 1135043453861691397) (lf 3020251147) (lf 3020251147)) (node (lf 1810629) (lf 1117010363385823278) (lf 1810629) (lf 1810629)) (node (lf 2007157) (lf 124804502372372) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 102258474057733) (lf 8117459187627968741398) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 138546787041308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218701) (lf 963872580610506806) (lf 139103322218701) (lf 139103322218701)) (node (lf 140204511772894) (lf 1022424878559035428) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 3959660571) (lf 1008905281503756340) (lf 8117459193125526880288) (lf 3959660571)) (node (lf 112713432342723) (lf 1134993975837900830) (lf 112713432342723) (lf 112713432342723)) (node (lf 811043) (lf 9150620990736868098106) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 1022439175163199568) (lf 3522861) (lf 3522861))) (node (node (lf 87421577519247) (lf 1035940071326973957) (lf 8191345275000580702288) (lf 87421577519247)) (node (lf 114912724082829) (lf 1117004865827602476) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 9298194964217533874272) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 882782497342472204) (lf 3490139) (lf 3490139)))) (node (node (node (lf 139271) (lf 113258757996572) (lf 828743699457835028) (lf 139271)) (node (lf 11142328850567594819598) (lf 1035914782559158300) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967038151) (lf 927840484519755828) (lf 14967038151) (lf 14967038151)) (node (lf 2007221) (lf 1022418280549646358) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 136347495268357) (lf 8560036932408750424090) (lf 14161207443)) (node (lf 1126003273486385306) (lf 1117004865827602460) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6376054815) (lf 1117005965339246646) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1022438072832983078) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521691) (lf 102263507337270) (lf 999889283538468900) (lf 51129505521691)) (node (lf 127008023109831) (lf 9371909846634584522782) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 8412724216084984234060) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227961) (lf 6789068428839538032652) (lf 3227961) (lf 3227961))) (node (node (lf 10625756950164884652056) (lf 1135020364117164037) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8707854109071898083468) (lf 1135030259721961516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 1022401787203895308) (lf 16980484325) (lf 16980484325)) (node (lf 3211625) (lf 5903633721598635327502) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1812045835) (lf 138547525812252) (lf 7305793440084505690132) (lf 1812045835)) (node (lf 33538930286613) (lf 139646432804892) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711950551) (lf 7896125296833490157620) (lf 16711950551) (lf 16711950551)) (node (lf 17114783959) (lf 1130506870898262042) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517438318590189256710) (lf 112159112134702) (lf 8560280126788628873242) (lf 84023517438318590189256710)) (node (lf 139100906021045) (lf 1035951066443415580) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976598687) (lf 1144040757645852726) (lf 122609976598687) (lf 122609976598687)) (node (lf 3195157) (lf 138001326260284) (lf 3195157) (lf 3195157))) (node (node (lf 51131384569869) (lf 138546787041285) (lf 1044926379994890278) (lf 51131384569869)) (node (lf 15638012103) (lf 125351036829740) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 8486466157483194499150) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 7674539165976971395084) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 1026943867054456837) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 963869282075574318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958121) (lf 1022398488803180558) (lf 1958121) (lf 1958121)) (node (lf 3539315) (lf 8117315068041846112270) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 5903651739295679725588) (lf 1138823)) (node (lf 15436406918) (lf 1135032459483644004) (lf 15436406918) (lf 15436406918)) (node (lf 1008921229322191048) (lf 1116994970222805038) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 1130525561790906382) (lf 2007251) (lf 2007251))) (node (node (lf 13691363460) (lf 1134993976442454046) (lf 7674593214670058078230) (lf 13691363460)) (node (lf 31339772698647) (lf 1035926877187244060) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 9371954894725486215220) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1022431475360464928) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253527) (lf 139647037456430) (lf 8191201133424225517600) (lf 1253527)) (node (lf 4765294659) (lf 837756396002197534) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 9150548933142830039098) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 138004279394366) (lf 3244321) (lf 3244321))) (node (node (lf 52231030431771) (lf 1135009369000722437) (lf 8191345264005464424508) (lf 52231030431771)) (node (lf 51132458688581) (lf 927843783054671916) (lf 51132458688581) (lf 51132458688581)) (node (lf 811051) (lf 9371972927815693402198) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 7674593209172499939340) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 98964972404764) (lf 6125057704176870785044) (lf 1220741)) (node (lf 12550758539) (lf 1144050653720461432) (lf 12550758539) (lf 12550758539)) (node (lf 1613973) (lf 1135030259721961518) (lf 1613973) (lf 1613973)) (node (lf 8389566565) (lf 1022431474555158548) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 112159246352428) (lf 6125039693076896153626) (lf 5435957261)) (node (lf 136351858458776) (lf 963872580610506780) (lf 136351858458776) (lf 136351858458776)) (node (lf 6510338135) (lf 1116994970222805046) (lf 6510338135) (lf 6510338135)) (node (lf 8523849825) (lf 1022438072698765348) (lf 8523849825) (lf 8523849825))) (node (node (lf 85231410240267290920763402) (lf 1026919680147488820) (lf 8560280130087163756576) (lf 85231410240267290920763402)) (node (lf 15369576645) (lf 9150422816960100646942) (lf 15369576645) (lf 15369576645)) (node (lf 1859747) (lf 9372062984415078187066) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 1044959922884509788) (lf 3457327) (lf 3457327))) (node (node (lf 720663361889681550) (lf 1117004866834595916) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 121510062301381) (lf 1026933971449659436) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 9372081019704308629600) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 999876089398935564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 125351036682245) (lf 8117396136133673811988) (lf 598041)) (node (lf 3959857203) (lf 3087368220) (lf 3959857203) (lf 3959857203)) (node (lf 16577650839) (lf 1116991671687888948) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 137998776123414) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 138547391594540) (lf 846761396502233114) (lf 1220629)) (node (lf 33539064504365) (lf 1008919572671741980) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 1035945568885194806) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 1022420481854636088) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 113258757996598) (lf 828753595062485030) (lf 33537051025421)) (node (lf 8486466157489772093574) (lf 9298167906335885885470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 9371954907919625748556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 7674512144379207122956) (lf 3391803) (lf 3391803))) (node (node (lf 10805829785) (lf 1008923973335646294) (lf 10805829785) (lf 10805829785)) (node (lf 52232238784527) (lf 1135032458745249836) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 1022408384273760268) (lf 8523735143) (lf 8523735143)) (node (lf 3391851) (lf 8191029986742780477454) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11476770955) (lf 86870478651422) (lf 5903651740395191353366) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 112155286683676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2040033) (lf 9150503893848021368884) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 1022425977399590938) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 118208171548823) (lf 117656804573230) (lf 8117306070738196004896) (lf 118208171548823)) (node (lf 34638576148511) (lf 1035953265466703900) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926440472734) (lf 7600977394952135344186) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326229) (lf 1130512370738184252) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 139647037456438) (lf 8117414170323392626744) (lf 1302559)) (node (lf 1712329) (lf 98959670804524) (lf 1712329) (lf 1712329)) (node (lf 15638257893) (lf 9150593980134220103758) (lf 15638257893) (lf 15638257893)) (node (lf 3260743) (lf 6125039685380314759180) (lf 3260743) (lf 3260743))) (node (node (lf 88255274378863047984037892) (lf 1035951068523839584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 1144013269854748718) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 1022401787338113038) (lf 1908945) (lf 1908945)) (node (lf 3449251) (lf 8117414147233648443406) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 9060057093) (lf 693635710636474388) (lf 1204363)) (node (lf 7046766631) (lf 1117019159478976517) (lf 7046766631) (lf 7046766631)) (node (lf 679955) (lf 1008918473160097838) (lf 679955) (lf 679955)) (node (lf 2023635) (lf 1022401787740766228) (lf 2023635) (lf 2023635))) (node (node (lf 81605370651179753903570950) (lf 8925855788) (lf 6936804516513626652694) (lf 81605370651179753903570950)) (node (lf 93696104703966975552176150) (lf 102258474139676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 9150620987438333214772) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1130525562998865952) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 837768495797583924) (lf 936836688792502304) (lf 12416458905)) (node (lf 14161600707) (lf 8264952079822667284510) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 8486511182484352008250) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 1022439174357893188) (lf 3309861) (lf 3309861))) (node (node (lf 52231030431759) (lf 1144016568994218042) (lf 999907975236206654) (lf 52231030431759)) (node (lf 44535388872717) (lf 1035930175722176556) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 9298276023513268551766) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 828739301411323916) (lf 3424599) (lf 3424599)))) (node (node (node (lf 122887) (lf 8925921308) (lf 6789149498030877360148) (lf 122887)) (node (lf 11068532865973856059428) (lf 1144052852877934716) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098999269451923604) (lf 1144039658134208558) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 1022401787874983958) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 123154228576300) (lf 7674566195271317061658) (lf 1812111379)) (node (lf 11584834534455804051482) (lf 1116994970222805020) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690001999) (lf 963882476215304246) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 1130506871703568422) (lf 3195139) (lf 3195139))) (node (node (lf 86871821664394) (lf 1116991672560844852) (lf 8191102056431446442020) (lf 86871821664394)) (node (lf 56630687948871) (lf 8265060166213724373022) (lf 56630687948871) (lf 56630687948871)) (node (lf 64328208785445) (lf 9150512914241415659596) (lf 64328208785445) (lf 64328208785445)) (node (lf 3473717) (lf 5903597691702104670220) (lf 3473717) (lf 3473717))) (node (node (lf 999887088878010510) (lf 1144026463994478597) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 121509793800333) (lf 1008923970718318636) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 9372081021903331885156) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 8117504218126684389388) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253511) (lf 126452763508764) (lf 8117414150532183326740) (lf 1253511)) (node (lf 12148170915) (lf 112155286667292) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 7600896326860307644468) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 1022438071759241238) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 139647037456428) (lf 990876586591371290) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 1135020364117164060) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 1117015860944044086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 138001057824824) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 123154228576310) (lf 8560118003799113007142) (lf 33537319477269)) (node (lf 5436416071) (lf 9298275992726942973982) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 9371972922318135263308) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 6124994649384040972300) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 1117010363385823237) (lf 1335331) (lf 1335331)) (node (lf 100949364644899552838074382) (lf 1144040757645852716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 1022424876948422668) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 8191048001141289992206) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13624270987) (lf 86870344515614) (lf 7674539171474529533974) (lf 13624270987)) (node (lf 103915996995733) (lf 125351036829724) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950537) (lf 9150512901047276126260) (lf 16711950537) (lf 16711950537)) (node (lf 1121531563521933496) (lf 1022439171539320858) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 963857191877664902) (lf 125353251864622) (lf 7305658338692754096160) (lf 963857191877664902)) (node (lf 69823216705567) (lf 1117019159478976540) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144036915261587614) (lf 8486421110491804434490) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3277079) (lf 1130524465366270012) (lf 3277079) (lf 3277079))) (node (node (lf 52229017165851) (lf 927843786880041018) (lf 990893079265787960) (lf 52229017165851)) (node (lf 5302231115) (lf 1008905279020367916) (lf 5302231115) (lf 5302231115)) (node (lf 16712016101) (lf 9371972923417646891086) (lf 16712016101) (lf 16712016101)) (node (lf 3391821) (lf 7674566187574735667212) (lf 3391821) (lf 3391821))) (node (node (lf 1026919682161262724) (lf 1135030259721961477) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632502292552) (lf 117653515976750) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958547) (lf 1022407284896333838) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 8117504219226196017166) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597587) (lf 138547525812229) (lf 6125039689778361270292) (lf 1597587)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 1117005965339246638) (lf 1810643) (lf 1810643)) (node (lf 1859795) (lf 1022408384810631188) (lf 1859795) (lf 1859795))) (node (node (lf 86871016292486) (lf 98959536521223) (lf 846759197478977558) (lf 86871016292486)) (node (lf 11511025036863824265240) (lf 123151745204252) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057693) (lf 9372062981116543303732) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523604031) (lf 1022420480512458788) (lf 8523604031) (lf 8523604031))) (node (node (lf 32437673631771) (lf 927840488345157684) (lf 7305793446681575456800) (lf 32437673631771)) (node (lf 55530505183301) (lf 918821190502891550) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 8486529196882861523002) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 1130524466037358662) (lf 3375405) (lf 3375405))) (node (node (lf 122606352326811) (lf 1008918475643289676) (lf 1044956066809086014) (lf 122606352326811)) (node (lf 100344827939109294114947084) (lf 927853678659469356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958115) (lf 9150612004428334268512) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 7674692288364302270476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171591) (lf 102263641554972) (lf 7674593213570546450452) (lf 1171591)) (node (lf 34637770743847) (lf 918821190502694940) (lf 34637770743847) (lf 34637770743847)) (node (lf 12618104422856248672326) (lf 1144050653250650158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072821) (lf 1022407285433204758) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 125353251864620) (lf 8117306067439661121562) (lf 12013707411)) (node (lf 103916399648923) (lf 963882476215304220) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332689936415) (lf 1135019264605519926) (lf 53332689936415) (lf 53332689936415)) (node (lf 3482023) (lf 1022425978204897318) (lf 3482023) (lf 3482023))) (node (node (lf 837756402512576650) (lf 1135006071204577332) (lf 8117396144929766834212) (lf 837756402512576650)) (node (lf 118211393167559) (lf 7896134291938117009438) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 8486466156383682871372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 8117206980551277395980) (lf 3473719) (lf 3473719))) (node (node (lf 53328528777241) (lf 1035941170838618117) (lf 53328528777241) (lf 53328528777241)) (node (lf 8117504253868195217548) (lf 1144031961552699436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 9372081032898448162936) (lf 7315497005) (lf 7315497005)) (node (lf 3424615) (lf 5903624714399380570126) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 136348502523932) (lf 936830091722735636) (lf 1646745)) (node (lf 837768498751226002) (lf 125351036813340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761481) (lf 9150422829054728552500) (lf 1761481) (lf 1761481)) (node (lf 17114800375) (lf 1130491477735243802) (lf 17114800375) (lf 17114800375))) (node (node (lf 810731505810817156) (lf 9060139054) (lf 8117459189826991996954) (lf 810731505810817156)) (node (lf 68723570810909) (lf 1117010363385823260) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 1135032458745249846) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 1022431476971077688) (lf 3211535) (lf 3211535))) (node (node (lf 51131384602653) (lf 126452763508790) (lf 891803990382592038) (lf 51131384602653)) (node (lf 7047094345) (lf 3624255532) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 9372062994310682837068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 114912858267791) (lf 98959670804526) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 1022438071088152588) (lf 1958095) (lf 1958095)) (node (lf 3391859) (lf 7674566188674247294990) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 918821194462494750) (lf 720658407912374294) (lf 1155085)) (node (lf 6936804533563976614036) (lf 139646432821276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241804363) (lf 8486466143189543338036) (lf 6241804363) (lf 6241804363)) (node (lf 2072701) (lf 1022408385615937568) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 136347495284741) (lf 828750296527601696) (lf 2214797335)) (node (lf 69823216607263) (lf 1144050653250650140) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510338129) (lf 7896134307331279798330) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 124807857881150) (lf 3375389) (lf 3375389))) (node (node (lf 34636831121423) (lf 1008908580038639674) (lf 8560280143281303289912) (lf 34636831121423)) (node (lf 13893214411) (lf 1144013269854748716) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 9298276019115222040654) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539277) (lf 6125057699778824273932) (lf 3539277) (lf 3539277))) (node (node (lf 56628540203047) (lf 1144037459715145824) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502259728) (lf 138546787041326) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 1130504671069667342) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 6124994653782087483412) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p31801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493c39851d586fe0ef2398c23f1632495c39891d5193a1abc645928324e54756398823f1632495c8de87a10d7a201c93947318cfa1cc48ea8c9c8e6308fc58c85d7041e495c3578c8b16f608842de9273100e1af43d0924506fa31dc26c8c8108261cc2940c36d00c149ce11f8b190bae495c930d1ef189d49163d087cf2489494e2d985cb0b8e31bc5bd8c9106f60884928c5210b2546f62548c6f237a2a42924c5650be108fe94585d724ae313c32b86a1100e1af43d0823f2492322c33e86af193a0b949395249841e495c27084dd18ee32041be8413090508fe11f916b891a492492846fd8fe21bf2795c7110d9b1b3402947478fd21d1a11fc2e524a1083e10785dd24c2083e64f925325023274933925717d6175c9478f2b233a0bfc58c81d10a3e0fcc205840718de31dc1bd85bb041e45ac11f82410b260f543e787f90f054a3e94092508e971eb43a547318e621212946c4130881494e5f592530cfa499464f928b85f6313a362c6c50e3d4a262e285f0a4a7499c92b8b7b152224dc929838b0106023c7d75283900e1af43d0873125054a1e33e9264a50b18641615283891a121c1bd9252a503499c93fc4a524fb0b94924527b8fa6164a351c5dd0d45492633e86930d221674924527985fe2faa3fbc6bd0fed49de0418fbaa4eb0cc41de5271900a1e7a933d27124ce19f4939c63f083949c61729266a4df017c0ea526d8b86177c2f8526b8cfa4752933cc9d191619f43579266a4d3030c07c5267993e49962ee86a8883b170c347441b8836107401152638cfa1aaa165c67d0595497e17c81ff2119495e92f9257193e12b4930c67d0d51497e92f8c8124ae327c2f284c318ed497e92b8c9f095a19f433386a6a4bb19f4353525b880e0fb292cc40707dd495e2628c81096611746454385870e0e1401152558a461552929c4a318dd492e33386a2a473170c91c49398a5614bc105420f841e08b449c8208a48b120c3008592a47b0e7c91187750c020b1e36287cd0b25083e2ea837d16f6083c64882c70b72148416682e5193a2a445f5862f093208848d9c6890b261fd440287cc841f0b1c2ea837d099219f410781fd127214a42e085b1247a325c8d985230ca60b2c08e807b249615942a987bd0d7a1e843218487248a494664e924f89322a42925c37d247a170410785f1079224e41728c9d04161abc0108c8b08160e2291ec5c1059a2dec107856f0be20fcc1728c9d15222fac2de86af09320884645840b18de020c1cf823906271df43d78724858f0df42648b7b0cfa24e4163831323660b0a163c67d0b8617142e08c9d18de324424a923d058e047424343138a5619f41be84c916f60f2410789370b62492c64e86af1916493408e807b249e32442b785f108160e24010831303e6151a927c67d127224dc16181e104ba49046378495247a121a926c67d058d48f631785b90f3e1b143fa923d0d11492e33e868f2493184416152478c7e1a3a360c6c10f4d491633e848d0d19490e3fc87a0a4830e0c1c08022a3c347843d0523f803e04da91ec2e1152148be9178808a47714b429780228ef71f6c3bd52398cfa18fc172868e8e63048454846c38d861cc291bc5530e5b1cb4917c7ef0f7d083e5f5820f0bba327a8dcd1b90b2548a619b8554a4431f043ed8798841f24e491084c918ee178c107446588ca0182910d2210bbe31da910c37d244207842e681fd0bb6325c291865316f60884917922918be17342d285a105ca0b2c64e8a91023a12642de9235890e48ce2c987a524631f6c3e95229859a48a4548522f844217349158c5f05ea48b6350880b0d7e1cbc121522b8b4a1684161522984520bd409391dda3ba1a82913c22904a60af2912c4a50c7e1a32911c483073e1e7c4028774a44324e42ed820aa43f1da43e2521d8f3e20143fa521b8fb61cba90cc72f0fb6202a90bc2a500a61d24366c7d90d990a26188834a83ef00c40ed81f684ff09fc3088288a42b1b9c909c7f30e19030605681c2817f030405f8624a4230954161520f888a1124312520d805e044c030520b83b607d2904c64705050c56022831506fe0d22903c5290a5a0cca892d11506b2447288fd11f06ae0d54890511fa24a0d6c88f520580860182901c0bd01bd115605e811301bd114622a84510c494806022836700c147fe295867b0cca1892044c02d01111c563f98714841b010c0ed820ca3fb010c10747698fe21da28fdc74d0eaa1b1436087f50f4e121424385f70b061a228edc37b024e476c8fcc6c50e9a1e7c8fbc2bb23eb181424451db8dfe1dd48ed8168a3e719e42e3863d0d1d47c61568060a3df195c17e86a0a3db0dc403051eb8fc21fbc3a851e98e421de48f3d1c50b220e828f2c0831f71478e402874ca3c31af440351df87ea0ddc1cf51c58b7e47128eed1c90571470629086330b7247028edc50b073d476612a8286a3af14a42a151d5858a0b1c308859d0d29474e37a87e90dc147460f38236a37b04848de51cf85560a0a8e6c1290579472e29483310a95472640391c78ff21d3a8e2c0830475470e12782b4a38307ac29f51bf8dba1fc43c551bd86f6121a8ddc593100e46e63fc87cea36f19ec35451b584a60aea8d9c25b041946c609482b89007201440151af8c7e1a52046c06d011946b60418168a35712dc1bb833707a546a6114822516d1) (ReplayFast.packedGroup 6 0x24d2700c5ab007e168402283eb008601042988675252a3bcc7688e011d6e3bbc725828f253b0f344a752958026187433e860b03ea0a0494a52978bde0ab294ad29511560b7448b529585a60b5c45046e78fe61b9a92dcb7f05a62e72910c70f0399484e21e83d113753cce4ac86af12dd268624a849113413c7e05a80e69e0b3c14787c4af096212cc6b64f059e0a35cc2618d8a9e0b13142648d628dab484c36a4f018ca6196c6764efb8fde1cf2775c6331dcf1fbc764c7e10c0d3a963f886dc9d43131494b4e25a4a21d4a309c8f90cf6184c51b8e1388ea0182691c2ed19d924d632c843f24421542309c2ad0bde15cc2b2808d0a4223e4309847908ce348c49780610caa16ac2d0867d007e01144c98a1f126a0fac2e786a124b6272a703c7f30da9348e262892f93c60182309c2ad0ae623e43098da7125e11ac6c484c50ca6173c33e8d1b178e30bc11282f5245a07fc66c492f93f60182309c2ad0ae619f42d085ab011a14842b285ef0c26348c47c8c870cfa3044497867d05f632c2691c2ad11f2321c2f78935125d321e08c8060926b0bc417a8bfe925f3c142858e888c2712cc01f80451326287c1f585cf0ca625ac4e582f10d42202c3ed87c122d611844f142ad811a23e430d86130b4219f430585f10cee321c156893500c2481402289930aba287c1558305127e24bc16788d0926b182c30986770cfa26441558305127a348c16788ce855b182c30986770cfa0ab401882ab060a348c4c48935122a22a40f58ea49a4700c40198efb1d4214d477549358cfa24d44c488e305f6251a4c4c2d705a6227249ac67b0cfa235416b8994855b182c3098677190e19ec30d85a10cfa01849028013008a1574155830519260ab44978935131225bc4cb82ed121d2626343867d0d5e1a7c4c48ec90a2e260416b88ba9313011401f8d230a9e3c7c70385171311348e01f8f331c2614444c4c24111e524d67878ebb0a9e3c02156c989144a24d44b088c503d60b4c1789140811b23e430d86130c160ab404685770a8619dc2a2803300c2004c649c2ab03e524be77d8eb70a9e3bba046c08d11f316842be836f0be1023669182ad011a324c33d867d125e4a7447c8a1505ea3b9a497c2ab125e47c44c182d3125924be4c282d3125d348e156860b0c2619dc2be92a1192728345078060855b321c2bb82ac990f184c305811b0ced0ab6046929519260ab423c8119022a19ec30e860b0506321c02d867d03f6348c16982dd1729321e64a86af190d348e30e860b05063b447428e251de63a842858269190d324e046805b0c3a19f43058d23055a04541418c93179e07ec1678ea11da209a47125295855a4a8a046c4750c16184c18286770afa4a5404692a18cf64a8450a52a38c16184c2f78676a5431abc23a846f253f27a44f5806091f323e447b8060a53b26144c18060a537471c39d52998d961fa43c74a159426285403052958c26182c2bb83050ced496e405925122d50236046867d1a462bcc093867b1b6e4a54735408d8cfa023409c47a78caa131420984850f4e1ebc3aa880d057204ee2c586a0827304ec00b8138811b4a6494d808d0cf636dc2d585a11e1612cc2648da124b635d2046d299011a067c744850d0cf63684255850b1e0a118420184eca53719ec6db81ab1e1612cc2628da108ce363294cc67d1a4619ec94a8db6811b19f46918af30cf636dc0468da109263c1c94ac2f5186902365078a0d252a023294bc4c91ad5023633e8d2315e6049c6aa84971cea28345e78083011a378294ac5a1081617c42be929388f20182948c22505ae0ae2942c2b9244a122a935c25d04b6490292bc2530252473424292258eae1d7c3d451af8cf619942f086a4992319748d746a98cf24892107c20f24d508fe94286a4841f1aa462f823f193e083c6488c8b09b6320420984df18ee0df42718b1924ae16642ca86a5152219243328499192e313c241833701c61e8c221928f8fde1e5a648c6a918be08fc64f85b30b3a16642ca84910b8a17046378c910d4a0dec31786190cce0b0c64082cd24524a2e90e86888f131ebc3c45283823601828fbc127092e47da354c6a924d7170c64e52618ebe1d5a354c6a916f5494e39f92518fb61f02918c4e3236d1aa635488050fea0b5c2d985c50b8231bc648862f092a1a228dac59324621d4a3e6c2f517d51e7e12982ef05691aa63a6822505ae1aa458c8129236a313a354c79f0b3216543e68c9f0d5213a427184eb1902322c63b849106fa48a23e6c22524a61f342d9869d0b8a17046378c9106f64942929c7cd0f3e1d3411282d70b660ad430286030b8a31bc1bd84950b261a6c2415247868e156a922d1e30fe948a620984af0905477e09484b5090d1e064028780a37b148c91451af81c60a628b5c3370aa108fe11f8bea8e6312742df808323bd1af60a38159202d08fe2eb9257047e2c649308a910f421af411f8b1902420b9464e84990d5e491464546bf8442091235ec23f1632175c92b867d22d649ac64e86bf0d7a1e843e791bd24a646ba35fd26b193a45ac398811d2516175c92b867d100e1a842fe84850f4a1afc3e99253248d49ce20183eaa4d745ac398811d047e2c642eb92570d5e322c92287a124c31af44039260a48b083c92b8487090a0df42098c7709b23202398c731091a49149358c9ca48b)) (q (ReplayFast.packedGroup 6 0x18bc11081ff0ba6196c2a987bb0f7a20143fc87b10fea1f3c4c485388d33230c45188971152148c2e9865b03fe08a4712447f811a082c3e9847f08de1f4223fc08d0fa6082c01982ad08fe284c357846f13d111fe105808d060e1b1439c87d300aa00340f5847f04121a64471890d05e21f9a34cc73d1b9a07ac018913503fe288c357846f13dd11fe046820b060e1b1439c81eb0a4216f431887d310ae238c486824f044a1f9c34e8699046e1c8439387ef0ebe1f8440087d70c0e1a2423f859290af082c04687d30d8a215c76282f512d93b1611081eb0a4216f4318802d006626542eb82370e421c9c3f7875f0f6620043eb853f13131a242c9848d06ea0e3c1e2897290af07ac10586c50fcf00c417591408e7b0bb417d89948e731f4c39e472d83fe154a362c989122a0b7445445558d8a1d32183c3070c7609543a7430780aa00341048dcd006200b401982ad0fa641a4183855505ba23644a1893305f607fc89a82331f1515560178031112e235444e88c305f607fc89a826b20750c1e02a800d041200c40198555060e195c39c88d9125a24cc2eb822105f614840ff915d226a14d42a9872d04851ce602a800d041200bc018873911ee280c17d81ff226a456481d8269060a453a39cc6570b7a0154006820900b6002c0f587e701e21ce417e82fb10e11ce61268631006244d4844828f0e7209ba3f3c24d0c62195c02a800d0412016c005803110ae0bec39c826f05160a34842869f0d5e03d489b84dd11e11ce6290802f00661ce43af88010fce1a24303848d082218e421b4857806244d4357885703fe23c4762882a90af27bc7628856860f00bc0168031121a250c5098a2303d607fc89a9133205e3dfc17c889310d605240aa90bd21d2066c1839085051a44c22aac02f005a00c444b88d5113a22fc46185d705f6195c31885b503fe44d47c5903b0aaa1a240b18826a0d3256c488896d11ba228c2da81eb0bae088416e823705ba07ac31785b50a421c8439387ef0ebe1ecc40087d70a7e1a242c986af091a0e3c4ab901f12953b160e88ec49c730b7c41347338a421ec4399853b04de159414d86768e7b11bc7074555849a14843fe87fb0fb61fbc3e0873d0aaa154c14983350aca14d41348e389b9b14ac6e65067a276421c1479132a07b1cdc391c7db0e45407e016803308160f1a7b7c1491cb93bce2ef92589ddf08a48e14ee1a15e3dbc0a4901e9b9b15cc3308dcc9dbb18e433b4ec5805e00b40188ec49daf104c26284848f0f1f6c3c34ed1a0b6444c0aa8fa69c4f1efc7b9814921651efe0a081551ec51d3e01780310f7d1cbe7138dd502aa3a1a105c72f0ae628742b28033055a2834290802f00aa003401889070416174c3a789690cb607fc2a987bb100a1ec4768863b05560a1412a899105da44d2768c56500660ab45068521127a18cc29d85b9119d3ab612f86248e9f1cbc2b98a1d0ba6159401982ad141a1484017803112d2196c0ff85530f7a1fe43a78ead127a18ec155827f050a0954166824b13223b2611482ed05693b1681990eb02aa3e12760c26f0f6b1ed43ed87369d7708dc75bc7b30fde1c82756c1eb119d38962a98e2505693aa690d87529c9f1fbc2088ec89c97416c13491729c9347ac30342478ba6196c0ff9237048d1ca640287288e5f00c43978e490a56287402a800d120e082c74d81ff12d139263978033055a283430686150cee233c0f582ab1279390e1098ecc9c7b177c20385f09c7300bc019903d20ce153c8344e13806200cc89891570a6a45426e6c5db0ab91a8e27486a28e5f02343978a350fa7197c3cbc5dd0d491cbe6e689c90bbe17c420389f90f2e19243308663143a277c4b485cf09721f4c40587db0e5e173c48388cf05f607fc11082428fa71a8417d89068f2f00cc1568a0d1b9a27242ef85f1080626cc2db840713f21484709846113be0dec24784130caa120c3d287a30fb61fbc3e98797087e0cd42ad8a1d120e233c2e782210b25384e4fc84b908c2277a6e6cdcd097a133c4fc846713bd373602a800d119e373450e86610bb608242ae4dcd920e25a432982210baa0bec0ff922c855b14a431b85770a85023615685ef01191efe15582848c271f6c3da408d8c2600bc016803100660ab42b98565011a19ec30e85ab0b4219f430583c10f7e11bc33a82851b9a26e4357899e9b9b00b401880330cf61f4470781eb1d5a3aa41cb8dcc9c1f235435788b68fa3250c35789268f7f148451a8991143a26cc32985cf0b6e0dec4678907044a0bd42c987d10fa61f3c3f787db0ff21efc405872b0aa21a841228335099202441f589c88dbb00dc3f886dd012d15462e785508d971fa436580529c031e4c0e2875d0e2537ee1ff8df1a532014a47cc7b30fde1fea309c08d055a184c94b8dfb11f2384a6f6ce011c1e37c422b81711bd938060bc81731c72115c73c4df59d2e397c6fa8457030a38f2378c7f10de137fe92887a4822f045c0304dfb8ae615942908e01060a37ea3efc7f90fbe181a6fdc5ab007e168402283eb0086010433d8e4b1bf63924721828b1c9d37ee2d5803f0b4201141f5867b0cfa37ec4e6897705e237fc1478ed69bff010c75d4dfb9d6e010c01f8dff051e3b141e68dfa9bff3b841e68dfe9d6f01140218edd051e3b02725c96f12c2253c2e784c91e66119c4a98413066e) (ReplayFast.packedGroup 6 0x9543124df19be20fea964c07501414b1e116822f08354b160378088a587125c24345618cc21582960c70502d14afe1a383e6a57b0b8c8ab52bb8cca4ae62f086aaa56f0cd421f41bd891e04840de52b58b8e15c4346842723ad15862b88560a5671b0424245618ab615842ca820903b61512958c31106914abe0b88440a55b1e6c3035247894e491a0f0c1e104114aae32f86a6a553490c24152a785be1a22952d2332431014e190875d00a54a8e2e3863d0d194a8693a87daa5331fc41f5457b8af6150a196c5c9065a475a94bc6c10c0d4a56039809ea527199c353527b86ee45aa93ac37d08261ef43e192430f121e6c24583d7030a110a934c43f24cb4a3c3d1458b85ee1d5c2c552598bca42f205fc0bf01bd495e200837f0b92128c93a524b8b9249d2923c5cb0d1948de03980a0a44f197c3555219891e0dec91451ad891e465a0dec1bd2359485e2e486430662475a3ecc3f50fb1484617291f2a40f171c35452038bca46da8fbc63f0d2147ae3c387a4a3bb17948b351dba48612128e1c44708f546ce2e584a90d1946ae2098495232f0dec241516b84520b648d950e98c6a19da834c37d09053c7e2da86889bf708a415e4df58bca1aaa3c2c785251e10fa6f6c2210fad0fa62d183e899270c441a649ef8d82120a49ac5e50d49204e08392168e6718cc3994805892e476a3fcc03d1bf51fce11290e88fe300fc83447ef8a4624d23f6cded1be91fa61bd91f68fcb0bbc92b47e385f227ba2a1c5290a85091e29182468fbb00c464947db8cb245aa11fc67b047d1f662e891aa8aa7148c2a947c182b21f023dfc1570f7d1f2e01c8f1e8aa3148c2a846a38cf61a8a3e4c2ed244d034e01380d283df00a40f741f1805207c20f6c02903d90c860158320864700ac1914085804a0212043c025010d03a601c80e881cf00e407340eb807203aa072c03901c9035e01380d6813300dc04c4097806e025a04dc0370135080e01d8202840b00ec10242018076080206dc02701b50c960158324840f00ec10340d9804e036206ac02701a90cee01e833a867b00f419e4339807a0ce23bbc7f90eed1b4640286d08d731f6435c47658fb21d9236cc7d90db11ebe3ec87ca8f231f643c8476f8fb21dba3b6c7e90f911d8e3f487628deb1fa437a46e98fd21ba23afc7e90ed91d063af87408e4f1d7c39347098ebe1c22383c75f0e0d1e6e3d7879a8efb1ebc3be47058f5e1c123ebc7db24f51ece3f787ec8e6b1fbc39a47678fde1eca3aec75d0ecd1e4e3ae87928f5b1d7440947738eba1dca3adc7ad0eb51c763d6871c8e2f1eb438b46b78fe61ada3b0c7f30ec11c663f887188c0f1f9430347d58fc6181a368c7dd0c0d164e3eb85928d9f1f542c940538da2014a364c6cf00a51b1e36480528d771b1c02940078d76001a35cc6b9000d1ade35b8006a3170bd42eb8127045247723abc7570ebe203c350458b899a0bdc09482b70c0a0ae42c885ff0b161a8440387a18ff21e84245453b8a4214ea29ec5210a7914fe290853e8fa314b43e847d38cf61f4a3cbc67b0f2d1d3e31d874e8f77100c3dd501f8b8a407a046c679011945ce33d9264883b19e420e51678cf6492a144c045051145760209268a2af19f49084455805e11528a8c02f2405453e03680888413010c1044211808608421a6c04506990d460228350869701141a54349808a0d221a7c045069d1a9e33d86a68d4b19ec35246ab8cf61aaa0fac03103e91a4633c869083cb14bc0f243198a5a0c6206fc02f01bd028e01f80a28ac714ac2b140f3808203ca07ac04101e903e602080f881ef010407b40a5807e029204fc03f013d028601f80a0811700b4045408f805a023a078c04101e1151629485448a9314a42a445618a5615822afc52b0abd1576295855c8ab714ac2ad41f3806207ca0fdc03103f507e601881f8866700cc19942c38cfa0b0a162c67d05890b2633e82c88a8f14a42a3454b8a52152a34ac6790d291a4e33c86928d1f19e4347468d8cf21a32156c5c1055924e60218938a26f00cc90350e985ae43a2898c4c721d304a48fd91b0a15f16642ca90aea17b19ec857c65f0d49421e75482489bf70d5c6fd5085851a459a834c09f00ea409e03b85b09eff0d3429683170c493b1631280cd00fb16a42d3807d247538968c5854f22b5154e2e7855293df175c26a809523de486412449898b7207ac11b49878cc6177c2958573248d230e32986a090af194c32a8d928fcf1f9c25e84b91ad51f9e6b884cf1b11150e31b836b0a851f8625984c91ae10e1e7d6906102aa446204ec387013a01f23e8c36506d60c623e7c47725251f060a081551ed11eee2ef837f07d91d363a6815902ba3d4a3a6d06d02aa3eea39cd0291f7e0f34813472d9eea40940b191188d333fcc8cd83cd232d14e685c9083030a3f8223fc00f002204da202c5df0afa10142f84307805e00cc396420b841600cc156802f00aa0034018808d060e11fc31d82ab0e9e09fc12586190c46082416686771b9a159434c87d30e7214e439e88dd05e2243239ec2f505da25b239cc8a3112e0bb44544699805e00cc34c85bd0a72089415a874d0ea620143ed87f50f821cf439c88f68e7b1cf44ad8a030d8b148c362473d805e00cc39cc62f0d121cb624684368d8b174c32d872c8a7316f401680331306238c4a389870a42))) (q (q (ReplayFast.packedGroup 6 0x18ec51c92a114fe138c2758a7514e24e0496b8a7ca703104c24890690f464a3c20987d3235e29ec53c833726854a863ca92a0a6d715f4030528ba35612549454795a6e229f4415882d0f294a869c28a74a3df0b9420e463b905620b49c0937114fa4a8431d938109be29c42e891ee8c774c1431d86490f2d4c169c0937114fa20ac41692a194fe1e5635687cf14f518ee31d938126e229f425685dd09be29c48d78a6b14f2038c19b837d0826110c3cc87950f0e490c1e991ab07e64a24537463b8aca4e049b88a7d0c7629ec356936b14fe4a848f7d1af14f118ee2b28413270212b449a85730aee4e2453c8a770cb24a8453f8a6b23de4c14405824b049a184c534853b0c760b8c0f382ab05014e269b88a7d0b7a293a9c3c5c5081617c23edc5230fb54e0653a938114fe4e1635886af14f629f417293838c6a10729c0ca7525ae4dfe53e87d30d6629ea9bec5e509d6498a950c523095a137c2718a7114720cdc950537b849a197436840f7821a03da910c6cb24414de61bb83d2a6ef18e48d951cb8c86472a9bac0e3213d4dce53e93718b861aa211bc723046d4dbe2b785db0be14dae3268a790c9e192c5398a7f09b64aea95ac4df257546b612686d0926b189c49a8a75235a29dc317863314fa29a4252869185d21a428d6d1ad14fa171c49a86a914e946b649a8a750c5211bc53d4935926a29f43178a7726d629fc3148a7b0cbe18c45348627055615dc33b4935a6d629fc49a85950b8e29dc31590bd14f524d649a8a7b0c5a46b249ac935235b4c5c5344935a6d629fc32f91ad126a29c28d6c627236629bc2fb84b1235a1e943c392b526db118453952b58c4e18cc53b91b3256a29bc3ec8a78a6d74dac3588a7aa6d74db453b863314d21abc53e85c326d54db63578a7d0c4e171c346842705594dae357931714f94da611282b4a6cf0894527536586620ab29b1c565242d4d860ed8208a3ab10048ea535f8c320a029aec41908f54d6e1988436a6b3082c03053578ce619c4312535581ea031c0628624a6a701ac04443c78b2a168c1e043bf878e166c1df43bb87760eb42d84e01816238041fc535184b608b4164534f8e961bb288ac355061e035488a8320a69b153c101478f81621c3c3c781c507f205bc1e49344a69705bc04f5347815a009401c80b50d8e1b9c9a353498b3a16bc1e1534782aa035237dc0b702820352322c6450a950fbe3b986fa87d30fa41f751258b2a168c1e151158eba1bba36ec11908f5155e03486dc876b0d6436543a7874e0ed42d8442d843200a401c81010d991086210842d0c490146028911306ba0d6c2ab911c80a301440199125222e0d5c1af911524024472892c5ef224a0d4c01980510edb01140304569a4a21f52064c0c90c49156605a80d4810b034c00180848aaf17bc88b454d87ba115c1a4434380da022a102c079026d014608d90ff021e41fc2318569222e0d6c8898357222a324c1af911d0ab243cc14793470bc615341a98343085a155c08a9025016a015c02d804f00a23a1c744856f06661084213837f0b8a189488c83c30b62078c03780230192096485a81f9029a43ac06a81d90dca1c6410246f5851e076410246df80ca025c0438e070dbd15a69a383c908c6043c83f8115204a02d408d90ff009a0d4c2f7911d224a0d741ee83df2226446c7ee84270622324c0c9854d26920ccc29885690dc2025c031806501163dd22b4c0b5009e014437486f50eda035c072829d0ad14d26812804f009a0e2c1d88f750e5a019406a86d9010d4d1e2319347222e4d24889835d0bde447299bc0d3266e039a9a4c463268e445c1a992b10bde44929a3c35306ae0d6c88a92b122254d1603580a09583125424c8ac0a50300cc94053438c9e12bc21f43fd80d2025a1fbc3f7009a0ff2122c2290489324e1b08c9283db07640f653418b6a16f45dc533f806600b41e047e383fe1f8a3bbc7830eee1cc299ec3cd08854cee041816ca673042c07b53378dce1bca99ac06d026d4cce17f93318bae1a82997c1851fb94cb6162924d0c32169435246d98db21baa995c37b07414ca693886fea64f030c0795325849a0a52991c2e70d1d4c863238624a45b175c916531f8bc619a41a3855aa63b07ac319853aa637093477353198c821a3a96cc63f0d1d4b5e17292d725b21a3a98bc64105d21a3a98ac2f304524732989c12905754c460f5826e8fef1fdc344530f86fa17641eb530d86f6477a1c2c3850b611b0e04a837704921b0c2c9530b85b2049c96f522b8d4e46dc30c922aa57f178c95f45618c6e1582984c58d09054bde31885bd25ed4c1e0358022a60b173c97a880923dd4c0e17882d92603049c3d352ff85c60c3297ec2ab06194a9e31892a6a5f717548f7528b8b764a2a97cc10901e1494e9298292a5ef0b7434452f58a46196c77352f384aa0b126f6c5d91bd9110632880e30826110490c52f1845e4932220d26508811e7e11282d70f3d4bbe04a85d904894bb607c915d018a0b12975c6d10fe93cae79581c2a5d3094c64852e7a55a1102972c0e32519473e31d91cea5c7038c32e928c87ab0df404a85d907a94b8612982b6a5bf47ec15b52dd821e03da96dc5650a894b662ca859d047d4b5e304861124561a9296ac1ff22b1487690e8486a5a7095414152d1821603c2967c24f05754b3611282b8a597) (ReplayFast.packedGroup 6 0xf0aa41c37b0b261f5c93087a50fd14aa620984c52552201aa40c22904a607fc149824328ff486c39f535f8c124d7aa3ed237014201d4164547b817603ca29dc5b50c5e14eaa3cc2290ba64f12a3bc5c30f2e182434754758b6e14840f5822105b60b1c38f91c4a4a707fc92994738ace1b12a38c019003a04da8fac5d704520bd43eb87530f4a47d415e546d859e51b27c1c08305b63e0a206c40d00c14da612782cf26d151be31987530ea2184c39a853b0cda09baa36c24f044a0ad43a9872313111b0e2ec86c2a6b315f49ac523d86f648f29f7c21927dd48560819214a7d303fc9f4405386aa014a93ac4cb24e93dfe0228f7ea4470dec91154238156508aa09c4fd28254c2e24c930a888312d4220458b899a162aa23c253288d513e082944ea7af04149eb5425815650929fdc0ab27f50cee1ae833aa8d7067c9fa41ed842607b29c8c02d27211b7e05386dea69b085c9a64ac189222b0295cc66525715176087945ca80f0464a0354698a3a4ffa193c381064d1f6e2e887daa6df17049b7454d86c615322a9c6530aa51f2e07e87ca8aa3194c2a846a38cce1a8a536c54314d94ac61b092b0811b1664046428986c20a22905c0312415511e11282f10569096612c944687ab132c1ea54678af20cb2a32c127090d518e2648486a8c3489415d545fa3c21a8295cc4e92571517622780f4a8b71f7c39d8292a8b318dc2a2502781464fac8135457894613caa2ac3e128a706ac91b51bfa37e0fe2a28c5a50b5e0fc2a27c26901b51b5636a81cca89b0ecc1a1544b80f601e42d854498c8650baa23c257004551162ef837f0b8a16c214cc25305324a6c15a52cb8cfa4b2aa21c5c50fe21eea975d2a7049a4baaa20c363069550fea1f8b4709862d0aa1fc4c7099635b2a1ecea50de2025c00180e49ac750f45a084e91ac550f627184db09be2cfaa1dc59d0d2950e612a82e3239d50de16b8ab0a86b0b4415b54338b8a17bc94083bca8630cdc2b387ee912b0d6c18783cb1129156607e8558a85f17042a240cba81a0392064c0cb019150b6032942ca39717248e5542d814e021aa15c6eb01ad50a61b78060a7834f04043542786ca0182a12c06927f5508e0c593faa843068c0ea541f84d20a9aa0ec3ef0679506e12c9208a833005c044541786ce0d32a0ac067010d504e081817d27d150465a88b4f0d5a2d32a07c101043a0394152940d8e961be2993c19b264d502e08d9204a7d302d49f4540980d6022a44ac43d06711bbe05a80fd0dde035a449c89511260182a03c36f0a3a11eaa02c00b00220182a01c009001e0182a00c35707960fe29fec1a927f902167038084a7ff0dbc2074053807a0c3c02947f9843200a408380b10ff11bee08186fa80df01bc03885b0a7fb112c8ae53fb879a025a9f0c02727c10cee187854f06754fe625291f6a7ef106422d43e3805a01821edc3db07c616c28eec4e523b94f5e05b826901a508f610a93d6846b08d42c2823ca7eb143c0ea53f3821e112c07953f18d924fbe3a5829ea7db103c2e283c4a7d701d405153e982b248560e2921501a94f9e108801901451efe3df8f41028a3d229eed3dd02b605146e353e580e648ea9c8d3cf27213b3e74f8e9d1d9e09ac71053e3815238229ecc0fd016a03929ebc28b053d3ace9eb8f1906b63ca2721d3d91c863aca0f6c26b03d94f8636686eb01a94f7e035809ea7bb39940a18dd29d3f3a7c71182651c393a7e13382691d3d4f6e1d9808aa7b3086c10b8e9aa7af0d7c1ae8f12a7ab4f540ab81451c2d4f5671181411cc94f4e05680b11bb54f469de8ae8810b1b9c04253c9a792374c0aa8e22a793055c9e453cf801e022a9e6c27b275d4f2e03580a2a793056c6e153a786ca4e9a9e3ce8b028239b29e2c7d70ea60aea9e1cf2d028e39da9dfc109277d4f0636a81c4a77f02ec06f53bd8a5214ac573856715c94eee29a8e8aa77303fc07353b78eca1bda9dac03d0072394a9d9c2bb2763164424453af8a5214bc0fc53a9a7523a2a9d6c127275712bc2098484a26f46cc89b53a98a163c4a9d3c52b0a5a111c1a6482f905e20cc030482b905620b403043af875e0da419953a5851e38ea9c9c02f27254e8e7598e3504d23b929d0d3a11bbe055471853a182b205746e1539f9d3a14d476c539da73a3a446ef8155028638c49918e72a73b4e746e4814702b2371c9918dc2a73b05740a881631cba4c8c70d53959e5e051c9ca539b899e2d029ccc4d51ac54d1e0818217268d4e5e34b8f0486f33a0473e82691c350c762db831d06f20e829cace7b1e5e05640ae8e351bca4e4e05e939180da48ea9c7c60d0d194e363d49261056d4e261be8486a70b13142598d0883b7076c0f951b38c7e46ca9a1c41326854e0612d822d05854db61048562a64704548a843278b8a102419383c0a60b17b42f485b0a57f010401f81b88e67104c24545438a864a1c982463b86fe100c95f4543a70229fc2a1863b14f61ccc9b68a7d0b864c8a9b6d38114fe18ec97dc6ad14f51cce32086ad14f918ee31d936c8a874e0453f863b14e612b4415882d14d24e1453a937109b2137453e8a7114721ab453d93890cc6150c53b8a6b049a4bec4018a4f03d60b7431c8732a717176c2b985f08a8717042bb854308d601829c0c63b14e64c863338796a633170c1739318a5431064990463b895a)) (q (ReplayFast.packedGroup 6 0x4b843aa86c108ba08aa942c1d300c1465e17881ef0d5a1e9c8cb8ba9092e461234dc2f124c2203c34d51978f4e1ab41788651288e1d543608127052622e422e8d42852b0bc41298295056e22e422e8c828f4f07bc38bc63f083907be35881ef059a0bc432886ad0e2e2f1c57594470ea61d5492886c10f4e35c409388b91b120a4c6a694870aca30bc2a8863b895a462a2a8c40306fe177c31d83e71b4e0cd42a84ed38bae30ba3d3c2cd0d5a07bc38b8bc7288e498440782f10ca254ba38bc6ad03de1c5c35681ef05e219443d38a651747049c497c8b908ba2ef245cd261101e1d543608413098a1a842c4848a8f4f22e435681ef059a194411287a709b213844978ae11496104c0949500925f4984407865105e222e43d384ad0d42162426c82250d5a07bc166847108da049c942841313be24ba3d3c7550d821ab40f787a708ba2e8c570848d0946104c262919715911e9e22e87550d820b341788ba3091a128c115c1270f4e08ac6a14ba3880e0c2428f48b98d5a07bc17886510b0e1c5e166944725c229922c3c45d0b0d1a6ea978bb28c4f54bc56b4587a4c2203c3568ea12a55105e930880f0ea2104c26285871dcd0a560938a928527125c093822b86f652c4300848883df1ac416682e903de189c2fa862d0f3a12949e241ef859a1ac417493711da618049e2829d05e2194412985c3236618fc346848d2a6a297445c88b51746105c20a8413024e0dec15b87510eaa1cd477d86c104e209bc14a8293090e0764109869b099a1f2c37c86f30e2e1adc0f7822b0b6e520aa9ac48d053a18043588253044a511c3a987510eaa51bc39a86c104de079ca9a837b0b7e52c43eb8ae50b9e15142b78ae6aa6b351c213854aa963049c112837b0b7e54d29e2c25315162ddc8d98127044a511c6348755092e0dec2df86c129624f12a9ad48329631a6c2434ed384a6194417886b105d24dc4a9a85c3236618fc346848d1da629745d1812729613b4e14e8651059a094c17894470ea23b4c7735535951646cc093953518d152c61bd94b1091154de093949caa6b52c4a4ec497293954ce1a3845aaa631314350546f83d616e4a3754878bbe521a970c2f1024e4b82a97c5d509921a82a96c5d5099e1a82a95c6a10abf175c2af52c1a5821d522afc5d5184111a62ed855e88cb11a423255298aea19a42ed83410ab5549e205851eaa4b0bc4a8893691525548e08480f4aa43025426a8ff2a64b0a74992551f8e4652aaa68c1270f9152de2ef9442a76319a4a6852e584a604a4a8294b72761499693292e4a48b491415a551d85ae1e7c922d2450d11546e4ff86ad13f5158e39a826e868b0d142b155198ba648ca361c2f90a461b0aa8bc1a925d954561548060aa27010401f81aeaa230b54a23550f83fe1d4477d8292a613202435041c98ff61fd477392712611071e0e380490391521e20192888f33521c3cc550baa16346aa86c65103fe1b1433682928fc708843f14ed3860a3b4a361c1ff0d85542e3568d1c8b0f161c35053b1a7620af2a84c0e3098e048494692650909541e11294a586ee5292724c5910b1a39248e651b78bca13ac8db550585de094c09494b0aa07512c09e550185ee13342c58589250953fe75b8988a9fb0ba48f947b58f6a09ca957c4d3255d53eea258134a9f307aca3754b5a3c61ec298ac129262a52c43a894b50915531e1be94c6a9ef17048eb54bf8a4652faa7ac567263953ce2628b44a9e308a415d54798a4651e2a77c6670c491e762e1868c8e831d043ce54ed806200bc14354eb846216c2a3dc10928f553461a3936ca67b471c99e539b88065344a6f5399a732134c9cd5399a7322d12a72d1e120d135cea7284cd099635caa74c1b7036601cc05154e786fa37b2a72cb5109922d02307c60f08b5538e291837d297d53860939284a90b100ca42533da67a1f7aa6fc5c5080652b26b1c16f09d6358a18bc317069153767f890a502f24462a6dc40329b30dfc1e052db83ce18f496d54bda89652f2a6bc1611eb946b632891aca9ab17842ad54c1a982039aa69c0330062152aa5dc22129761ff28e8c5230ba20df43eb47aba3a2151226bc7ab09ad53469a983eaa99f020c7d6533d8b1e180c15a419981c6197499e8198a99b05247bc54cb8cc2156aa64c3770fad49ee2dd85d924f5531e2ec87d6a98b010c0228562a9870dec1cf53c1844252aa033c067015a050c9e0548b8cb2148c1be84c3066e522c3674ead803e008475654c18d721bdaa5fc5d1058d4ece93891e3276552f6064813ca9771c8c11c54b9811e3e82a5bc751091252d62c68ee6a9671794a5754b18f461ea477392610b1e0af23c7c6cb0f1d49d619b92750fb552be1bf83b8a95b0dfc1e1531b8ca24c6aa55c0830b7e08e2a54c3770741529e82b8fa102aa4432a52c5bf0fad528e0b08163221952861be848a877310041f643ab87560ee42d8545b8a46196c0ff945aa93f433488281431f3552761bd8488a93701bc04546d18da21ec2a4cc5952877168c1de4571a8760b222aec5710cc2157291fc01b247d1cb60378088870f0e1c396815902ba3d2aa4bd04f219a05247cd4345808a0d140115495a4661222a49c07b00da0f0aa48c041007e06daa47cd8109863662a46c5d1066e49d492a548b8f36110aa44c1f30a95521e9289254a90b0dfc2e287bb26a6) (q (ReplayFast.packedGroup 6 0x8949b482b519160b3416b8647083a36aa3abc6050bfa0bd43ab8dfaaa9b30b41768cd6aa9706cc03981b6aa93191c018802f050950c62e894309d930dfc764525d89d24972944c5dd25111f6e2b387daaa8f04a498995458c0a1212aa1c4130252122aaa0c5db26d948d62909234aa730774118552b823e0aeaa2fc2e302714b9e20785f0a4f7144c7f046278f2220421a3c5e3068e189c0d383f0a4eb177c1f352358b7237b2695c2f3057134a695e8c0d043e047491a4d2797fa0bc4607429383a20a4a68bc229298d34363bd87028f331e642214d0184a6038c32e92e699ef196493a4cad894249ea62ec4c72355303617182c4972f04049f84b2d898a517c76b4ab585fa32ba384c6370e111e0e126873504e51c2632f857a88830f9c1eac365069906660cc8d1707aa34aca9583d51a561c2467b837b0332345c2478c5d165a12d431c86af1a52107455a8b97059a04840de9329090d0f563e98d270e1233dc1bd81991a2e123c62e8b2d096a11048ee8d01181a0fd41ea87832486121c0908ab48883345c62e8b2d1a1a11046565535844248f22bdc5c10aee15eca96d2830ced1c260cc8d17236634a435786b32a8234aa0ccd3711a520664a9a8d2a83332ad4a9c952d095a4dc46948c5d165a136c26f846f1a1a04e46808d270826048424c94d10c521e8c3d4946f251e1c2467b84a3081632b460690e105f20662a9cd3712a7234a2a99c40b077d54b6a9691731a5554b69b895351a514aa624b953c98bb317468b952d25521aa262ed2a92a5a54cc62e553d8b7e020c9115533891a4c6e31f868ca553170ca964c5daa663434209952d2a7a349c358864f1a564c5ca3b9173195a317416684eb049a0a743168d0129a21e8c98d92a90a42347aa9ed52d2a7a46cc67b553daa66343490c87a50e4654b431a868f059a2ad45cb93c1181954b6694953d1a2e54b4694953d1a2e1accaa0c7d31a4d54fe24c94d0aa7b54d4695953b8bba48c2a9cc2e1172d54d6356846f1a4d54cea9a953326e2345aa9ad5331a2e34a43518d2b0d5a119c69355338d4634ac35884611a4d54c63218544aa5b1abc695552b8d62349a19fc33f07d144968928427078d549600c801d0279077e0ef8208aa3b1e1c1eb550f8b86540631a868ca9eb0dac019803f250553960889150a9c73dc40b19020a3d3020c2df91e8a9b74dbc6de54d588060ef294bd21908264a5a760c2db1d813e4e2b381ff1f25534620984c320d15326a7187f4a9631d4c3aa877b0d821c141cfc49d024e0dec1cf84870a0205a2a51c1272713124c2589388a657125c995546f89864a2a3d5c5c10ade1eaaa1dc0b527c150d61bd87d6a84716e4a7a53c582aa528a9bcc06928454d9e32a952ca67f1714a6d531d8b724c7299bc5c3262d4c7e9008061007e0fa2975c63125d50e7e1bd848f073d3b062dc931d03d63b02972c56f242d4b866148c3b066e308296dc2d105aa2dfa954c7350f6609bc96d866ea4931d4c388474d8e9a44b481681631ef54756129950f0e2146d611491b50e21156e2e0856f068319a42ed931f0be2156c1a0840ea397471c38851b984524d9a8cbc7a30f523b9c930858f05753b4e2e294330be13b2620183e69c3316f4a8e46418c82491a5d1c6652576535425692b68d231904348492f8b8e534a2a3c56f0a8d22e62aa91c490cb0bb45f747a785de4b92388c2531d911ae626d92928d3702d499b463b84520ad2313c6692a65161e18883328ac7177c1f5455187ea4de21c2c5df0709149e09394348a4b16eca6444178a4216dc1dcc5d704521f5a15ec62b04a60a740f59369059e158c3a84295852a059c0af8f74852b44640ad8fac8527101c270851e84570dac21b41ef8b8a102c1b9836b28764e1a095d52f0992539206cc7a70d5a1ac4178865101b22bac09381ef1da604ac2e2875324c222e4928880f1b1254bc3508d71095a177c20192490aa107be35887a70d5a0364575812b0d621e9c35680d915d635343aa86c1178e0b54149412baa222f1a06cc7a70d5a0bc43288253052a03642058a7d045204ac2ef81ef239a292c27084a3290907be1bf85d70ea6498490d880f048a1a8404884ad077104ae11485d70d5a1e9c178865104a6189c56b880b1012201c1be92511df6543457c936f15e6299429085b92371036635687a7052a0bc4328825315920dec06c840714ca089409591cd14960744270851f091a117411592a915c104ae35687a7052a1944930880f05e208aa06cc6ad0f4e0a5456481ef0d620bc4328862715ae202c40391c714ca1754433886110ca218c1788253044a0b3ca929507057a473429085230a4a149c096812b14962bcc57c86b903a24dbc38886eb081a071c06c80dd1c310a560f787a70d5a194416a812705e224bca688b6a83df1e9c35682f10ca207bc532944724c2203c115ca7d08ba175ca988ae083df0a540f7822b0816171420b85df06fe38f499f84a323aa4e6c1958045240254540e9830c882f1e9c97082f10ca2161a14ac7a70d5a0a5453286ad0f4e0a54549862d05e219441299447082e117457042958f4e1ab432892e10456128c14a869b0c762daa14ac22b0ca20bc435687a7052a0a7431692e10946094c3a8873504de079c8e5946f0b0e30d431dc63b290908ae32886ad0f4e4b841789197091a2e8c17886ad0f4e) (ReplayFast.packedGroup 6 0x20fc29c897700aa0fcc2468fe712ea12b42a2834588c225ec209953d11550156246853912ee177c022803f07d6107c41f92d50fba261429c89771fce25d401f85df008a0fac2d38375027e260402b80430022003c02a801300b214dc23d857f08920d1229bc63f0b6e170c290867900863734230935703321a3c4bd824b059a196491492970f4a1dec39188ab01064cac29b82349fcf177c022803f06fe49ca3eec5450bc70ab421392a28a8b263409f89810a7225dc02b805908f6139435889968a7304fc4c080130a7215144c9863d0b8e4a8c213854b266e07ca2a2c0130d661abc4c689970c6e197c2bb85c10a8a1f7433b4539827e260429c89930bc61acc4c645e38a72264c3e9813f13021abc4cb4539827e14e44cb87d309b20f2402c857f2366170c2ee92e68a7304fc4c085390d62263229cc697079204fc200c46109d904fe2008977027e12b422e846f131a25ec29c9371132514e6209849512ea1ab44cb84d903320cdc2e894310fde4d8c4c244d98bc21994a624401827e14442ef8045007e0fac200859b12ea1aa424a8992827f144c2868511008a00fc09f897709b2137c4bd8997082614e40cc85e3298a0fac330859b131a1aa43568992827f143428884ad0086429c09f887d09c613744cb897b0caa104c834812b0f464a3c21f8fe7079a45a412088e49fcf010c01f8fe70522252209fc5110a1a429c28980450022003c01f816f215649ec0b8813f1fa942ae0bc9127079a44a2853c045007e010485390ab079a3f3229cc659095a0044007803f0082138426f887d027e265c29c85cf25d21a845968809251e4aba974c17b02ea41e296ac5df0b360f642f852cf86ca0dbc1f352cd8ae6532a3cdc4130f861e6c21f52c38082011422d52c187320f3c36f529189ce06ca90dc0bb25f147560229426981b095460651bd85aa020c96091b084933244a3f82488a4f093c29351b185aa4b327f9c37d245237fe6ff8ae89d530dec961440186fe10041f54dfb8ba6090a6d6c22505aa54dc2df8601290536ae2de82e10d11369617792e887af0df4a6891eb07ad35be0aa8f9c9a9705cc7f94d2b8fea49c4a4e4d198826528266bc3630699322e32a84d30d412f16071829895d319648de42478cb64752122c2471a3209146d58cd7178a08941668ae9024e0ba4645824f05761d4c39191b32956352a66bc2450e2e36aa616c2d1169b049c96749f38996121a240c22925de3aa48d84245978a09141238d1919ae094c2408ae9261612b48b94245aa9e36b41238d1905ae2d3436089f328c635bc695858906f6352c61682f525221d4c8fd921b095a091404887ba9a5716f416b82250912121c2fb86050d3e49121d1c2291a550e761d185830739367e29585290afd361e2dd8495298534a616b85bd044a1d543ff8499024e1a242fc82ba969b1d541238d19185a335c12982ed1bf62f124fac5210b6e0ddc36749f3848e34640938ae884870bb438881ff1d52090a240c2472a9a3462123c24709024bcc4f98c8b048e12046168cd71b4a07fc9a882111a522f144fa915893e727cc6cf824709024d446948bc5058a09540fc8c8b03d645044fac2db15d127ce123848113ea27cc162825526a20b1492686110c3209742ce85a5045e52249b68311004512065a687f510061ff490d8d29178a30b411084811b5a46bc66b8da503fe174c1214b4d85c6322c17295591b55120666b8247185a175c12d82e51b562f1411082e3191618c42de8ae91a52093432b86a1093254bc9538d6f0ffa1fec2ef84811b4a13149d88d8684b7096c11682ca8903148c97a84810fad0d1e308841c848f091c6d6811d178a19f496b8dab0b7a0d1c6a58ae909324b5415f82e31916557497b87fd0fea49c45a686090c2e52125a6d2d71b5612645e285bd2aa62d34a73937d09120df46b75485893218948ff86490cce36946c38cd70a46104c97552d5a5ae36ac5e28ae905c234a44fa89f327025214a678255257a335c61692c723fe369410892d4a99f52149c0955f0b920cc4a4454858c8e190caaf4347848e36b496b8dab092a0e2c6948bc515d20d0c25594ce848f48e4aab84cd169a2ba42628d87099235bc2568dab0932091ca428ae91a522f146a58343299d091e69484ab06fe10641a38da519ae521c3dd85650122091c6165557aaae2ba2aafcd9f270234a45e28c8b03f20b740f59140aabb322c6948bc50a5e14a40fc8d9f2ab707ac7515557823a555c91c8daaaaaf34a45e285bd05c2126495c87f50d1217dc2f984850d8230b44069330a57349c44018487090a16242fe86a0a37b17448de4d29a572322c6168255178a555c6d585bd2ab62d34574849919ae0bec6d68797250e199425684eb1b4a35bc29185d106fa34a2aadcc2d05f2335a95cccd725722d3417c8c2c9dcf104c77355598c622f1416e85bd2a9e1a2295cccd72aae36ac5e28ae909324bdc3fe85bd2572539caac546386fa518aa73c4131b0e18048ee8c2d29ce35ba95cc24d2aae36ac5e28ae909324bdc3fd863125ea3694aad86570cba36b495c8d86aab72f1424c92f70ff618c412692f51b4a072425692bb2ab336b417d8c2caaaf4b5c6d68c2d05f6335aaaac4a10b764a9aaa9c4990242554c243848506fa104c6b791dd1b0d554e25684cb1bea35baaa8c06d0045553e24c8ae89bf7))))) (q (q (q (ReplayFast.packedGroup 6 0x76413482010e321d0c14f4f0386123ba274ece9d1dab19ac9d84ebb8a56016402289611b3e3c442a78f189d3b19b478c4e9b8d56393634f8242986f14ac2978241144b084475e494582f237ba432d54f0a7705c40b98dea848714bc76a852903f214ec121852b0422251474d8c3705620bb48d28864928b14bc76a852903f214ec121894505163a7475d852b144a393429d82430b52188495781ff0596288ca654c378a5614bc1088ed50a5207e4726853b048625142d486211d6a3a6c1468e41008230dc16593bf2996387c1348942986f219461b81eb173930de69282ed186d3aee8d28bee9c9b090c29d8ebb05f23b545f782430a763aec17c852f1daa14a40fc8945234a393275dc52f1daa14a412181f90a76251458d8b551d762c2a76ad0ab0a5614bc10889451e063ad451286212a92183414282430a760a4472380bb02123b5407a4f038c1a251431082850a5614bc108853b04860a341458e41008202ec08480f5128a1884aa48ed588be018275dc1eb1c9b3a7414589391d3514ee2948ce10a762e342dc8f030b2e18343479317059a0b9476a8c5319664c741128eba8a7725b44b789450c421834855853b18a60a147268ef98c2a183433b811526d539367818e4d0a76314c55490ab128a18843068285061225b44b793b11df1345e68b87fc9df349cc74c453b980233b45c682211c9a0b342958ce70a5233844a286150c1a07ac4c487210ece14eca1185651df13c0e2958ce70a5233844a286150c1a15942b38ef98cee33aa76ac52919c20ba45c681eb18a5090e12189451df23b546754ef9848639341848e8712da25bc4a286150c1a19dc2f78f030f9e142c66d4e4d92da25bc4a286150c4214a4297860d1c9a19dc2be806103ea04541408ecf18a5393630685970d1e33b42958ce70a5233844a286210a5e33ac2b38ef9171a07d416e828118a5090e4a282431c9a30fc76aced50cda4ba2726c9390486251430a860d121e243476a8eb90cee0a3c2be8061021e393231dc63b1d01553e71d81851be552d6017852f0a5a01cc05e8022a74b04a40938a4ca5bf04a425a849125bd496e12991e5844a49128d2cc3703d62db26ddcdbb05be0b446984dbb96020b4c55d47dd9c82396c2a78e528c774e9473f4243848636ec0ff863a8487090c295852f0422469475c463b8a5614a46d985a90a5e4af464d8bd703f2556a121c7dd04a614aca5a8243059a18ec3a992510d8a496c8f28dbca4b7165c98b954ea3cb14ac2948db30452094c31785b5248a14ac23791e4848718342cb868f128a1f7411482b10a5614bc10886210a5242ac140954f0ba607fc121925b1d35553e294852b1b662f5c4cb8c9aa96b1f74974d3b11e193be69d88ef89b7714ac29782111d711f76295852f04223ae430a860d128a159433b85970b3e4ba485585f10c4214a42958a2503fe36ec6d98a23057a0dbc3ee806101ba0a12957c2ed234b06640ff8c12928b0c14a5a89451df20c2c74c91a50c4216a4161860d0b2e1a3ca458a66928b4abc4a254278cb6174c1769480928b046c1578621060a16a4161860d0b2e1a3ca5a829b0b3e14a42f8820b06de018450a8a3711ae509c4a252af860a046ca5a859f0c4214a42cb852b0c1a0aaca7685f106de01849578a149b7736ec67581ff187d54f6a9e8f1aa9cf539c746554d87920a221d7c5290a5a0ebaa9ecf290a9e3b0aa73ce7f0a9e3a62755cf110a6a3aaa512c96f144a07fc48754cfa5263a62a65c131026648eaa61c5970d5121964328c62a96b19d49d854a1a9162f7453382d91739522ea458d3105c22aeaa45c2d705aa2c02849c7270475265e98e94b526d125164a29093132d5216a0180889edf3dbca3fc1550286385a974c5290a564ba45e852658b2e167c2f843999bae0e64789525ba4b64994650525ba4b6509e16e82d718c54f96294852b06da15fa9ddce371bde05e472e4f6f9ede386a9d8c3731b3d27ce1be89f29db73ad42a78edaa72b0ec4199537d9e3a141c78d536d8a5614b4226834ca5f33a6c29a8ebca5d32f6c2b38bd6a55f28942b38a30a5274eec73e527b8cb24a5a939c42b272949966db81eb17b947962488da8a34f06b49f951a582ae057c71a842b1e5d449e21783bca15714a429781f4a14f104ca455093849e18cc11281eb131240f41374eaf9d5e14d478a4ff9898e4a2a4c2c0c327c925d65178a350d6627f21b8c3711b3d1f7664f8c950ace326a31acaff15ea159c57d454586f651d229cc36300c114de43182db127904fe16e82e1105d015602a813f26e226021bad1a71ff20f348d24055932604fc4c0805506ea14dc4c643758d5a0dd44cb4537827e11bc4c04375807e011477989770086010426c92930bba06644bd89492462239443e81ff09a20d160719092827f015427c813f132e0d143578992868b015427c83750a6e04fc4cb86b1131a170c31a83450d1914de01f87ba868b20fc246803f00aa01141ba83e907e613e44ba813f132e1ac44c684b306890dd627c8055001e01644bb853706ea265c3578993115620fc04491b312ea103c1fa91e48a6f12f44cb837589f2015409fc05700b24aac23d866708324b0a02ac13f130214e44bb805513263f9c4ba837b092212b402186b30d5e26344cb84611b9a13ac4bd819910fa2524914865924c901562e1863f0d1a) (ReplayFast.packedGroup 6 0x131456641f7838e39b40748f15040e019c701807f1e2e06040028e2b017a169c2cb8f13077a4b04376407f800a38ac0e38e6d017a019c70180e91e2a01b42d385970a2614449fe8e8b077a39441038179272201fa0e3c0671c0603a478a806d09f207dc2898511274e3a2c7898f11028e05cca128ea5038d07de0748f1508fa3c5a03fcdd700ce380c0748f1500da14449d38f1307323c441e686de80cf03a478a806d09f20014715803f296a39b451281f71ca201fc78b85131d1603fc1a686db1bae0e6403346db944a165c07485a7077a502203fc0e91e2a00fc0028e2b296a01fa0fbca251e2600fc0028e2b296a39b40748f1500da13e401780bb03ee48ec78b806300d6375c1cc8151015e021c36d879328023c441b2936c944b01b430a859f0a2228920e3c70b038d289678b86ab04861a7c77e476d93e2124450f46f3807e4c1a103c15d040d1bb69c88dd68d971ac41214539822a0dbc23d4371822207521a6c0051c5605c40bc8e6d019e380a036ce9d00da03a478a406d869a01b433585a70b2e12340e1820106e20ef2207c6b10d5a2baa1a6c06d0a5214ac78c80e91e2a0d3420793bd09222bcc2b38af8881f14a429584930932369c2b38da084032b0429c8200869b03a40e1406d81d201b42cb860d1e2a1a34151846109da103c560834d0a73124c24b8d4c881f169c2cb94d4869b2bac24785051592100c78942a3848a12442498afc84032b04575848f159107de05d91a683db0ecc04741c38b2e4e3a036cf1701d23c54036807f88fa39b2036c5a70c3e3c5c0028e2b0c2a167c05e80cf00fe375c9c9806d008a4b0c09e83f124c63c1203fc0051c56033c03f81c30b4e165c07483c51c063c5478b859f1e260fb41cc84fb079e34d20e1c0051c5604541b785a70b2e03a403f83c5019e00bc2cf840f0eda0fc2074c005085638aa067c03f29690216295852d19ad00160678005010a375c0aa81611e063a2a042c0851db214ac29780e90a722892074c0cf000a453c9e340cf810a3b6410c86ca800b070c0428ed9020a001472880b503da034c37980b500723c4c0428ed9020a009c295852d0dca1bac37886cd06a60d5c788834d087203a41478f7e800b070c78980851db2041406780270c4214ac30686ed03ee1d243758c371d76380c01b86c70e2a42ac753828504d2034c00281f1151e08041518ed525d13af6297852d005a554275dc1f70dd6021476c90ab1d4e4f5c9d48e6c986f02ac05780b11c06375c745806b0342027a0fbc1c30de6009c0e18f130dda021476c81050d9a00ec75e80851db214a461b81f71d4e09a44184c37819e1884295860d041a0a12376c35306ae4aba0e1c085038639b405b8ed9020a07b406986ed0e963aec98b41ed810a07b476c41c3810a3b640e181ed84d21b2a0e1c085019e188430681ed1bae42ac753828503863ba41198a508387070c1848e8a8e1b067494a41ed819e187c3068c368387070c05682068387021476c81050e1a070c0f68efc9d7708749394c37a89a10da386c0851db20d2c365d0ab1d4d0d2e38686e7289d07b60c1817f1e2e51547014085810a3aec36581ed02aa05646eb944d1e2902163658085040f453c6eb4085a53a0d2c10390ab1d4e0c2c7458103010a08cc61b529d815a3aea365c30b0d9549ce2f78f189eff24e475e46cb9cda02dc10386e71d164f1c08180d3069709849d78ea704d630da0f6cebb03da380c7bf8dd700ca081c49c8ebd0de600ec1a58f131c0e009c08190ab02aa3a9ca1682130d961c3c370927302fe3bf2939c09707ea07127bfc3050a5e14a40fa8ea7040e1b9c774826b011201b473680b70296034c0818eba83db4d4c49c8ebd040e1c548558ea71bae07b461bc3051dd107b611981ec8de7553c789434b86a630da103c9391d7a081c72880fd253a009c01d86f306961b1c9398f7f1e2549ce0588eba9eff0dbc75e82071ca24a74379834b0f8e1854310861b0a56183408d8eb31e32554c21c92731efe3c5c78885110a9e11ec335856aaaa702d407e80e905223bf21a5ce510a5614b41a98c371d663c641ac8f1106960d341ee83df08723c5c70181930f953ace33a8370986f14a42958c36840f081c77e4c379d6619d42bf42078b5218841038c371c063a7412182fb05fe0bd418282c30d3e2c740d68f169d3b18542a6c59f0d49081e30a859f040e1a9412142079d7a1c6c38685a90c4214ac296869f1e2e0c2c1828e8b1dd20b0c0818157253a3a742f7854d040e3c6274ecf1301623a72103cf110a9e081c1788198a753069c94a529d8a5214bc1099556a4e710e4295852d087a0f5478851a58076085c3634ebb86163a2a74ec1bb27520732100ce2b12723af4310852b0c1a0a6c10090ab03fe3a9c1428269151d14e69398e9d0536185430691a5023219dc75d8f190b3e165c295896319c6153c78885390be146968d2805f00b6015c64351a58b3e169c1b987190bde00fc0228f131c060fac94e8f108e33165c3068d9f26b20c243474201a34a49ccaa98e9d042a14a429782a50e861c6410081d92aaf07d475355539d3a00bc14d85970c1a041c0808e8b1ca201042158f150d1a0c2477486871df233a2aa7c0af0156375c9a98e02a34b42ac93991a4a62f3a7415352e98ace3c62957d36d1e2149ce1458efca34b38ac08282151d4e)) (q (ReplayFast.packedGroup 6 0x38147088e0b1bf2153c3b640e982321474185806106123a74141407f807e018203ec3c924ca019e1b58d9f08de046401986150b3e0ccc9b586ab008200fc6eb8e0c80cb001403f806500fa0014074852b07920a240338333186d0e6679483cd1e450cce28984270b4e14a4296836b06661bb408c86150b3e16a431087971ce20b2c12184611da6071e41f885f01b220e2074c00501d2071a141c2830485071e1d78369038e147430a879704860c2c18482838c4214a42cb852f0c1a1a5414181f91d9e24fc357892883ef3b3c41941c7823200cc030411787924e5a04cc515038d02460fa8e4280fb14ac1e482890a5214b474683cd07a23a3c74a8369010a0ccc6e4838b285a1b5c374842f0c2a167c70d85590a2238ec2258e6c80cb01fc002806500fa3a3404c852b051202442cf85a7076d0266294852d1d1a0d84199838b0a560a2404283dd1b923a5436f81971d0d01f600285290a5a01f41b4808506660e2c08b8dd90dbe05bc04c41178a5214b41b4833301ab14ac04dc403051101f6002803324ca0db403e8045190d01f62d3859f01220fac002926506da00cc4238c8680cb01fc002859f0b2e07dc03283990be214a4296836906660e2c03e86df02de0f8a04bc0fd287501f60428369012200cc06a8dc700d21e2c04d8049012e1b8437486d31b8a010403e8117017637440828dc28137021404d89391b9e09046ea40d5810a0cd430a859f0b4e187c1f1819b033e371422d83f11bc610f4566409b810a02440198dc70f1601a404d86e10dd21b4c6e2804100fa02cc05d80d51b851e2e0c58dd487c7147423e43998a5214b41b6833307160cd41cc86d7285a17bc1b680910b3e169c1f143998a5214b41b6833307160cd4048859f0b4e0e640b786df0f160f8e1f58ddb0232211c1f1478b8dd218542cf80850da637140d186ab1baa39346f146d38ab210bc6e14099881611f2032c5290a5a3a3c1b48085066637241c58065014e021c3698ea5013224e473f82411d0d07de0fb878b000a109c748478b83ee169c19a859f01220fcc1f580ab00fe001430a84270f163a2c352878b1d77144c2764e8b887239440b7819f034610bc7454e518b3e165c1cc85f0955b136c27481d48f1718542cf8f2d0f162b3422e8acf096601b23c5cf2d0c2a167c262806c840f0b5c34441f7866a0d5c03f800503ee1e2c10345578a5214b42ab478b891a169c2cf83f3000a14a42cb852d0f160f0c199836d0be11e2e00285a7066a167c04883f307d6023c08c884706560f8a103c5a70b3e02441f983eb015614a42968e5d0f16289471d88472726386c1b583330716156410386ea8f1712341f985a70a52165c29683c30aaf0dac19941f78a0a169c19a859f01220fcc1f581f7092a2b5ca618ace83ef0cd41ab80ab07f21e2c75294250b4e167c04883f307d6047409485a90c420b2c556407f800a01fc0fb8e5d084e3a440a6842f1c3513ee05580910b3e169c295828919260f241f683f908ae1e2c432855683ef01fc0fb84fa9c47388c0a581491ba5388e6e1814f1c4513ee002842709f60db41b4926489f7046401985a90c4210bc27d80610596049c02a4d359bae34d227dcdc71ce6058c70b41f7812200142cf85a70a5602140fb8289076f4e9c1f641f780fe13ec00283b70b4e02142cf809107d607dc29485970a5a1834217836b0a260464199942103aa39440b780ab1ce210e4745868d1d4f124c24c8d709d1739cc7188e5707fa474c3e54e718c2a167c736c6a509d90e66019836d07312bce24b84991a7113ee002842f000a39b404281f70a5214b4579836b06660e2c7458e6f1ce239cc05584fb06ae0fe43c58ea51d4e4fec0cb8e689d4f018c0444e8b831a3a2c78e8f2501565094371879309fe5002745c18d029a38bc71680ab09f60d5c8df94249cdb39dc2178e33029a3cb41dbc3b7011d07de04281f71ce20c24778814b02a638bc21a8f249ca3021473883b71e4a054c1848ef083ef14ac1e48289079a39bc04783b71e3a05342178e2c810b14a42968369272901fe07481f700fe453c0424e2b9e5a3c7421e8e569c070bd41214085800a18542cf85a70a52165c2968af306d60ccc1e1851d023202143558d350806375e30a861f0a560a2422d8f049a6b38cc79681631bc5335e0338c379e4e0f347904af3884e00121a6c10b264d01fe0fb80e9012200142cf85a71d2a386c1d883ed1d1e0f3c213852b05123a3470d83b11d1e3a54748816309f6372403f8a251c7610f422e846f069928960208a2480ff185430f807f137a116c512c0c31d790ec6294852d06d20ebc1998e9107622bca0fbc0e9000a14a429681f706d20ebc19983b1144a386c7488af382c63722512c511033e11f2376c19f0db7144c23ec11903a90e666cf8c8700ae11bc0ea41f7800a169c29485970a5a0dac21381f6869b14ac6b385291aca35a42b393e51d31081e3c883fa83ef0ccc8a783c2838f04440cf81d481d310bc00240858336075203fc4ad0c2a167c9cb806d8d56090a033c3cf07a23c6a002c6150b3e169c2cb80051c5601b40748f1500ce380c0e38e6d017a01fc78b80851d16147422e86a91e260ef41f686ab079e4e4412183991d42126455e40858c2a167c03f806d03ee1aac12181c71cda03a478a82070b4e3c5c0338e0308ba021478883f107a2) (ReplayFast.packedGroup 6 0xb2c73481990e3a090c17a934c809f14bc29481f50bde01ac01f802d247602cc1e483e107be001431086150b3e16a435582cb0486013c34f8efe809f00fc016806b247602cc49c852f0a5207d4023804f0d3e3ae2027c001061e14ac2a7833b03321dac0278ea305ea0bc45fd404f800200ac0ec812d0d6d00163108939008e000401585a90a5214ac7658eb11cee3c8479881d9061e14d42a7833b0ed61adc165812d1a3d000e07386f70ede0ce2000c005084e10bc2ab836b0066169c2cb804f078617bc0008e35000638b4032821d042e3884a058e1e80cb01940008005085e021c7108107009e370c05680250b2e109c2ab85a7078617bc71a80850dc200f41ac9220810f01940278005085e00046e180ad004a0dac2cb84270aae169c1e185ef1c6a1b841c5803329ea4a0c6f38041006a0114a168e151c5a1b5c07f83b4800302140028597084e10bc2ab85a7009e0f0c2f780650c4214ac3068001015a02a46f28dc1076e24e4a7a8dd91b9e42ac1428dd10a9e372c134840b19110006370800100ca040c04286d4800700142cb84270aae169c02780d5078500062cb8005084e155c2d3804f078614ac06d80970002026c6ec400181b6025c0e28065020602dc002836b0b2e109c2ab85a7009e0f0c2f786e1071600cc070942d010e018c000800327c20a0ca0980e900824db491d80c31cdd03a629580e9076e37aa141c0050a560ec41db82831cdd0ec670293a71c190a0e29583b728aa3c8206dc0b7000a165c21385570b4e013c1e185ef0dc20e2c03280331bca0384a168e7b1c2200fca2a89851e62504c72d4097807a01940818027000a155c02786e107160dac0198359038a025c36393e10dce000c06d808704c237149d780411b964a0ca278dd0838b00142cb84270aae169c02783c30bde42ac34a40b7800a165c213842f0aae169c02783c30bde1b841c580651c62377c79783b1020602b478e803d06b202dc0438003127202449f040b7800a109c217804f00ca377c0568e310206021437086d4810b013c00284270aae0e2c0328085038a377c05683b11e3a0a0c05b8e7287630014213804f1bbe165c2ab85a707861b841c5836b0a560a241db93a726da0f247058f2d1cae064c36f428380ca0014213804f038a377c05685970aae169c1e185ef1e5e021408180270dc20e2c1ac82831c1650b470391a512723b1a141c005084e165c2ab85a7009e0f0c2f781c51e5e377c0428065006600fc49c89851d8e4d1c72b41c58a120192070c0ad016f1bec36c876c810b0014213842f00ca1424718404f800a109c2178065010a013c05b8e310a0e38ba05bc04f229e0014042842700ca02dc07085070a02382c7398f2d0df64e9c372937d1d4a1b4a070c065000a021461b804e816f453c002836b085e00cc30f8621016d013e8a78005010a10bc1b580650066187c310804f07c602de01f806b247620cc066404fa29e001404286e1085e155c1c58065037602dc7178e1701c2379c0b982830dc63a943c9870b038a013c1fc84fb079a38b2141c06502e60014217852b0da60ff4aa68e2c81c314bc29481f5000a10bc05b8e1d010a38bc8a782830dc2155c1c5836b00ca00cc30f8621007e01ac49c94f52476387c71080cd0076084c083936d1c5a0d5c3c740b7800a1b840328033016e00fc035923b01664d2c90a40b7a29e14bc29481f5000a0214370836b00ca00cc1d8928301c214ec05b8e37000a00cc1b58832816f02dc0b992148a770194081800506d637f46f78e091bee37ac10c936d1c0a00f41ab86ec81c30194070853a876301940818041008a34d41d8853b816a485429d8944876300142ab838b00ca394c6f58e3706ae0ec269ac06507c600142138f251c1239540bc93e8986f109c2848f24907f0104419c10f00c11b860028427085e01949d0914f000a109c21786e100c90246294852f01211db60a194148ddb050405b93e08dd3372c9e68dd0876305cc1d846e18dc239cc0a08e308dc3051c0ac8e168db71b6c0a381451de91b6e739815f1cc91b4e0b994248d9700f401d8ebe8d2b24e472143e381624f8a1d8c3cd1c010a0e01380291c3903a672d83591ca501f655f84991a85019e30f8621229e0332032c065000a019c6f990ab00fa17bc74c86150c4218342178e1b076253d4740867706f20a143368a9080fb499401f859706da367c89b847526b1019e002807d00cd027635284f080fb00cc30a859f0b5210bc21380e9010a1474141847d007e06940d0819d00fa1aac69a809d247503a61b5859f0b2e394407483af9b3e17c2074c52b08c2324c237836b226e109c21785570066167c2d3859701d20f0c1d78e091bce382c70283eb029a3a9c6f783cb0dda38321d7c52f0a5a00fc03583ae81d3109c2958461192611bc1b59137085e00cc04280e9050600fc1b591370232165c9ac42839bce382c0b18dc081d318543068677050647c2033c005006610bc1b5842701d2019a1dbc3df0511019e0339264875f008c03ec61f0c4206840ce80cc80cf0dac2cf85a70a5601f46cf806708c2324c1f583e7034a1b6a03ec36b226e155c08c807d08163acc1db8615075d0ede2cb840326b2010401f80431bd637f46fc828f129d0ebe2018797159e1b2c56a43338d622b6a03ec07d00660da41d7842f01d10a0e295803f0086))) (q (q (ReplayFast.packedGroup 6 0x26e7a490230286405204cc98300d2264204bc5b50b7a22fa049c969127a0a7451440878b7a4792040c0831f0101fe259899e80d74c7416794fe80d318f44974067899a1324440406586c2161a027c42308621892024c0d9154d001e30480070f2e2aea003c0070c722ada003c63f0d5a2ae2001c007000601240278007015617bc72a4049800e000c0248e550156013e9a98dea8093000c0f68007009e395c0e18065000a001c02440659cb618543068e470cee19b4151404f800a001c71d851d008f49941b9846f1b3d001e00180470112003c003802d06de321a026c28f281d012e0358000808f001c001859f0b2e04642f883732909001e001800500ca00140338e5d0172000ca0c80051cba000c0168001063614a4297804d1be6219403481f50bde39f4a678939000e0114027836307ba06c4941863b1645001e00080051d1a0c3c74c8047009600ac73f94e703b2001c35b87730e360cec049820280cf000c0028001063614a4295852f00ce3a3c03f8ebd008601140fa85ef299e539c502407f8002001400180671d1e513405e806b863618340354067800600140558df3009a033c033406d87ba013a032ce8f01564d4c6f9404d805a14bc29686f280930c2c71d4003809a0d9400180af0092029c704803f000a3a3c08c859f0b2e1c642f8404d8006029c05780491c1200fc0028e8f02320c2c02683730e31013600180af127254f400180af12723b0c72a80010636169c2cb83c10a563b7c1478cbb01022a8a024c04902320dbc00180a70bde019402280851bd638441858dfd127237e41478061000214a4018804d12b50196185806d0bde24e43ee806500fe3844702854f1bf1019649c86210a5200c40179549010e019476d892d06123a7a043c6212a9200bc0188ecd27463b94147891080db17bc1b786210a5214ac49c830b00da01fc018802f140655244af89332746000418d853525f24e7c1478e3e80ff04641b7807e80db14ac6f58df91bfa0a3c4b0895f190d013629a8df680930dbc00180a7000a000418d85290a5637cc01f80850bde24e473f94e700924a0c01894cf1405012674c8e3b0c2a14ac3068e810cee0a3c3368ce28007000c6ec93a71bc618542cf8e9b1ba9000e6e280010c2a187c19a830f010e370c05a8049095a10f422d804d00da025c04c8dc103260f440014099887a000418792370792000c0ca8dd4812f01b421e8001061e371c0c4800309622d12036c43d095a000418786150b3e05bc0368002809b00146e480010636187c3068519086d01260028dc91bc601246e081a50232144c00281d51b9101266f18087000237140028dc90636187c306804d023210dc0028dc91b860124a3583091b8e374c711878b0d36098413593af1b9501360558ddb0bde37946f180051b92370c05a8001061e0124026831b0c3e183421d8119086e1234a3583091b8e388c2ac91150dd61d9419185332445021e6e280051b92013402580010636169c0438439087a378c28980971b8202ac6ed836f0a7217bc49c866b1bca10ac6e7854f27da0f2419d921f0ad5025e21c80051b92069474e84f0810f00041878dc50636169c2cb80870782376c0558dc1019e371c05c80971bc60f2c0c48002812f02ac6e089391b9e00146e48dc50002069404b8ddf072a144c1858dd10a0a0a3c65c409782224fd2043c0051b9200041878dc5009201340438dc10bde379404b8de30132371c05c878b01ce1bdc3b7833d0a9e24e46e740978bde37946e0802f066a000430a859f0b4e187c294852b095a0f4422d83f11aca26ec6b385350ace1ba46b4829b1df1021e0028dc900020c3c19a8dc50c2a167c30f80cf1b8e02e404380030792025c6f1845b0136146c036c11700d9026e000831b0b4e165c1e29468812f04440d2851503a9021e0678dc7030e3752002c04d000202b4054800527a637042f789391bca373c0428dd9061e153c0438dc50136371c05c8171012e02dc19e83ef277102de0428dd900020c6c2d3843d1bc60f84288836f08564fb204bc005015a021c6e293d30152370449c8dcf0bde37940428dd90a9e025c01f86210a5618346e1836f250642ac6e882851b9609a41478c4c813700040428dd9061e033ca2a8dc31bc605f421e941d0f95021e056800527a617bc6f280a91b8224e46e780851bb2153c04b803f130a021a04bc0010a5214ac0188a030a6a372a043c005015a02a46e089391b9e4f4c2f78de5010a37642a780012156372c29a8dc70c2a167c2d486210a5214ac6ea82cb02ea06645a981ad0d56380c6194005800a4d4c1f14005815200140438e05000217bc708852f0a5207d46fb8535005a14ac1b780971bd624e46fc854f140a4a0c6fe828f19b9025e1b7802d107d000e024804d0005021e0548005000217bc708852f0a5207d46fb853506c6013c1ee81ed1c1a011470584fd26da383401681bb0b3e14a46f5817d250637f449c8df9051e2c8c66a81b1295e0d0a042c3df009d0016002860d289a000418d803f272601ae30f843680cb000418d8eab0a9e4be2002c06b000a028a027c52b0a5a5102002c03f005a01ac91d80b30bde14bc29481f50c2a167c1e483e107be001402786ab1c9a3c32027c52f0a5207d41e483e107be013c49c80010c2a167c2d486210a56398c7308e6f067607642a787710d56) (ReplayFast.packedGroup 6 0xc4019805b01e6260a02dc12d005a00240188033012e191445f82d712b61c4412982ed0ea61d449288efb00b6039c504405b92b601fc02d805d142a54348d78a02812f025c2e088be812f00b416b8097027e04b4114802d0b8228244ad85c50c52094c17689a3092a491209fc07f215e1704509412d801200c401988f701e7170432240e9891a03a204bc02d001200c401985b30c8a025a034c3b5001100b6034802d1366241c00488cf076a26444b488630127088416a94ab0aaa1c42016c06900fe28d4004864706b21714073805d012601a403f8a350012191c1ac85c501ce28a45068907005a003401891af042228742b383b5132225a4467836103fe3e4c119913881cf01a410540818b5e0f02005c65b290100260048069041617142ca8033055a002c03f805b001a01741048dcd217a243451a88d5142a26e40798a228013002c02d8009055e0204943879701ce04b2040c1b100fe016c016803100ba28bc4b688d510d6285409f829d03d602044dc413f80d201fc1db4009801201a41754093a35e15fa005c05b00fe250c04982af126e2444006820911b2002c1c991af264224cc07a81ff027e24b42e094d2827f017429885670afe42548428e1281e3393c21b409380fe03c2004c07f0012024c078c7d31285024e034820b0b2a01fc04980f1217a28d2078c07f05ba03c2049c0690416171401982ad001a08246e6809312d22374451895b1296257c079c2210ba60e3a049c0690416165403f809301e342f446a409380d2082c2ca8033055a01fc02d805d012642f450a4093801a08246e6807f006207ac89987d3121a07fc5114009806201a403f805b001600340048a2f126e232451482dd04120abc4b181b1141207ac83380f50d4603c2004c06900fe016c005805d0012250c49e88d9113a177448886b3124e1ae491880f3124221d409f82f926e900261d88009025a1e5a004c05b07620abc2ee862d00d2002c00486b924620a8c079813707c60fbc049829d12a221dc7fc894a87df002404f802f005a3e5482290971fd243240c2814910410f8e03483e30a6e233a1f1c2dd1c710ec603f83b111a90ede1518974876301a403f8a3505ba243402d800d00620174104896d055e0a7489d914d03d607fc50a83b114450e4e304807f0f2e250a1c8c24f04050d861148dfa867718cc988406986761f4c034433b80d24dc4096879700d10a4e1148225112d080e327929680d301fc99b894311aa46cc4dc886b00d201fc50981eb0b722434110937113fa00b4018808305b63e0c11d82e50e3e1c944ca92710e0a1df41cf41d983fe2ba203fc07f040606c45068293119e07644c883b5127a07ac4fc833b136600b40188863010612742558f8883b301fc101829313f2076423089df0972195446789070bae0bd43508807238e0e444b44293840601fc149845d13bd0a4e03f8203119e01fc101829313920cec4d98361120e175c11094a510164d9c17d8968852701fc101845d13be1954101807f06c2241c2eb833b136606c450685b706f6233c11087d710161b3c3608413098a120c999848d0526223a1c8d51110c50d862908523141a0ec450e433b80fe171410582a303b1026617a822929c101fe03f80990676209c1b088c90d624dc445b436184060d842db85210bae4e0c16682e5115208a4a41434385aa07ac45c936881330cec1108069040618fc03f85bf068621449b8841d010627a416682e5100a026203fd1b30c7e0cec2eb88430b864cdc9b8841d0d1a246c03f82cd05ca12344b982f5049e049c3ab80d4868716e4290863f067608842eb805b00ba0e4499b841d06f620bc16682e50fae20f43a98342872316e4290863f067608842eb839106f61f5c3d28dad266e47bc48a43918bae15121a1c2f51ddd0cee03488f7266e148446c863326e223c4358890127060b94471824f07de11848d988ed252e239a19cc2691f2d0c8e32391d88407080c1c881b10d5a19fc19d81d91412232422e862f06460ce44ec433b83621abc2dd867f0d2e016c02e846f1c1e0cec94f83b5055618bc4bf80e9091a0d0a1c8c6ad04060edc0d8839111b2225c48082dd08c20f8a1c8c6ad00b601741c8889d126e1184490813f06710e4635786ad0722232423788b68723175c356822105ba0e3c5048461067227421c7c2dd0b7614840f5839323820e3c97b87fd0e460e443eb438f871e0e6c849859287270b742dd87b10f721d9c16387270ff608ec1c992f687230e4411d43b78c5e18c41db43ef8c961954480846111d90f8e19c88ec87bb176c96642038cfe1ab4357820304161714237899e840726b41518202876f06c449643b18b820ec21dac02f0062191c17191d8876300c40198546872b09340c94363855619da1b0c8cf00d222fa1acc031006617242a5434385e20b5c92d433b92d21abc4ab4339898a4a2a191c2e110b90a8e251901e85073e9c29a8fb0840746cc0ecc1d90d5a1ac44fc41d9848a1abc51441bb80b600bc019805d0375071602d802f0066017421b901f26b906ee9ae8436836300c40198643032b17042a541938a423baa096c05b00ba04b2073c50d01cd04b6333847a822f477c2c8954681d300bc01986472a92188c21b40e7805e00cc3048617086d038685a932f20fd036e876912b0a6a448206ad38d090902de81594cd2171)) (q (ReplayFast.packedGroup 6 0x48c2163c5d1066e0b1c4d592170aca130c20987ee858f17449b88a270a4616ec1bb84a10eea0b1c24d88c6894316ec35f84a110b5171e012802b06f612541d0458388de4dc451385b50dca1ee439388c726e2289c0128029093608ec170885a8937088447f424b8936286c1258855092e46cc4d3424b8496215229fc029005618cc29f424b8936286c12588c105b64cdc498424b804a009c12585850b06171c0cc812702d647e437f45c78496230424d8a1b0b72484450042c98bf217dc0128027024e05ac9d986fe8497092c2fb849b1436009401586e9134e0dec1d087750efe49c43938489090654dc08e8199059224c43198a010b8e1aa44f69219096612c44e98a2123ba26fa164c49b143600a4173825511820b2410f91c48dd3126c8d98a1a8497126c50d8025005200ac013824b02d61c0c309877b0a7e4cac50089a709520cc47d9914f21b9092e08e81270332126c50d80250052009c17282c5181a493412589311182087c139903d04751b8647c86e48937126c4f686b30d5e285c3e98a2089371b8424d46bf804a00aca54449b893626fc3748a170d5a28842ee923112ba221c37588fb0e3e23042ec809505f21ca435f46eb804a00a411a88c08dd31bac37480250052230411d822111f51ba6390871f0ece200c37286e914011bae2de88c08dd3126c4df881d0da628844ae88fb0cae0beca97449b804a00ac37086e9134e16ec24a837b07421de43bd87670ffa1b94344849b140218a44f685c1142e15dc71e449b8dd2269c24d86e1103a14ec35986af1402285c3698a208dd3100c1bf86e1004a00a446085bd0dd212349258a010dca1ee439382348dd323042de86e1004a00a401594870aca08d439087230ece1ff429e8689140218a49b28a168dc31b8442a46e5805200ac371c62f0a7d1b8617088c0825f02e40c3812e8dbf02f40d5813487a7196419b85d109860df4209878507a5002600494ca8db300249b546d580124752369c0090e1115ee004857a8d8f002498f438580120e12232c00908c91a6e0049514881b0024206425980120962322c009250518ee00492c68b6f002476245b380121f3a2c9c009190d161e004926a8aeb0024920441b8012106a2b5c0092409156600492008047002401145578cfa04e22aac5d709f514ce0ff85328a972e3c5d982d914b1151e69382fb05ea32ba2a2c07b071114ee3178f1e8a6f19eca77453395d248bc9b3451d801250a228dc10101c9141e333925c89fb17448534343844a0d0a1ebc4c307ad1206179848089f71954596446b8c663b021f1c65d07c50ede2ef83b680170bb4005406b844a01aa103c5bd040d116e08594208877175c3ab43fd8ba233da1fcc4c725c5091e176824687df191c96943e78c8e4b2a140c64705010a1e323828687cb0bcc98a43e3882654221dbc37f27350ed632d925287630bfca9043a38c5a46b2029c02b00a50e4e0048373190d0e3e13e81da825b0e5c096436d85c20b7454a4359823e0e8a1a5c39722450cee071833721510c561b683310afd0c1e90c91eb0fb10a8ea43840306fe177c296852b0002505c18d83eb27be4cfa149c009290e100c2ef837f07ce510c1b3920108d6367a142c647050908de22592dc841702941f287f0805b17141ee8dcd0a5602349c5802d03be0c5498241c5879212c46b940c1820a05541a580c08377009405386ba83630cdc9a1413f80124a12096c0ad0ed903ce10a828f054a503407540f181e236bc24e8b0081e3126c2508aec81d30b3c11281eb0b7208dc3fe40e7849a0a7419d40978036007c09e407f96a22c841788b2a80c300240304069801247b4a96405da2063f6c1e6910080b717042bb9458806705249eb4031851a4f62017cff7048245a2016c5c50bb61024006c5750be10026004800d04965524323830529d90036016805b0c5e16d4290807f00ba00bc006896d11ba08a40188689248a1fec17988770f2e1a8c3248ee712a100c6006805d005a0b5c451400d805e0174016805b0c5e16d403f800d121a1cf4114924505b221aa006c00d005e0174016805b0c5e16d401882d7044a386492286b305da23c4a9d8870806300bc02e802d00b618bc2da80310d121fd48f18711112d00c602e802d05b2209a006c02f00ba0034016805b0c5e16d4480896304520bb492282d7119100be0168687091a0034004864703761234016802f203e252c2508836805f0174018829b001a01fc0178a2f120246bc1768247143100be246802f091a003401680090c8e071424a88e6805f0174328802d00b618bc29080090c8e00bc019871101e21d4202ec0310536003402d8069005a01fc4ca88e3128e262c32886b312fe177491891af10f6066417c925280630024006802d00b618bc2da806900fe00bc018827f059a01744ca88e3128e262c04b86890ffa4944a3991af0331025e074800880bb0024018802f04fe0b34016805b0c5e16d4149805d0012552430c807f012e1e5c48640978012552430c87970e7901760749244801b01fc00687d3121900360188009005e0aac13f82cd0e9e188c125800d045200b402d862f0b6a191c3e9873d060e4912006c00d00120824016805b0c5e16d4034864700fe00bc018899511c6251c32f82ab0cee09fc41e8565059a373407381990b8a1b144b987bd09421fda02dc0690012) (q (ReplayFast.packedGroup 6 0x1314329837b0aa6120c62d8d15072a1e8a3c5c461180d154e259865324321e943d19251251e154c148928c8f0b4e0c1728583033246cc9b8950f091a11849c28c09180e300c5368413060e16fc0419223180a0fcc9364783a3664dc43e9938305ca160c3c18cfd1a3a06641bd85bf0a4611846898c1324320884a8c4783a3664dc43e99383059a4cdc2c187831982314c5548ce706f616fc127812728f230023c1c2250fa6094c1768461185630c453f839d18351dce3b98b9d0ef32e341768b6c8ee74e0c172877105cf0b9c5c0477185ea0bc45af457188ea1b62173c2fb16c10a8e323825505ce15c2149c293054652da3b6c1cf0db11d9e8a0916d04d241523abcd6f20a911de9e581ae84af095c0fa413b8eae2f445c3813b179a036435686b1172a2f3c93f8bc082772e1c3ab8bd102762f3c357846f1781074e0e9847700c104ee9c182e5172a297c9b88bc10eae2f4417884b302751d5e3ab8b668ecb15949444757970e45cc3b68765170e2c1c17c81ff0ece2ee43ab8b950452094c8e6929b1b491d9e5838b8723ba2ebc04a87670edf07fc2e982f90452094c84391cc8edb12b427484eb17722ebc3b2876b8cba07fc19b879b15d11d9e3ab8b948ecb46bc5e542b984520bd415c413b824e46cc5d2837b092e121c360852702762f0416693f88dff0dec37f4757a4722f3c3ab8bc122e6138c5839239179e1d5c5e091af17961ae45dc8659250e2e1c26f81ff291a2eba3abc6b30fa62f323a7c2db17391cf612e813105891ca6812815b1e951c9682a9045051640e214cc299087a4952106d20b0e160832390c4af25151c6e3598d988e330cd41ee470b8ade53da384c46108ba0912381c5c30bba17c2380c28104ae082237fc49328c91bee29384b325651bde336940e8de70a4422146ed85ea4cc2371c37b092e120a370c4130325149e3578527101a12cc37686e10abe1a8432b8bfe8dc3149c37086ed0de612cc1ee83350ae60f24a4386e318321954209926924311bce37986ed8dc2149c259880d0bae1a8432b86550dd91bce29384b3101a14fc61d46e18a4e1ac43578ce90966203435885270d5e1bca293c5c30a4e4c6a09dc1270275179609391b08b8f3ebc11991468a4f149c259848d056e1b8209dc80d0eaa04ea15bc80d0a7e1d549c19337059a0b942c181990bca04ee15b86050275160e2e393828a4f1b84259880d0d6214fc3aa87b709f2170c29393370c7e12a420e82cd05ca1b4c37b86fb1a1e1ba42c183408df746a409382b88def30e40cc8eef192d149e259880d0caa1a842eb86b10dc21d5499b8beb0c7e107453d82e50a4e303a370c4b3101a1ac437086af19d21bce32b86a10bae30f2374d2e50ab51b8637486e10d5e1bb62308cd28dc31b8424684b3101a195420986a10b121bb2374c6e1091a12cc40686570d4254bc2c485d70dd2104c376d2290f464a3c375d2b707b91ba635786e39842261c61446e18966203429f86e10cae1a842eb86af18751b8635784b3101a14fc67246d394c62a449b48ab68bcb06640938a8f26d229822e3c6610ae60c14874458398be2e642b2931d1a4114fe2e788c28277035415c85ff027514f635485950d5512863dd93df29bd0e7690c812728c10e060e78060863316fc041812729620aea189c5bf0e461dec04191e6858f0e0418c42738042092e20d8318847738948c8416b84960b1c0b582cd0052009c18982e304e627dc430893b119a0e744b3824d0476282c29f86330f6908ee466881f004a00a401386d314663c044b385cf120a088417d823b0e3e1c9440187050d42140c0b6439d8b7216fc5059365136109ce2c182730b7a22d440b88bd0da61abc4694273805200ac013839d094209cc49288b51096267431891e90f062552139c029004e14f431885c70d121fec39a8835049a09ca2e3c02500564a9c3fe877b26561abc40d86d3136d14f640c86d30d5e2502250d365073b009401488bd12564bdc3fe87230476088447a431384960e740b582cd05d6191c1558313131e233411287d3146614f4a438677138e259c33184a113b914f60128029005615942bb8a0b0b7214f475b823a86270c4c37185bd004a00a411d87210ece171c3e985e50d5e4d944f345e5a6ca28421cec16b059a00940148027073a26c4456884112e216f4112823b0e4a1c14370439d804a00a40158027073a27dc430898f119a08942df823b0e4a1c143be85e4873b009401485bb06260e744be884b044a08ec372c71f24e2478c3f4439d8b760094014839d04761b8e112822111c10e7635780250056009c39087250ece1c143be85c7073a142c99d8815109e1b4c4344313916a1abc3e988d285933ed47c8854f1f7905ae17482e526ee0b34015802502d625c441d88a712fa0dec2df932b0eea49c4914846112f105ae012802b004e0c4c16489191136049c2df816b1a1a4caa189c025005200ac420882506f616fc112823b06260e82164c025004e0b2438086e1824e05aa164c24f0052009c39a82c904e51afe2bb85f08bcb05b4285839c8b8f00a401585b50dc5160e2da86e10a7514ce2b293868943126c48244798c6e519c23c8060858f11bc163449b85f614ca163c2c708ba275a163c24b0b06281c9b88a27058e270c92b89ab0b760dec20984950b8e1dd4938848318ba13144458a2d0bca) (ReplayFast.packedGroup 6 0x18643cb879a8f5b1acc57f479b8f360bc41768a7e8f372aa43c9c2f514d51e463c882f305de29aa3c8ca3905da28ea3c7c41324d253423c5c4df24051e1632e8413092a1e9a2bdc6370af5092604a85d91922092439f85912a391de62d3859f07d5078e31281e30b611dce09382bb244a3b5a3b8d017216a05547b242e7a23241840a090d684bf006412f428385060b9a3abd0bb0a16438a281c4ff0a0642da394d3a516651c4e0a3814120d91c1629185d9044a16fc1bb95070d9e1d4c3c493690e221f6462446fb83fe3fca02fc05f01be08aa370c4c515b51b4625984af177d194e32b86530caa333a2e6c24f0b991ad617682f519810b9e1738b9c8c4f05240a190248bcb13c492c84ee8bc7552c09e4405880a29140938b2a880b04a40908ab0863f0c7c2028b51098e362a1cec2250739078e0f1823104bf005c12f45cd849a32a22e3c4132551160e40186a08aa705840ad902c86af418c8c38faf02c20d5a27ac4b3098a31f225ecc8f095e3212202c4cd29e50d5e8319187228e171c1ab4401a3c254ba1ffc3ff1eea44240b0902487ff1d5c0ab872887ef0bec536439f8cba4a5a15bcfa320b20554887407f80fe0bdc15b435784d62942119c2330a6a04ea19ccb6f05f62d7215bc2b719b50c7e25a84b3095e2d1a15bc2ef1a390a0e3b88778805300ac01480251f0d07360e68d1d19b60bb461841cd839a302417d8ca8839b0bd41788bf88183049ca314065866e2eb2019c6c10e0a0e7a005d3830612002c2be803300ca0304a48816ba9d2043c03040c1aa1e00cc3e9850d0801024e08781ae80cb543c3e9803300ca14342794065a6ee4e0c99b950f0aa6178c182808f001617bc3e9853103f6109c2158065228e45e488d90631f5e46548cd826902aa0e5c54240658016159401985e3056e154c99b80650f09019e9cc84c1097a12e459f406588ce01942d9400ba7064cdca8785530bc60c140198531084e1f4c8748663061207ec005850d0b6652442f2806580ce50fa005c5c32a1e4ddc01980930be217342f18531266e07ec2c191fd2706023c1848553060a43a433187d3084e10ac15b866b091a05ac0e68353063e1b8402880650506002c060816f09ea179218fd149226a43ac89e9033228a3e1410e803b0206142c0588155244103063708065050605540058a8709aa2a52005c15501822a3c540800b14d107362f18531266e07ec9c183092a1e154c18290e90cc61f4c019842705ca11d43b98f050bc9024e28b93fe80cb447429a911280a3419429a905a80674e0c182938326ee023ca8785e30a62109c99b842b0aa619ac2c1848d02d600cc87491fd0612198c0fd805100ca1b848a49135227a40cc8a18f8506ba087401d8107012602b44098f2b051e05bc96e90888127055419c8f8480cb43fc8758269204901462e1840500ca170c2029337056e11d4030882f1142244c04988da8067170c202950f0066145c02882b7266e0734129847512261b620e6c565039a11d415b9383059a4cdc36c882f114224a41128461073a248a028c5650bc60adc2a9899708ea1b6445d80510fa6235a0e6d3770bc60adc2a98065132e22bc3684065a6ee4cdc48e86d080a30adc2a9950f091a118423a86d9116620a420981270df500ce2f18531266e07ec9c19377011e0f24a87842b056e154c3358583091a05ac184806521fe01448759025222e3dd4082821904d202bc15387450e921b9c3c886cd00660fec41891bd113d019629881fb0aca0b34335867f07ee189c032914522ea3eac134815514d22a3c1b08a8080cb142c33f86b50162040c29888110f5a1e4438983ff039a0c7c1ab81551f4e01947d44627a08e40cc7a5905f0a160e5c3fc905b00ca41721fbc66b0f1e1e2c82f850b07ee189c35a478b82aa1e2a3c7ca85132e295a3c5cf851f2e3eac134850b123a16cc63447859ae61e144cb84b3096a2c6a3c2cd73096612d458547738fa613cc03095130dff500ca02813c8bcb46548d08535228d178e2f186ff0bca1f4c57a45e58fa604ec15b85530bca1d5438286c10ea61dec37f9383059a543c2e187730d52368a3b9c39f0952355a1cfc0830b7e0e7a37fc13b056e154c2c187730bca1d54360878526e246cc6ce8d5109661bfa3c2c5e524c2203c9c182cd2a1e148c2e7853f09661e1425493711a8d1e1611285bf29051dce112933715de2a3429185cf23664da456187530b7e50d2370c6e10a6a392a370d06504d245ea15bc5e327060b942c181990a464cdc3e982b70dc232cc6928c6326e246cc230865b0c66347467e92971a251b8615b938305ca160c0cc85cf0ca6154ca87848d266e4dc48d98461270a14fc404880724861dcc67a8c550dc233c23b9c37b0906104c5c88d0b18b22abca3a8c06856f1f4c2a9950f091a4e0c17293370c0a4dc48d984610f060dec3b9938513de0ada3c1cca3049a31523b9ccb3049a318a368c47500c1154e3e9938305ca1dcc8d9937127060b3499b87830aa6089417a82f108c22fdc5f98bdf17f229ac127839c8aa71e0c9c182e50b0606642e7852323664dc499b85531952310c54b8ca306f616fc36884610f0a329c11092a48da315dc655947517e1154e3c1938305ca160c0cc86530a4646cc9b8950f091a4cdc17d87850aca15dc3c584130aa633d462a8633263a093436845538826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x435a497d07902ea429245ec36b11790d56000835d06aa3c8a496cd31194231046768dbd12570a74123492781b23362432c011001e00fc020813710aa219441149259e4a142c7484921807e01141f4491d8d5e224a48dc90710cd246618d82ac922b14ec2da8d168edf02543b749118a7604ea486d1c90dd9241e357884c8b0b1614953438985e62d4212fc25f071124061c180a291ff117c231940291f70bcc96f418d831a3f7247cc5990b560f02478c769067923b64788e971cbe063c744483791da12d42668aec8fd329245268a3d01b228ea027c437009d07160e28d7309662d0a21bc611086d1b7e08287e8837701ec09e407380e61b7a01bc03703751bd632c948c8427084c37a43ed906e0fb247bc4df296523d62ef8ec880d30dbc0344117896a045a478c8f102ee060c73548f19e1605d473c48ed949a12cc52248e7828e050c6ef48e3896a35ca470c493092e305a46ec1af089606d2307c6090c1d0fb62d3859f07d92366224844f036d23567aa81631ff5234e33e82bf00121892467cf3702c63efa466c8cd096212cc56c48cd95da1324567484f851a0a2c84844378c3a18844274311808a008c20d8311086d2326321935a8a8f151c4648d2f05da33aa464c547187d225e0e3886c90f7523c26484c51ad11106296852b0b4e167c220486b90f621ac0a3815d1ed521ae85d81511ef51b863708aed095e2b8a370c4b30dc1051643581452176057c8724145828a054c896486ba21e434c0a3918e82cb23240b2886b2056051480d486b912e054c8074165919205940ab886a91932324811889720ad23260b2910d02824342463c10701fe4272389c8c70e2642ec0a6902c8e271c4c0ac901c918f439483681412259229e9e18e9490f73eec8728143225921c6438814502be39d2438cef7028e399a41fc87110f6229a3e0d14f0f4d0d2e1a58f78816f02dc3e0883f1eba058c807483f82a205347a14835906a20fc8144835906a05540ac8fb691871cf460680de8843095c0fd4189a58a49320bec189084205dc0be9078831342e484181892259230605e933490ef21dc8d148bf86fa35ea43bc3d11fed217642e814302823d1a417c82f203221dc85b482f905e21dc0a18f4e905f20bc81448bd86de0efa124c2f904912146428911682cb059444b814d216522e68398291218116de30686210c3e16da432c86527751f063e080b7028e05747a048b7829205340a58fa0916b3f6486d8241218d22b615582809153464487382b3233d229e7bb81672215228e10088439096210c886489f82e60d2244ec89d1eda0574873489d8286051c7de489b80b2015c23d48158c624a2a3e5c64704f219da05bc7cb016d108687281712159107e2108429083e109c40a86248843012c210489782b2057c0a39014911f420c0c88fe09117445c8408187216d21467d5815520bd02062ce80809097212c4288fa102864342443c15302ce3d72425c14502be212a43dc15f02ba3e7a43bc14102aa3d9a414c8291f8521d62cb85a707790f162cb85a70789095e12b92088f7315d43dc824a8f9f4e0439e87ce84af095c13f4871a25246340ad8fb690d7052c85c48698176548a431c64f0ca21934667403d807200f232dd04d02aa3e6214cc65b03fe0a62430c10f09e91f2e3e0901b02863d423dfc11b055d0e661cc8e1081371efc04d87cb29ae403a42ecf6102aa404a42dc0011c5a3884083805290ab3dbc6e4947f1b8605046e3485182ba051c7b1484f809e09dc05f484b82b63da2421cf79029e42e2420cf5b02aa402a41fcf7702c644a241ed0832232061c85c483b9d223a0c0a98e5c906f4e9c3bc48359e9e05748354833906620d47d2815f1f7920d60ad815d232120ce7be911102ce44ba3d3c8350f4e20cc7a18167205520d641a815b02ae057c7a84835a94e05640ae8f48906705949e28f788f4f3dcc9e2902281631e9c0584831a01a0a34829434f86ca0d3a210c421077d20be0a48f76817f045405f482982aa056479f48278a42148c6d9481da12e45b4148914c8497092c0114027804e00ac0128f4c807b00f440e40b181623fec0809020904b0d948e1421b8436086410e914a9027204c8ba90a3051e4582409c81321360a2c8474813851a0a448a94811851a0a448aa40e1851a0a4487840a9815203820b9c52d1d59038607081731fa2064483747a782062092026c0b90099086e89f821b22fd1d5e3ab9053043640c23abc219043a40d207ec4130f4d02c6082810301fa41f2057c813102102a60b9875702fe05ec7e240a78152029c05780ab1e6d029e7bb80a71fbd02a605680b101523cf2412c10701fe4002410c03f00c1207e1b9847a8ca7194c350481d806e3f2a27ac0c301e912f627a84bc889b0d94226881b821e11ea40cc32b00c1205e33d84f0902b165c2d383c09027085c10e90f0902343f410a910684d743ec10a910484cf099c135913c8ff302f4a8147f7821e1b523f4c219283d00c607e828d00621f76a06829e8f9f4bc401147bf8136056c3df47cb8296053c7a1409b9c4e026a3abd075216a05e47e9417382e6062c0ba81871f8d05ce070817302e23f22281c5030ead03ce08080f2891f123c98647bd87ba06623dcc329004509260ff84d1066e09223dbc0e321191ed60ff8fe48f371e6c12a8a970c321e5c1fb8aba8f37) (ReplayFast.packedGroup 6 0xb8c160932302d60e1c3b8944504020f1c6d78bc9128a30c431485bd297636aa1e3c6ad0d3a26b46c48d4d178e16fc041822108260dec6ee949482d7109c255895d0b8a13b40b594e9078e043c38fc81f0be11b1e2768f0512b5189e064914f0c4e00dc36388bd08f604540e683868d8f032408e82451366542c3638daf01e21c7a3b8c4ed1e0a257a313c0c9229e26cc21382450ee24cfc78288611b16189c5e44861aa16192c8c589ac8ee303244d9848d023a0914a8586c71b5e1c7e6a78bc90c52081c112951f0ff91b1ea8589b30d5a35345e385bf044a020c11c8c2f0e3e478c15c4699822a2092064c7d3019119ce2e2872c8c4f36bc4b984130c4d19c689490e102863eda313cd1d13ae4acc69445e78d821ffc29d45a3a7aa3a0a064c0c908e611d401b951300c1166e17a890d1ddd15de68489bf19e5154e60488e126023092064c0c908e611d442680608193002c2bb8d8b08260324276811d095a00dc6d78973090a1e8c360928f0ffe2f242a982e11a5236ac29d8d1d0be6368c09982ad26ca1bac6188cdb23fa022c2178da903fe25422bbc00b019213b42398475023a01844fd8fe711e625644d082fb0aaa273a2a9d14f12b9133e24c8d8886bf3a5471981551bc50d368d9808e856f1dc43138f7502823d2a0f2d0211ee20524858415782ae0ada0a2c1450e26229c02741578aa63dec0ab8f52819300dca48834d0ce619c41b98675061a17bc04685770ae617ac2f38061021e06cca7491fd08820324a5e92ff05820afc0fd81e507090d3601b949106be11d428e834c82d752441b7816a86bf00dc1af81b3036a043c07a801701450d7e01b804d90c253a201bc30b0232013401b940706de4aac005835f023a01844fd89cf109a27fc4ac88f305f6175c24c84fa86bf4afc0304037809a04648b98037069a0dcc363434d8bbe248405592cf00c100de08c8037103e15cc4e486d8806f00dc026834d026204cc08c80ab06124e0436a84cf0dba226c1af44cf82321b541ee89c913ed0d7e1b5824a869b046495f819d0eda207a0cec1190156018418487cf13da0b1201bc119006e207c122804d06123c140ce8717134506768c9866d22e102ae2cd85a30be100de026816f13f206741a680370eda01144e7895913fe26f44c082f1099e1a6201bc00b02320c244d1914f0daa0f748fe81cd2312460c8b69187213e3fb48ac8f9d06be0874080828f01560f3ca1e803693f3013408c92bf13ef11cc03049ef8c8e482430c867693db188c3e849d3849a18c40e492f691770cdc3c7404d823212b40cf8309009a501c1b7800b0fa617bc03088bb1dba27ec42686190c920b8416289d293d3433c82a81491f39276617a8c2e809b069408c89d9009a209440f83eba5aa158a026c9d909d60c240cf81a5034604640b7804d249a0b142d285af0c323b742ac83ea809b002c026839313f6273c4ac884d13fe260424c9302809b002c335811908e615ac0e689a3219e45b484f9189009a45624f3cfad029e435a4ecc309033e04644ec8245103e13b499694772512268c2558201232219b48b749df9f2a41140a490c893b304643e9847313b211cc76e80610ab2004caa089c893b319844e4806093af049c68e49d393fe23cc8c5898093a30b2c17549c993e2273c4ac89ff137a126c479488ba20a40ac13490ee82e305c4445492f925e3fc4852818521ad24be4978fd5030e3f324e3c9c717ba1acc5ed49c78d621abc5ec49c38af201820eec1dd03e926de2f685e90fe105ee9a8924d045e1ee20bac17b02ea352a0bdd0d902fe3f5a0b8c17b02ea05c4851417ba1aa05ec83b451b851a146a4cec499169d0b764ce89b705b926fe20986e2937306ac94a49b7933a0b7c1708b769347268c4d9c9b305c20b645c949b3978e0b5468d493185f61552447c931111e53724d8cc31135b1ab46174941928209124b9c9731b5d25064a08499124d26ae7b981512165269e6798d4f01b232e24d1caeb286e297203fc07f1a3a2cac17e8ca8933f193c6c540f181e2353a16eca8b05ba29724cecbc715d60b6c646445588aa0c321d3c3a7011d1e6e3cd9208874f4b141d349978d5e1ac46cb499595722a4c1678a649323409c0d7498f8f2229b44c782ff05f628ea4c7caa905f229324c5cb0106da299a4c3cdbb18c60b64650498585c22dc24c1c2d705ba2a0a024cab900922bf24b6c96d16ad25fe0ae910892fb1ab41224979881201824bac0bd29f525ce24c8aec924f249c68d49718d6229224b6cb3101b22c9a4b4c5a90c42002416549679882348c69849638bbe100c94c495f8e9a453c389495d8956109c99f48419082420a4adc93b085621aa4abc24112a12556325922c905320a47f0492d8d6224b24a8cf912082055487d494ba0c2435c0a48fac928f368c68a80d919a901260248b00924f249c6d7492d8d6624b24a2cd4f01062f224a1c6692a810d0e15e80d919722e14625834319a911ae62d8b931a2a32a42e6829d08d524ee49d902d1ef6052485d494195da24f654f80d915611ad660d86b519f924ee49d901d02863d4a49dc15502823daa49bc40f15d924ce49986b30d622c02499cafd0d5e2bfa1d7c59f0b2e0eba497c18b032241e215ecd1d191e2f2466d82bd1b4520f6497883c926324c40bd81791fe124c6852817f1f9924be497817b02e2)) (q (ReplayFast.packedGroup 6 0x160429d813b049a4dbc2c88b6917a60ae619b82b88b23229423c45818ffe18c495385810c0d0cc63568331138a07ba198c4c50caa12642cd859117ca2dcc62385d7066236aa2c8c59b098a1954209849905be1bac97b87fd0fea07243919271049a120c4a78479198a16444c446eb916207ba2cdc631123e07ba115c4990d5a131432a841304560df4a9f812b0f4a1e8c360928f0ffe166c3758b7b17d6228e2de889d913a36aa375d55525ee2e9a2cdd2510caa228c19c85bd1b5617d43758ded17d22f7c19b859a9147555497b8b8305f62d8a44ec5f51bd908ae26286550826126444e86e30d821ffc406955517ca311c2eb822a913b319465a89d3173d2186205934890bb07fc8af41ef894607ba060c65701811ee665082db17b91dc663c82db17651d66938953e8de7320c16d8bbc8dcb327c3188dbe8dc3089437294aa8d8f16fc2c1457785a215da04cc00926e20262032c24f0276104c0328633232d160e093837b092e160c8fa45778c9e15da2c1c5f50eb1152e3278d3b0aee31ca27ac69f127511de16882d516f911ae0db84f50369026604c84078012101c27089210d6d03063258cd081330024a9d8009018202646988d11082619546088d0519620bec9b3812b100e125c9218cfb1326534424681ee81930df4209865526ce04ac40392430916032408e814d02a2409423b8f748133030404c8c411b36360c2c181270f5249843e48cec887f4b8421f4099824e3a842358d6b18520df421d809905aa2ef2235c65508d6160c360880d26ce1bb41788bfe88d730842a5918a8183002437080c108d6344c6838d2f0932534431486c10ffe36ac5ce446b8d8e126432a84130d5a340c2a3812a85732ba4120930e81830b640608499024e0ae46158d6d1b3217641be862908d6363c3ac8cad0de635123acc6010bf6180c8cb84888de718a424c840b26de3654291916b0b7a2efa15cc49905b20ae4a6884c30d8234a43798bdb0c9e18a4a378bab08164dbc45d8bd68de70b6424c94d10d821ffc29d8d2902750ae624c8d810c520ae41038bb485730744209812709321fd49388485293a12b469d84a32a4d07be0f7862681830b6424c81270de6132406086ad23f61b0415c8d2916d11bce2f382d90caa1314356918b183d1b8623780088d8f1ab468746b788da189e23880608bcf1ab46b445c9a44a1f222dac49929a207fc6ff454b85aa152a2cdc6f315d1160e26180648aef104c09384c3012601922a9cc9d187a133e168859a88ef4efc23b446b8a42245220dcccb19c212641edc5e72a7d0f1e24c83bb8c9e0eae26188ba82d717240b543a78d6e1d621a7c65d25d50d361be923329a1079633e8403288a022411681e4868f0b941a382c486630bec2c187f4865307ac11a422b85f61a820f2c023065202020b5c3310c865222064c483028e122a049c24f0c5a465a032c1271a3100de2da92ea801303241228009006e2b6c32780650c7e1e74246809280cb00dc56d80c90012104c122864f15d645cc25684eb159e05ac573833700ca2b043c7416ba35e0022049d1af22e62b9c25684eb11762b3a032c5d1066e50c43f7936315c900de004806525ae00da03bc85d03c900de06480650b86002431f879d095217740b5867b006e1e5c8b9861509d64ffc381881f0126043c2d881af00ee028a0b5c0650012549404b863f0f3a12a42e185dd0cf645cc3cb84eb0c2a1514a2594ea80cb00240648037069a01940b585dd0f2e186404982ca82d713ac6fa81b30c12185c087844d10d211ec47a84ab0455019600480c9048a17741a6867b113600dc8b98797095a13ac8d786490c2a024c1e3806500e205ac0878869103e147405b9289095505ae4d981af204e049c2e28d1b19e618a49454071811e02241d383bb0756171403883bc80cb26cc0b580651a350d3608e80090192091401b9173095a13ac8a791af10c60d3c1a683c79ac636242678c25176e36143148dab044216f4a64434da3fa01946b88cd91b4e30bc19b81ff0f1e3e340ae90f680cb104c3148499090a1e8c360928f0ffe10fc6d58064857b1efc186416b857a05ac6668c2506c2361215eccd91b4e0d84617416b8826126424287a30d824a3c694843f00cb01945e1400980120324370816b0c7e2bb412282bd24724cdc20e8ab115160b342cd8a7482d70324122893700130d3438b834d001200dc0b5809b0d8e10bc215933f114505ae01b80c9001205aa1a6c0090192091401b83c7247200dc0648009048a0f1c1a6863f0f3a10ac0e682b6878f05ac363830512ba02dca6f81150402207ca4f866d113a44ba0b5c08f26a60224038889b035e06d4087844d09da25e42b140938b3a4fac049816a86871ab44ec42bd8c96267a0b5c89b009b207c28e85f08013002438b80090192453c44d80370c4e04c409993810046106c02687a72646045495e847b0b5e1f42026c89b095625743dc84ed089a53a2004c0c9048a002431f879d0b8648e499b84272a4a52240e682bd01920914325804d006e002408e9239266e18fc3ce84a9084e170ca92948903e619e4166889b0aa6175c0b5926d0a3a043c1a184ad0d42201c92191c7057215da1a1d5252a9606dc11883db00023a8c7868535128d05ae1228565068611aa026c03709da0132004c2cd0192453c08e889b048a00dc313867d0012) (ReplayFast.packedGroup 6 0x12bc20984930c5a193c16d921901064aa43d287a30f520fcc28587230f661c1c2f8816d0aca08d4134866e8247048c09294c086971abc3588d971a5a195425c8552833b32843598c9e8127049c0494195882612bc093864f012612120b4c1691fce15c4a434169832a0ae40b4800b0bbe13e4100819d0d5e30a20cec19d0d5e350a0cec5d709660dec3578bbd044216fc041923d07e6067464194751b1906762e086be82d3002c15c819509f212ac100816905d61abc20686af097219541a5819d29710d2e67d918b1831067690c80830d822dac5cd82f50a4d05a627c82010956023c0b486af18e22fb45be921906f6175c2df808304421e946ee87d682d3023c27c820109561abc0b482db17522dac90c85d70f4a1b0421f852682d305a460c819d05f632fa0cecc190bae13ec8c28fad02860c2488c4169882612e490c87a50f521b043bd87070a4e1a7421f8b6b121616fc04192a926560fcc285831b02d20d2c08e876d033910fe17d8b8b0b7e020c1108ddd28690ce619c86f2881b0e9c23b8c60874f0b6c16882df17350e86127839c865308945b24195857213e4121800b011a0654a2292c512ba537a0cac36d0572124c0ca8d9b190a2efc6a2846b0b7a0dec04187fd0ef61c8c1d0831b055a0ca46c7419586da0ae41d3836d09f212f46508b7f18e616fc041921925161e94317877b032a32521d3c3a717ba35842df808324321e943bd872326560c6c15683291b6d0e9e249863108d61fd49388413095e0e9c94592290b7a16341a78cc0880f34c45ee8401849e089409382bb244a4eaa1b6c7b906da0b7c5bf43a797ba20545d5431da32e4eaa180d1fb0d820aec3ff8584828f527c180815d028e3d82180c30121610c4e189904f220a05547cd4313a9c605640ae8f46860305447b842b9801204ac128d27f0131089e27a82b684474d4c3dd808e83df148c2e994348327365c14e8cd28257101c00640c98cb2197467340c19a565552006c0092a76003202dc565242e35d2006c00d0132002402d80c11b36360c20984c302565344371848d019104ae6c18c4106fa1e9451b81d1257a4bfc2ce85a517ba0aa491a8061081a36dc2bc85f08183030424684970193074495e82e3181a4bfc2d7822f045a1cf4154914f10c226d431d80230fa20182060cea1019235ac614837d03a20b8c60692fd023a334c060848705f61002064c55f03a24af41718c0d25fe16742d285af045e08b439e811d055213ec244840d0be24a042ac824a80b70034004805b1b3628dc62080c9092e04aa064cd8329a21e94261837d082628dc5ee8221246a36dc064812b83de3582064c5bf255247441f994da80b700340048ea10abe016c4f18d6b1852032424b812a81932ef406482fb19a503264f180c90b7e04ae0f78d42819308841be80c90bfa18048dd952e81930df4834812b0f4a17ec6f6405b801a3a84004805b092e032448581ef183103260e8819301920bec111848903dd088e24b8cbe8327272c0f78af280b7002404c800d0caa104c2af8ea1056205bc24194d102561e943d186c10ef61cd494782b917da2dac16d805b187a10fc0c98c1908164dbc5ff80e71869064e16d8909120a1cd404192a907e64dbc61a80e713ea064c18e83010446089c12883a680b70b6c4858bff049a064c61a805b055a11e40f3831b0626306215cd4d10f4a49443c38655082604ac17d82b90b2216045c582db18a11646a6887a506fa102c5c58ce5246a4dbc66f45818caa104c09594d10f4a0bec3918cbf27822e2a264c5910f49120e20989cb18422ecc3b8858109061e9426485918e464f022c0c9cb06f613260f78d388913242c17d896a88d74bdcaaa8baa86730b7c1708b74845709342c0419592324caa006c09900120654115849903a24af41718c0d25fe16742d293eb25fa0474154846b095a00346b68c2b177e0df490e8338801b126420984850f4a1b0492887ff099200345b68489187d003619c88d7171a07645eb8061081a0032264cbb51b0212263148daa86730df424c85bd1b5622742fb87a520d108ae24c81d1257a0b8c60692fd043e047411580c10bce0df4a3187a50d821ffc406952f0d5a0ce4613422b8932104c32a86ad1dae1e9436087ff101a08ac1be85d52a5e0ce45b485bd1b5617d4a4a433985f6228c5c4422b983e24c46634195813200241158243093219f40e88195190a35b46158bbf06fa16f497b82210ffa1fd4a6391d1246a49c43008d951b1e41a424485db0b8212b408e90270369065624c819517de31ec5bf837d2a7e16f43d286c10ffe22720cac49905be18c40ca953f28de1b043ff92f71756235c0f7419583a227346118bb5044207bc24c92f70fea49c43fe87230ef616f416f8d3b2356020c8e284ad1b0e4cac0f381eb07e60c6c6bb851f08520652198c5d705f6093497a93088457002411583310672132449181ee89931ab426489db03dd132624c84c925ee4a9c4598479268113260e884990fea49c4a31811d2a2607ba19cc3390d5a11bc64043398992175424c86ad06721ff43fa927120d218042378d411776309c11085248673555497b8ba0866311bc2f3422b8932104c32a84c50d5a08ac198837d2a7e04ac3d286c10ffe164419c85bd1b5617d46f688db03dd1646205953f0d821ffc3d292510f0e104c24c82df25ee))) (q (q (ReplayFast.packedGroup 6 0x9c414b9389082a07a4068812280b7494491a84070d8900de00f80ed004200b4006849f05be016c25886b3235e36443cb86190c923344126803701d2343a01bc523093e2eec2de92f725d61ff43fa808d24e200da046c5d10c020df412d82cb043e52fc29285bd268205ac5d0405b8fa6007a016c00d1ad61f4c3598d688043007c076800d004200b48d7841308021e943d1877b24a24a3c3d987d30f2e192402d862d0362339414e83950cde36c42b292170691016e6dc8ce903b230f2016c01f01da003401086b3093e1f4c209953f0d821ffc01692f7171100b632e822a8043007c0768021235e35ec32c8523001a104c3e98d7f199218b4126829d07460e7c5d987b10fd634e4a11805b0cdd008600f80ed001a46bc359849f0fa635e42098523198e0d3c2de8bb0803f03b4006801f0042320c3578c848043007c076800d0042328463c865509720234098802d03923262046c0ed003e00840068c7918e232842ea84b902622df439887750f021f642a8871919310086076800d0d5e03b4006801f011a04c40068021096e127c016831719350236076800d003e04c400686af01920034639849f16fe0db439887750ef61e043fe87d90a76326c64a85730119032600680218d5e31ea00fc0ed001a007c010819c806f04749c44021803e03b40108037001a124c00686b11afe032461e86b1097219541be84010f1e1e9419b8db925ca2f6491a8db4819335fc0068d5d17b20b6c39885bf01061dfc3938c3d044208e2046c5c10c861c2ca9892b103b611a201bc021003e03b46c1800d1b7e193c20087a30f661cd4316808d0cde15941b689c7006e33b2046c29d19d900de316824d01ce09bc6db81e728910086076800d0d5e03b4006849f003e0084a9f86c10ffe4bdc4e340218d66360200fc0ed001a13e400f8021011a00dc3f38d110192215c2678c28819334444f186610af62ef46c68c2905ea51b201bc02101da00da046c021003e03b4006865509721abc0f58301099e023425c865525c20322180c4b90caa124c3c78335066e1ef2134c63304d107ae27c8d051d4e0b4498082f1199103a6093830129450086076800d0042366c24f8d6d003e344c4c381eb1b2a148c188936501d10c463188d45195a30aa0f5c49f13ca19842bd80e99b1e03a45df4021803e261c076800d004234c46c1824f024e528c3d4926129e23102010c0ed001a124c27c8f05003e261c318808d06220cc4010936503d60f6c6d9433183320c5e32c88ba8623341c6be81eb8cb209a2046c3dd011a11cc18b81ea810f4eb46834021849e18c424f846b0ffa1dec3c3802117561ad404341eb8c7219841ee8473113d03a6074853a803f03b400684f9003e0c4419887e71ad61754276849306fa2ef41a58d9306ee350c9b28d8d19a607ac20d811d28c61e9491a8c288837096c0fc8c2905f6451a203d3631b190dde1bb87310b7e1dd43c094bf0aa20884970434b87ba00b419a8d430eee1542198c0ed006e007a188c00d0caa12e401b831106620d2c9b281c91b62104c20087a3072a3392200c49329a10d2e00684b90caa13e410088bb06950cc600684f909da0c4401b84b90caa35ec209840126ca35d4664863306623082200c00d09f23a9c25c84ab233a332417d8c20869717546ad834919ca1dd440187810d42154417d92e086932f543988d5a8623003425c865509f20c441ee8335005a08043c74311801a13e4276803709723a9c0168d39011e12ac93b8bb2806f1abc006401f81da003400f80371b3636546b6849f0c62148c1be8bbf0b7a36ac3fe8ded185500de00f80ed001a3c3c01b8dbd1b060ae632c81c9866e0326249878e806f003424f863105be00dc06481c926ca209c20d824d05724bdc48842b99dce1fea0e4c46b0eb21fd201bc00d05be18c424f8f0f1afa148c32c8413251634ec9b28ccb006e35da010c7d90e622f5a00fc66101da0034121867d09f218e423983dd005a0d2405f84ab0036007c010831081db46dc076416985a209a2092c413095e0722076c169024a0ae411a80ed06961ac48d9923918de317c18ec2d506390d2e15c823501da48e463192db063a46cc639431d844a020c2df8804846b2dec3588b7e824b05a407682b9024a079416d82350d6248e4687824f044a049c15d87530eaa1dec01991b31a8108d60f2923923660c620f2cbbb0d622efa092c16901da0ae40f281250d62195425c9239046a46cc0b6423585b6093c11284930ee505b60b68cf8824b05a407691b302d203b415c81e505b648e411a864f0c5a170c2ef8269024a33f2134c49304d108d6249831c83cb03b415c86d1032a1ac432a923917320b448c58b68832b48e411a8bdb173a124c0ca40ed857204c4076819d932e1c6c6cd4131833a1abc3588c9c81db0ae44e382db080203341a58493063a1acc20340cda90e3f9c33e8969288a08bc962933f29be4a040f2863b086a04c412e80ed0199100615c89c705b6100435786b10caa12e40b68d5c880310043598d611882132490c44019b7e1b943908d5e86330b6c6a28d13049e089418c43a185b2261218ecd2f08022f6a136c269173a020c67e42698826093c093831c84c7357c64f8d2f17b60e8411ad2db0e9d05b6209849305b6486404192a90f4a1ea428587230e0e05b4a5582350b1e098c1369296824b) (ReplayFast.packedGroup 6 0x3426e86a3088e02bc46c8461019a0914a8d846312f102be051805f033e0c3417582bf229e06ac0d4800d11b203342f780af03820e2c058800d061a0bac33e84dd0d46118c90b851d03f6039c9078429070e0c4c28481b881cf390c0b140af80be067c006914f061a0bac05181ab11b203342f782bf035202bc006830d08c20bac33e86a302de485c0fd8031241e10a42498250819b0afc33e841e81474c8c02f4065894e549a02fc00d00be00fc032845f0701019602f803f001a119402f800d00ca19e42e180a312720a2494893e70bb6409a051c065068e002c02f830d059a00349a986a3014646cc0918077056e0a2c13740a3801a017c9df929111fe028a032c00d00be0c349a982eb00ca12ac05b93bf25224fac1658619086d019601f89690cfa4d4c2e280cd204e17a4892405f801a09c40e7828304e20c2438b8065011e003413881e5039e074418486a301ce230c39e82c5095608043088623029a252c0dc805f070106e6020884f0601039e00681d10d4610e40b780e9052e4efc0dc8461095a12ac1008269125a08e2032d1b3001a09c40f281cf03a20c24351806505220a5c066873d0b8a00340e48041034625e407341c9801a11842e281c912f20b7c4f4831184560c06799896a85bf0ae416e41c9a49a16bc0e483c28573271c16d8130852f074400686a301d227a40e6892d08c2151a148c08911fe0032032c00d04e207940e781d106121a8c21c816f277e230c0dc846101d212b411c892d0a8e0192144c0ef050747f4a94856a84df024c2a382830d6209ba138c8dd001909be660831d196509b66768ceb0d66336a134c547214a45dc079916283cb176c0f24267aa360912131c26704c630f2133c6b10d663102131c6af187d08e60e682388127002c12280932366269c14e8ca919b62fe43638b8484a33a4c098804f111508e61228093124e1734985950a846b08d40a78161202508d67a3814b1ec108ae40e828d0516422a05fc449017d087e408884f213905660ae81591e6907ae249894083d345bc866814f1f35079e8418f5b028641e20bdd001206e0a4482340e781ce0a240bd41e58cd254a4a628380839349342138080833b044c1574195a07e05547c740319c76386c7408e8706f200c20b1c00110b6014c0aa8dd88247048c77040219f420084868414da92e058c0a8814d1e8d058e7b081632025064e7d5815d222d05b6421884b110e26aa0b5d0d72232050c7d64169a16a0534812414990ee0f2c1e78ff48247048c7a281432021048e0aa81411ebd03b679d8fc102aa3f6a074c40d074e0e82073c08107820b0c2c386190c464b0a068d4d912020f02064c29d1039024e1228c8f1896036462d408da7ba3a0a043c267206609948234065a13e45b4079915880b7456c8c282411fdd00b69c095248043052482b401f997a0fd4663400d801a007c9b88008803f0034010801f01da002c96b91af0f2e45cca3b8609095a0b343ce848d005a35a46688d0f184e1c4491294a2805b4b5c8d9802d18ea319c62c8b7517ce31240468c7e805b00b467f8c1d198624ac6b3402d805a33c45c88c0707ea16fc04185d92a6900b6127812729461ea49308b4d29e20ca2010c01f001a002c91c91b3005a343c0108d40805b46cc91c800b005a1ac4642402d8d620c640f24021863a2eea00fc00d003e008425b802d00ca104c00591b318de016c5bd4065801a170c016800b003e008491c91b325b20b3403291af010e0fd462a8be318da0d846224087801a46cc00f8021001600b491c8065235e0f4c0cc8c6d063a2de2032c6b1046a318c18e8c72805b0034005801f0042019496b808728ee0b348d984b7012633e40168b98812746a42009225169902361768704810f007c27c806501da00348d785c300161e5c304879d0c2a51dc2ee92d70cf2021c1f987030612409c2138373103e15fc08794892a4a06ba043c00d00ca00848d792d70aee0f4c0cc4065801a48e4006801f004203b42e1800b096e13e496c91b3059a024c043808d04c61954064806502da2e62032c3f5096e104c09392a900c9032667c82691aa5023631f91b3012614ac2e186790bb6526c3ce848d25b20b3427c84ed096e193c316808d0d620fd413693ff1f71024e31f879d091a46cc00584b70126098c06483f5060e171c5e940c98caa12dc45d8d588127002c04686b1032a1cc43ba9271080102362e192d9059a46cc358854b19f9021e2ed85c30ade4dbc31e92e706d2475a02dc3f5255100b61fa85c680430034076802125ae46cc0168c5718ca2dcc01bc2d50dc100b60068021236646bc96b800b003e03b4016864f0c5a05a4316819919de148c101824d194900b66818d371762093c168839c80430034005801f01da0084076801f001a00b491c86b10c9e104c2498d07010e0b44049402d8926002c6c092391a06093c1688773044a2ec2010cc7b0d6231da00fc00904a20036076800d003e00840168c830fa61acc640402d8042007c076800d005a31e425b91af05723262016c021003e03b4006802d235e54fc3d292510fa61acc64b8c4f03b22faa016c0ed001a008400f87d30d6631da010c01f01da00840168037235e00342588d930fa6365c3268cd303261744316816f06722ef41bb8d4318520934291837d13ba27840ff805b0e6e1cfc3d287d504de)) (q (ReplayFast.packedGroup 6 0x85487a907b064a4edc28d40e59be21b34a15873881af02c440980d7047a065487c40d78e861d1437886e701ca035c80442919da221441ad83250a161d7481286ef20fd02be01182e305d202bc06682b6815f06ec01182e305d202bc11cc95d09d906ee09180f900460a4427582e3016e0a443cb86190c2e0c142ee9525012e19ec14281f50b8216c446485448247008c17182dd02720ba40dd8305235e0adc03b91fd02460a2c134823712ba08e216ec0b7052f517c01142318c8e18649aa40f98b5a16742d2872d01f2008c17182e9052e0c14118842b05b90b7e22c886885bb0adc01182dd050a18643cb80cc85bb544c011864703ba54e403a81af021e0ae62d2859d00c2270c2f8836929ed08c62d285ad0b3a512ca92823084db09b435786b119d10a5e07c85a50b5a167401182e3052e13a4275830527d61a9430c82b910d21fe40d742b98b4a16b42ce80b7050a512ca9c429781f2008c323829704ee0ae4a89804c858303340b5404d8b4a16b42ce8115241e013215fd20f0a710ae601182970b4a16b42ce82e30ff10a5e011829185c60ba4144c0cd070d03e62d285ad0b3a1cb42d285ad0b3a008c17182e901f209e490d82890fe2077c054842b028e076c13442898b4a16b42ce89748507050c7c840f9850616942d6859d00460b8c1748139056e0c143f880770d4a1864333828503be54e40918017051603e40548268850716942d6859d0fe2008c0dd82e905c6486c09c8271815206720ddc02305c604e417482b7033a03bc0dd82f305fe34c43598d2e84174c141d284aa80df540c00883730c89008e10580230b521884037914f059503c60789456841701bc10580230cfa09be047825b8bba19ca105c06f004619f4006808f09e603c62e285df0e59008e0788621004601bc2d482ca83b7076c146828b1eae41c40a1907a83b7076c1478f8b21e6050c86140f181e2008c037932d06120034037867d01e2008c3cb8619059616741058665265a4b5c13793bf01520c14011806f04b60844006826908564efc00681470266213c0b5426f801a01bc33e80f100461e5c30c82cb0b3a082c332825b04224cb496b8123046e0adc00680a9060a01dc1458269964a2c843598b2681e3003423e80f10046026c12ec42b02d9076e83f8f59028641d2070c0e120f903c618480f082e34b2405440f180de0b94078842b00de0b94077800d033a008c13182b681e3008c05b93bf001a0674054883d00de19f405289b701de082ca6f80f102e105fe3578d7e829b4f246e48e8302c2386a011c0230c4216a403782c305ca05fc2558615001a000418d8797029905fe9ce94e50095008e006826902fe01bca38923f08fe19f40e6826f0b8a512c011825d058616bc94a81db0b8a46bc990822b0391076e27984f108064cfc0ed856284df48e42554269801a11f40bf84550f4d076e219845082ff0c240bf419da822067435886b316b503c6282824503b603c2131c2ff05f209b20bfd32302fd076e2eb85c10d5a35345e38c8d1b420e34a3a4193832646620bfc00d28e201bc16082e50cfa0724a2284ab04020e1c1318835060a4a54189815927fa21040bf828d03b646bc10889571619076e00684f103b6118c22f940484c719f416083d9260905fe0ac838702fe064446a888e83b70e1c03782e5001a05640778241060a076ca0893f304c5076e09885050a1625440ed888a84c7223c17f850501e105664148159119d09460298eec8473029405441bb81de0914a858343071106765ab86af16b101be006813900de0c2c18281bb033a026a0ddc06f060a0c2c0dd867b033a51dc04792c5001a04e407485a3046b51140e441bb801a028e04488ff09e1024e0938b2e80df003423e800d0272028c037809b00ee215415b82eb0cf2170c1058093235e4c8411b91fd09de02a4091822b05162c7458f8b03063a2c82049c06f0146003409c809b05d6215433c85c3041602dc34582cd056e073427984f10892111422580a90b8619e400681e30a8e024c1bf81ba80df01bc0fdc00d08f901be04785c526a6022400681cd061a0bac33c806f0c2a070c3cb81ed07da13ca051c1fb05d6028c3cb860908561e72115d33f06fe324c4b140a383f60bac00680a309e1024e0068139012601fc20290ca83f700341b8830c83cb005c08a80de839b17742ef84f2839313bc99084f283830b6c1688b9883771ac45998b3d063a2c2a0dcc6670a9a14da0b1c23513bd055699f843529bd053699f84f28267124c4ce40f38f9e04cc011405fa0c6055488d400d801a11843df805e81df098c4d88244819b03340e640e7a6a606ba066c5470d621acc4b340c98456207484f828f22b102fe21a80bd03760f02051c679086210ac0e180be80bf017c006804101de018422f800c80bf028c00680c900be073c184841d0daa183a02fc0c9001a017c066830c81930034064804506ca118c03040c980be4c8c051800d0d461174230846308be4fdc41080610ad62364009830903e6032415c813106221d9a064c45d05ba1c2449480c912b1028e02f800d033e0c3405180cd85ca02be231845f0dfd028e051800d23fa54a4231856a8147003402f819f229e06ac0d484dd087205bc05180af095608041c38313105221044a8884f048203cc5ff86b317f102be051805f033e0c34175914f0356) (q (ReplayFast.packedGroup 6 0x3a4204ec06701460274220806708de167c913842b1e0a229a051c001063602f421580a2813b026c30a860d0cee0274155800c814721d49c8406780ce003404d86150c1a0d8a033c461013a11bc2cf844101460d7c03392270485028e04e846f0b3e489c0518242813711bc000831b0b3e165c04d92270486029c230842b2a0202c4004887504022492058c42b0b4e1104000831b0b2e02c403383c104023cb2058c6150c361104033842b11820512053c6750c42029c2cf809b244e090c23780b106be118422080668163167c04d9227048611bc23080a38a5614b41ea8441268a019c7068e951c663c9c66b81410a1639dc5a08a250145026e23786150b3e02fc23080b10856026c06783ed1cd902c605f811506e6000418d842b10ea02c2068c42b273902fe33a8621013a029e053800c813b11bc30a859f08c20272058d3cf00c1028e0bc8e58807700ec01c8e40811b4f740468dc9029e397204dc0d11b923a440a88e5c812f13e426e80988053009c011802d012e095416280292a2d025e0138097005a01cc051809b243613a44344097812e00b401380b1035206b41868089021a005c46e80f4812f00b405881a90082009c04d816d021210d405f8679012e12aa05fc02d016206a4013816d0136109421a81090082008c32380bf0b8a0554276845708b20b1c3128259070625e41e040bf804e00b405881a902da008c32380da816308dc016c02d014602fc05880e70059036e20e84aa817f00b405f881711fe022205fc0bf005a03c404740bf816200b401380bf258a073403840bf90e23a4c72f81531d0902c68a7802c809b191c021820d04b20a02016c027005a0974016842b009901be2a789d4809b008c0168027009a0c3413d81132642177403780b10e3e4c8429c40b18bda17ac2e0883f01ca20ca037c02d004e0134186802302264c842ee80090272455c2ce85390e3d0136013802d04ba00b401380230c8e1074076804d095610d404080dd22ae02fa026c9b901da00b401180270c8e1074091827501de036c0ce802700de008c323920f0256226c058804d22ad048e013830c81db00b401380230c8e1074186811301da12ac4bc80f984ce03e435986af146103e651b86b1145503b60168027061a008c13a8647083a0afc037c67d00dd036e447826301b503962858505085e43bc7bc91230466443205fc5c5017a04f405f800f12f1038612289eb0ace27c206dc29512fe3e72037c1eb1d263bdc0ad8de0805b009c0118647083a1e9c255809b005a0ffc186806f22ae0c8c0fa92170a8217bc040406f85521714323841d0dfe0334204867b0bba01bc94440278612009a06bc0591b3d03464738e7302ba371a059ce7f1c76000c000802b276a1b2438e94e7042502be0578e81020238ea057c0ff020e391a039c1a90271009e03980af09ce009c18280230b3e18842cb90ab050a0174000831b27fe0dbc08a842b290a0f12057c0270c2a1e5c27980730896008c1718139004e18543cb82e90b3e165c02e83e104e1029e855828480e7009c011859f0c42165c18290ab050a14e402ed3b10be1009e1848026807b177c3f8402988b2114c1f34027804e00a401e805d085601ca04bc97911f101ce2d585a100460ba40398097008204244bc8ed2812f19ec17182e903d63a4c73a814301ce3782039c67b0b3212b440b84f3033a100ca5683b726a61fb202ec03d0052008c013827701f20ba4039805d0046191c2128625288a082c16f81af2796171421a80d080e7009c01e802900ba01cc35184eb0b8a1774434899080e700a402e95130046009c01e82e305d2171403993530e5a06bc2f4949902122062039c1eb0581017607c8235007b00a401182e9007a12ac1008e931cea050c0478de0807b008c17484ab00460ba4171802704f200a4047803d028e017435191af09d6002410085dd10d247f40d781db204e17b42f586710a16007c336912e80bb0804160403d8956486c0a38201107a05ac0f3828d04d100a6011802701f20b8c17480b30052453c33d80e10cf6036a014c027017a008c1718297016604f403d84e92a4a025c0d480f9229e13ac039827d04f20ba4323826109560804004867b235e4c141a880a7007a10bc08a847b0052207c10883530a9202bc10f805c8167009c01182e301f20ba405980bd0046453c0728599027a07ac00780d701ba25e405f40e5a29e036c070c20b0b8a02fa06dc0bd0b8a04f4a8185e9292502ce01182e9004e0b8c039827701f212ac059820101af033478340b3817a008c323813d00f602cc90784ec81674c1434c8562816303340c9850500b902be05785050a12127424f80db1aa902be10d80af220a2e5c84140af918e142c9f8917c80bb064c2859118804f009c02e80a38cf609ba02ec05d004e028c8a7808f26a623741d69353035e07b4226856309d9028e013802305c60ba48a780cd03d60b9a02ec05d0cf6009c12d808f004d01760518027860a008c17481bb024602bc07c82e3004e12ac27584e90cf617742e2820b204e4a240d783731035009e274800909d605bc0d581a9235e025c1a880232a4a0824255838b0cf609843cb85dd0b8a082c30c85b12a060a141d480b303ea14c4148802701da02c428580e121e201741208bf48163196c88140278522009c05380b101ae142c01e911f01ca) (ReplayFast.packedGroup 6 0x12e55b82f514f5011e59782f1164900ee01d8047031e060c0cb8fd0808f00ec0ba90bb03163f8a01dc03b008e063485a404782ee06047e9403b82ea446a01ac05f1f5d00c61f583e880370b54018401580360052019c4b70ed500c63be8032802b0054139402b8cb21e62002c7c102c9000e261878e800300040188067008e015c01d861f0c2a226c96180050b52188423e8aad0386067c12182cb03d6071a000c03100ce011c01d804b113610e406b804506aa01040018043006a0004015831b0a5214ac72b8ec71e3a3cbc10b830f0a9e281419e8eaf0ed24f3435d81011dc5011e076804680a724f41224047800a167c2cb85f106de164a002c06700020c6c294852b0a5e0014021804501ae011ca738e99140a07d49494047800a019c294852b008e014c429885f0ace2162029c0050086019c06b80010076226c21c805d008e14ac29480e100a602441c5804100060214022815f037e009c1284053808a010c00780010a5601a4045849d0736373c6ec854f10b1011e00280410006019c06b80450086000472d8f2301fe011c1c5809100a5011e00280670076226c21c805d010a12b406b800f0002022c6f280470736211202ec06701ae01141aa80410006010c01a8031000200ac72b8ec71e3a3cbc07f8217061e153c47886ba800b001401880010636017443a836f022a018202ec0310095011e033815f02ba374c0138de2800b00c401d800503860802002c03100020c6c0258115000a147443a40058062012c08a851d0062012c0188f2501da3cbc748803b00ce0004294852b00ba029c9d38f1d000a0fd41cb8ddf01465024023877915a62b542b38ad0800b000418780311e4a3cbc1ae800506421d843b1878d0dae0fec1e483cd1c16514ca048e73025a377a02ec0311e4a3cbc000805d072e023c6ef405d80ce0914294852b1a8e159c6a440478062019c01386da8077011c205805d008e1444037806d0b3e18543558243008a169c01f83f10c3e4b0c01881c300ce0004034839b011a00ec6f1408da79e0172037c59f008a169c01f83f10c3e1854961806701ae010472d8e111e46484c798406d8c3e1854961806701ae01140218041006214ac7978ec71e3a38ac037406980ce14a429589af1352159c4d2405d80ba0dbc313403b9d421ab443d403180ce185430f85a90c4214a4297803100b2015c01d851908561b74961946b03ea2ab41658897004e0a1c011403b8062015c007805900ce0394042803b085611ec254808910ca01b427393ff00d100ee01880e50076021603386150c3e4b0c44d403b81ca0214018800f00764f6c03640858062019c433807390be1acc426406d81ca00c402b805900ce16a43108027011a0b0c37f4069807e01143bc806701ae14a4295885f10a621644238567073100ee018805900ce0eba018c42b0076165c306868f061200c201dc0690062000418d85a70b2e00ec1e084090b2501a6036805c8077039425540318b2e1834018868f016200c40728069029a03b403386150b3e1884355926501e242ac9048ecf01cd00c68558621060a0a140728069016203b430a859f0b2e01cc35582e50be224e434a809b015e05bc28e810f000600ec0db803101b602141aa409b8b3e185435580cf048501ce30a859f0c3e183404d82eb11a61aac12180cf00e502c6076859f0b2e07b42f840af8486019c4c787e91e123c34260806727a101ce4c788371e1101b607283b3095501a621580690b2e183434780e500d201b4033862100e648248558ecf15162a4c3598a9080e703c402e406d80ce1884294852f004607d41434069861210ac85580e500ce009c07680010056017403680b106aa02fc06e830505ca24e434a813900e605bc00180af1e5601a2078c36f0c890376076805d00da0d5405881ed215603940338027000200ac30a861b060a24e434a851d01f6043c00185b700d20f8406e80a4817f01740f690ab01ca000418d86150c3e1884306809b09564cfc20481c90c8a234c05f40ed80ce4ec2073c1311515039628b805c819f0d7c34f872e80bb165c2cf806700b902fe14282ea8167068490d409ba15618841828285013501a61aa8069015e3a040598e7c80d301a410e82171d6901a677282151d99019e06780690c42019c855828080cf02fc02b801101be4ebc03480bf019e019c0fb40bf88ea185430680690cee0dcc030406982360a6c06780670c2a16a4310852b0c1a11cc05f80690586015441c882b284e216206dc0010056036c79540cf860a185430680cf0ced03760b78f2a81b7040c0838e2081a3242c50f836112d5033e30a859f0d4a11bc121800b06e6019c23a891b00c102fe33a9264816324e4365409da69e1b7a04dc5a90c422742033c09b00ce11bc31085290a5e02741b8830b001a07d4140409d8136019c08c846f0c4207548e7800c81370c24033c09b013a034403386150c1a17bc1b1409d81360274215914f0db620ea04ec09b00ce185404e85ef0f95027604d811500ce185430680df002201a204dc04b013602741af852b0a5a11bc23083d500ce0dbc2cf85a7244e3c141f8847510410276005809b08de118430a859f0d4a08e204dc1ed00cf1184033846f00020c6c2d38597013a0f0404d842b0d26080477a8e9102b6377a04dc067013a034404d86150f95029e7968f250a02))))) (q (q (q (ReplayFast.packedGroup 6 0x2c845228b05031617744428123165642f4943823f26424bb4011802903be49bc34d80c88247017c5a88b21148a2c140c591af0245017e34b8133033a017c91c8b2a8267002c5a78a4502662c442eb8b0500be2cac34b8461168a19540c787f510062c8417d818d0d41063e52282e10a764bdc5a48b17055a10bca1c407f85c60954456405f83262c140c78b4f0b7a291416a822505621a5c590807f288e1d4c930872324a220044078639026614ec5a487ab08c22d2c5888b4500be173c14c4193831e1a5c0ce418fa3662c1459b85bf148a0b542c18b10831b118418f418b85b60b8458b9337169d060e0048a448303030c9684177815649d20bac8e3038903b62e285df01d905ce11084fc825f0acc097412396220d845a540e981c6048a036c0e900d903f632e80fc82e31acc531416b8252104c977837d0f421caa0aac6b3181105162748008825b0be43db4117a66e008a04cc09902550436045807d26e2350a03ec07d19e2043416c8abe821b305403e8cf1021a045c6a2808b196e094c59a82ef02aa0ad43a88efb0ea649440a2812d1a8218a4328950d1a7e4ad495d8d33095a531c30083e482ab01f46788225174105162de8ba0825b045c3e98d4480fb045c6a2808b021a2cd433f92870f2e1e2c8d784ad0c3234cc1be8145157e01f4090921d0259051669f8d33196e2cd417191fd28fa305404a82f90f69045e045899b0d5a16cc6a0410d811613e433f812b157d032e16c91fb044a34a415d86c12a89022e69e80cb1a86022c0658d431a7a1acc3e98d4081e7093c112952a819734f40058d410196002c6a08abf25ae33c465b8ba105aa4cdc8d78c671a7e0a741238c1481971ac46a240bf8922045a045c6af1a8901be96b806f235e066403791af26e22b9c0338add095e104c0268aa30c7e1e7424691b901161f94523408d845219640ff8bc480df01bc99b85c325ae002c96c9371059a2ac454f8245151624ac026406f8a464cdc2e192d7001646cc96c82cd009a019c046806f017e2a744958a8880df002c5638a630b7e01ba05fc523017e2a0454c862d072102fe1238711053a1d5405f8a84811b2adc54b8a8315562abc126862d0405019e96b866723ba1064033408ba36e46bc351808b011a1e5c304879d091a46cc55f8ac50df62a62046d1b31579022e35191af236e08a41bd808b0b7e02345698acd021a02fe3609218811b1a8c8d78229011a2b74a3b91d1153a0b34924408da35e486418387a924c251dc55182cd0e21022e52c8a61060e296a037c00b00de123c90c8a490d462b7a037c37b001608a4360810d235e2bda026c05514fe013453a86af0d6229f40058a7a80ab013453a805514e629ac32e8a6d04a624d4209806f236629bc94b92190a42148c3d18a7714f24a3c2b78ba280df01349bf8a7480ab1a8c51c804d14ea01548ee8a71097e29b43c8808b14f6002c53e849100dd022e02a8543009a29d48ee86670832022c033c5dd0cf618fc8d993370b8602fc0b9825f01e5015651c8a6b009a29d453980e300aa29ec96e806701171acc53e406794f629ac539865d14da094c0268a75126a46cc99b8a6f14d21efc94b829d1c8901565398a6b1472015453c85230826013453a84bb14da24d46804055926a29b45358a3914e6178402a86391b9a197412981fd1b4a1cec3ef841103c247fa02aca6b01c619740268a75097629b4290860114ee15842ae833503fa110c3a08da4809b0154539804d1472131c536814508264dcc49a8a6b0f0a1974a828a6f091605341be8a7080ab015435c8a7e80ab4dcc23392fa809b1e54a9d8a7e805f040406582a0802b00340aa81a3002a010c99b830b005e057c064894d006e2292017c155002a00340cf92f300a9007e0468066802b055418583930116003499b864702aa0e041b594f704ae068c1b7816b023220940d2819f015600c400a801f03ea0a049af82590f2e23fc276401f811e10ac1b780ab040207a41b58015006200349798019009a11a422f800902e2279c4278175005e007c0bb82b3029e0b240cc41778cda22d20bacbfd0d662ffa0b8c0c90476016c5fd416b801a05540cf92f30346022c32382ab039e059433b89ef26be10bc15681f5002627da0b2c00d0556073c3e993830afa1db42b9856b00aa057c0648f3301a1057e16c82d511a105769b0870082ab0554045c00d012e4c640454155801a054e97e802881330034151809882a321ac8a8874c829b128c1bf85df1fce4e1c2389432828b049c0948a3880db01b44ca405da74a017455d414181461e4c54b40f7a43603dc9044047808e0bdc55a8b2e825b2e8497b8c6682471944992411b80162c22089c7ab15f5043629185d30d9d0426090809282070c14161403d8242049c5984001800200f207dc001045503ce00081e2805b000401640f1800208c2014c001005101c60008070809f000402740ed80021cb2073c00107090396000944481c3000498240dd80024a8206dc00126ad035e00087f0819f00042d840bf80021892058ca6725ee2a52057ca4d0d5a2922053d2f714c5028e17883f6813716742d285f0812305c4165408d85b20b845cc408b89f21374095408585c60fba037ca6d0fe6293a015c605005501b64c18a5505a62942034d38101e5019e69682d517b1017e329853f0bae2c4a02ec1210e51) (ReplayFast.packedGroup 6 0x1ab44e2408388ba04aa03ec00300ae00fc02080592a2601f4054889280fb00fc020951300fa02a4009805f0d5a11bc446407d8026544c0018057007e010402c80a9123900b6001801300ae01640d7889280071f4c03e9173095a1364009867f00e6015c020802d004e0754556819f236e0514041849f000602440c9819912f63fcc4bb409180e6010c02082d904a6049c45c930a80fb45cc256801300e6138c03e809110fa126409380cb10dd0246007801122e6138c09b803f008202a48b9850f001e01cc00884e3026e004c01f8041093224ba03ec00f002245cc271813709be136c2ee84d9002619fc02080d10fa61a9430c80910596022403e850f0a2a4d22068c07310f2222444188810b6a21ca067c00900bd01de2ee80ce802701dc91c80771216010c02080d1002613643cb81a912d6199c4f18083025a2242041d28700e601040068c0d09c6067c016401381a228ac4688073001e022403b890b008a004c51b85d701b2003460682e3023a25ac17d80830352250c4f1812b092613ea041c22100e6010c7c591590106059c4da916312aa3f9c25187e081b328dc03b890b11220bfc0688a2b0c96175c46880450086004c06c84690356250caa08565141e07d44f186190c56322c40588090c261ecc98e893f05c60a0414d866e81b325ac44888d100e6003c044890b008600fc0208a1f03520362068c8d100e6003c044803f00ee242c022804300820f743e98a1f146e25ac0d482fb01a2224406cc7e313963f9c4da80831e723d5c0c2847f1ebd03460398045008600fc0068c0d05564af497f819f28a207448b284611e0901de039804500ee002c1ee899302be034203bc07711a20044007813d00ee04cc485899300e6544c95f81d1004e00547f3896b01b2272c1768195146d04ce4858073001e264c16a8229002200fc09a8891023e0bcc1ac87530e4604cc4da8fe7139602547e94133a95601ca03bd33700e601dc44c81731156229446588a109b20b4414e8247118901de99b8057055e01cc008800f001a04d406f8013007e01040f9813305aa01dc46f887912260bcc0c6876680ef01cc99b800f0112015c1578011001a04d406f85c300ee1aa40ea407780e6010c02081db00ed04ce02b82af00e60044007800d026a00fc020887d11ca25244c6891705f20a74099417391ae2344452800b02e506be356888c81b325ac4c980d9145505ce45580d91195000e26c896b236e000a03ec4d900fa2244440888910e621bc43f88830ba2148c11085bf092a0d3203ec4d900fa287c4e589e303521bd203ec4d9036e26a403e88af133206bc47485bd02e506de2dd8495037606fc0db88eb137607bc3d28c5c836f148c24a85bb0ba20d340db86c312a506fe01f8041138227544b088fd01c6176404a8de9069906ee0df81bb118a088447e41bf91d6088445841bb892a06dc11088b30776232a0dbc49511de0eec48141ab808a010c0d541af821a21fc071894c835715bc23441a99216287c0ff896a832b242c022804309b24c8450f89e312d60cdc42e4193833225240ff88e48007000c4b2418f849a03f2001c86312a6253c4b08959066e12440014073831e01cc433806f0016225a0c7c0732472219a039c07310da241c0c781d1031e064ca48418f904620e4022803f03263bcc423807310da1354020818f07ba119c42c833b1091063e039818f10d9064e039886d03260044007803f008206544238fe7108a1254357884d09c2143c4118137125d0656039886d032a21240c7807310da119c48341958792064c03984391d75064e0ca8823035213742708849108e01cc43680450356064c42c41ab907201cc436849b105906a642680730d5e21b20cac16f08fe00fc02080a883270f740c7c6ad10bd01ce26c8859107201340ff85dd0fa64c84424807324621e2c41186f5108d05260a48374824b178c0d940fd89220492050c3c901420ec2033c0fd193a083c03386a90489019e0ca80670272317c58c8a91023e13e425a8023032a2c640338c5f21b20bcc5f540fd8cfe019c62f80fd1902063c1228491026247743518c7716320df45f58c4f025217248ef418f831e065458c418f8352327c5f585d70326019c62f8129099a10ec0d585ff031d06ae26681290d42162c403868723b506a607e86b91901064e03387cd18bd03f60c980fd193e019c62f8beb05ea15540938a90832719fc07e8131048a327c32a84c50826019c62f84950d0e1a043428c6f029a2fac63b82f50dda0df440588070772180c99e40fda49e065458c819300ce317c62780d58252104c12982ef01fa1a0c06a4195801a2a420c9c4cb098e31dc8ee8c80831f4c2c54840679522019c011926680cf48e464e8a91001a019c24c8beb16321e2c63b80950d7232048d78c97066e17441eb4067a4723274548800d1632327c09084cd0932019c3fa8beb031e201c9218ea913e631bc0a68c76831f48e464e8a91001a2c6499985f31b562dea033c00d16321334090927925710006000806709e5063618480a8800318fc20e83090cf2170c0009337031a112c054418d80be1394230802312e229320c5c2f705e6306a099d0cb213206147f54053801601bc576923900a5039e33c85c301cd048e011917280bf017c5a88a450266062c0918b2a8317177485e928705c6008a099c05f16a2)) (q (ReplayFast.packedGroup 6 0x1a5c0938302807b19ac05c851b0df21d6c146803d056248e418186ad164d04fe006860b0cfa19ec01e402f808e05b4010826104fa09e40a3802f0126037c10c813f2436026206fd0ef02863e2204ccf5b0286420a049d21b107900f601e805c805f0084023816d012600bc26e8461004d00be0108047012606b40b7816d04f2051c130809909f2009c33580df0ce2142c84180b9051a00ba06fc3e1007e13b2049c1b310d21a8c2308c0d0d2211740664047808e06940d080df0d3e01f40b78309012602e414686f70a361be43ad830300e622a2049c0931eb504fe05c828d02021f7428d40df9f76053c184918e808f011c0104093829e428203ec309061607a2023c0df06e2011c02e878b014900f604986ad0f3a00f2023c121027e01f402340df8222303406f8017013d04fe33586ad26e225b2010c0b7027e0c2401088b7029e3d4209fd01b1ed205840108309016d03de23a8040816302c458040dd889e0372046c371000711b4001407f83360602029c04d00a62b9c03f91af15d9014e07b8ab100fe2bb454f814d00a6023456d91dd0ede2b3a046c2ef1346023207bc07f15da2a7c0a6816f0f2e1864332866715ce2b6c071813f05c603dc8fe925f009904fe09f807f15da1f4c12286290f2e199c56d866515ce2a7c0a68a8b049a0a7402682f90826516a03fc14d0d2e01fa0a6c14d08c2060a0a6c05f029a0514576897d027d05360c1814d08c209120a6d17315da1ab409f407f80a62bb4207824500fe1c2456d407f95da134c03f8ab1153e094c0a6407f95da2a7c0b7883700fe2a2c126814d809a0bf432b814d2666202477d8c9108c22b6a03fc16f106e2a7c03f943908c24d8490d804d15b613c41a2814d83fa07fc6e68ae68057092407184d1066e00aa09fc05315d504de80082651ff904ce02a81330d66060c54f8a5d0f3e04d63a8928f07f104ce5318245154a16f41128133154a12bc20984910fca1a2407385f5236e1e5c56a8665069a174457b4133844a16f43fe87f523c61e7c07391b7235e2b548e88af680ab04d402a8adb02662b7a09ac1350fa62b8a02ac13515c62abc09b87d300aa2b7a09bc13715c22abc16b8a5a80ab015454e85dd246202bc17782530e221d4c3a892511df654348d78adc826f04d40378ae2826b04d457086ad15be1abc2378ada826b002c56f9371066504ce35886b315c601bc570412d9b021acc6c1412b9576003402e4117898e550a06bc1211d510306060812d266e3042060c12b0182302406b80c1022e301c026800d161e2fc48d988e107c504b609580c102a9035e3598c108183035c60180c1022e301c0959337182218a43568c130bba48c45878b61098e4a2c170804c81af030408b8c070256190460886ad1826102c2e2867b0bba4a249188565161e035c47b91af180a0ff40cc40c197c204b409a8b0f026e301408b8c0708260134090814d180603040994137826a2c3c2568117180e04ac1e4837d09ee013409087330f4a49448d78199078e1f6c6089207181504d604b804c825b4dc4608812b22e61ab46094117825a304409a8c130cce045c60484db0a79045e09a8c13025a3044095866b09f2045c09b400189d204e400041178cce045c3534137826a01546094135825604d43588c08826b04b4099d371182104b609586b30d5a302435c8c128257303c2378c0f001630443e98c130d5e302208ec2e70d7a05a207dcac900de2b2a07cc10f00f102be07c80af149503e60738a4d26e2017c0058970815f039c52680af0d5e017a057c46f015e039e8b980e709ca137c02f806f14961acc2f28a4881cf29040378a4b0fa62924359805f0d72177452180e7270e28fc24a83bb235e291a073c06f14961f4c52486b300be1ae452191730826290425685650f2e199452385d1066e1fba001c003027d036600180e681a3000c35b4069800601a2065c0030571028600183808123000c4e1408b800625e2040c003049501f600181d280f3000c28e407380060e4a030c0030db1016e001864480b3000c94040578006164a022c0030ae9010e001920c8083000c030400f85c6003a01fc7d3004e45ca007c0030bba08fc9968079235e45cc3e98089001e1cf40cf8069061a0c9c34d400f800601e404485c5001e0aa44bc85f1062a0202007c25524120c341b885150a1e003a016c0ed01f5004e27c93ab090e0dec0454011824e032a007d2bd229e4d22001c01108de004403e8513000603440088013008a00fc779802d001e1ab4481402d81a200b2007c00f01420242001c0d900ae03440088003008a00fc0208059121e279444980431de6273404a84d11f9e038c4b74043800601f4039890f0022004c021803f0a1e03e4184805b05c2235a07cc0730932004a06cc45d0021034600881d100f9004600180130cfe03e4039805700fa0754009867f00221184095401180e6015c03e81d5001a004400780d101b20b8c09e92be81b3004c001867f01f201cc02b807d03aa003400180130086010415580d905c2032479940d98006004c35788d681a301cc02b807d03aa003432380030082067c60680d1002a3f9c27680d90cc60aac0b2867681b3000c009867f01f10346184807d81a201cc007801100fa04dc006805700b21bfc17181532921034603e8073001e004409b80130cfe020e27c80828123) (q (ReplayFast.packedGroup 6 0xc2c9c092bd04aa0a0406581f4803f2a5c55382d714a5001e18480310006001c08881d5003e45cc00a808b00e64a2200fc0310006001c08881d5001a191c04380a106120c2c0ae8033003e032422f8868806700c400180070222075400693190065007e00189a30062000c003811103aa00e405086b108e6007a018c3090e2e000c0188053000e0444020803308e60122019c0070222010400181d506120c2c46193810e7a01a403e819b04120c9c2558201007900c68d780070222000c184830b03aa014c35180b5008d001e0018309017601440cf800700a600c48d7922b0d464aac0198054806302ec0038051033e066c184830b00ae00c406393812472028c104898b019100c602b80030176001c0298051033e0c241858031270201f40f9804f06ae12cc54a4057800e0c2418583ef0f3600c2003c0bb00a2067c0cd800700060c24185800d24120fbc05980990c32453c02b80c90d4e03340b08f8b1eb20a3c7cb40518176073c184830b00a20034323827f01421084048832f29ed015e8f9825680a3014405d80030616014c02b8031235e1a8c023c055006618e40234033a36e01843598af700662b52030c06f236e2be456b803380660132018c3090e2e000c05d8053039e0c2402680490cd602cc03080c500da47f404e91590fee03e40d181a103fe460401891871fda0f44569404980921abc3d6405786120c2c0429381016a493416281f30b3a1844031804f0d1e04c2028c0bb00060c2418580ad00a6015c02880b5058a028c03192390f5a2c02028c30b061202ec3cd80c700a2068c037806d0191015e0568056818f45cc02840ad8176073c00383090616003490480990c3a028406380ad0191031e006827f0c8e052c06381630842023c039832c818f482430e828d051602b483840b5a456067c9964051809a028c028409d800e0c24185916d020a032484f9361016a013c8a0809d01a503161ee81190da902ee001847c817318fc04340b386120c2c03989ee808f197c023408d85f20bbc060407f965e002c59840638c221864023c0730ced007635987d300cd001e00e800700fe0c2405992d1018a0b1400b808d0616018c392828b20260acc04f80db01810076003807f061202cc96880c5058a031c00e830b008e4ce404680630e4a404481b82b301820be417d8b1516660a7413281b9165e40bc31b81f88167001c0858309061602e4059804081730c2c031808d000e068c05d8309000602e206dc28b04823f0205dd0430516414205cc10b0082014c0d081a3021602e407a873d095e015205cc6a306de0cfc46640b382160034904861d015b117c078408d86120c2c003810b000638a40ea845b20c60234006920901e2024e22f8040811b000c02984ff00f2417a031c00700fe000c184830b03be4934046806320aa411c04c80b326c2013c033800b00d9023608581d502ba0032031c00700fe015e18481df249a47f40a0804d235e01461768aba800f0c2c04680ad00a20c24049800326c2001c335808d00ae046403c807306d60d941a980b90eae20c40318ffd026e401c29a856d0f8e1c540f881d70411018e14680bb20624124825853501ba15b482887c501b63a9437e901326f204bc7e08063034a027a003c30b011a02649b083090126001c800813700ce01cc336900c800f0c2c0469361015a0144184809303be000c14680bb2062015c08c807900e60dac1b2904d20a64124825853501ba414406d924d20260acc003942f1565037634f889509fe0f2c21e875f09ad036e0cf946b00be141482740bb851a061c0c890130e1a3f0205cd04d051a4022028c3090616411c802810126c2013c819821901660a9c3a487af00ae01cc1b5835320ca01442b640b38cda01cc83240ad8616023400181fb01330c24185815c8127411482a828d200502360bd808d20760a3c802408d851a0a2c7ff403d843e00f2038d2c500e1021e184841c80fb453c0c4404f810e1d9a023d21b28364b4201cd48b173a0b645ee402f8382019a012cb3316aa2c2c0358b1a80434d4c017803921720084012800d02da09e4866810704fa42fc10c82771ed202b4130816f1cea011c14f87490e8e1c3c0e584f9009e43940d6802720f210b4211842f01b643741ae90e6809f39d425681b3017651740274047807205b4012800d005e008413c90cd04ee435c73a828d008e41e201cc02f004202cc86b907900720a3403e4039804a00340108111034a00bc87280b300fa41e401c843d0daa437a01cd07921ae05bc130829b020203ac37c874b053e08f4049815d21890096010808d013200bc010816d017209e4866827d217e09847b490b9243641e407f8039218a0a3c052802521c20f841ef90e502fa437c21e80eb27de1be2012c02506b610bc86e4025843202b401293f0817300840f2809e8133027c00c82088127085410c90c5071e42fa023d3bf01ba21a201ed163043e42941479176805f00bc7d681432232053c1849184805f011c0b6802f060a051a017c047004200bc9df809901720034049816d05360a34080851b0df21d2c06f803d054a08541c7828304d500f60238021005e4efc04c800d012605b4335813f009e182401e80d1007d037e0238021005e4efc04c80b9001a024c28d86f90eb61d2c080828d02da037c10c82a50cd604fc0278609007a) (ReplayFast.packedGroup 6 0x4e8d9867f01f64cdc0068b3d18e6093c1688007175616e4a7c8038800f46cc91c800b000e2adc563806f15fe4dc4122837b09661c5c174804b0da6149c3a992610d82004c407921915e214fc02a86e915ed004e20b804c800f48e40059371048a19fc009933700ce00340178109002e2e64003807e802f002c12791a905761d54360801b091e046a000c00122cd004e0059371048a33e45d382d5044a4cdc249812700ce00341278c2d16761d5403084b50d8216241be8013090a34dc8ee85fd0b16357a00ac005154100460088019002e095402181030b3a169404d92f3008e0d9c05e8014803309543239209050e040c15480cb03b9005e1b78255002e016c9044017822a01e200ac5af045e08b40404007896a035c99481bc800b00240018051002a00d40688005252a027c05280210032005c03a84a101b20802002c0d122e600540038005006a000c01281150daa01e41f4817510d6517c0a8402581a245cc00a8007000a0c1401a8009000605641c3831312be1a7c0cb8b59033a19b4348927d2546009200ac00d266e020c0018009006a00141828007001a4bfc99b803722e600ec02b80f9021e010445e87f7034e0fa40b780450402033c0a4801480af0a2405e81248077000c004800d000a0c1497f8037266e001c01a80b7022a010403c88bd036a147c1008020800f0024001914f26a6001c0068c0d036a00de04b8028800f4b1404780890706171401b8035000e453c00480030076014606880288077088c389952702e900de33d8076800f045403c9126800b00d40018005022a010403c836b06e602ac01b8007011d00de0018035000a045403c804106e60dac36a91f700120efc2368045005245cc0bb82011e0a463c896815b1f7500d602c803b006e10ac001800900ae45cc01a805d09f212ac2e2842712ba01147828157033a0034a74805101f201ec1e0405d806a034402e405981a2000c0048057006a45cc21580370076016402ec045019d016649d84f909fe067441780f9036501162318092807700ec9a9914f0006002402b81b48077000c0048057006e45cc01a803a806f000c004805722e600d499b800d0e2e0b94022805f006e07b48a7850302121ac402e4037808a1c5c1729337001a19e421580030012015c8b98037052604e40ba893a806f00d499b800d0e2e0b9421580030012015c8b98139006d011638b82e5266e003421580030012015c8b9803500ca01640478037844e2ccc59e8037161500ee068819c806b05bc01d9295229e0344001800900ae04e491c928709561eec0ba8045006a098c07740458b8a51c42ab80bd086a081402280e1078100ee001800900ae00ec068816f0006002402b809f014a006400b807501b212ac47680e480b30b9409c40578a1a00a2028c2e30012009c00194e9018604f2023c2a900b217c201ed1b314ca00f4533800f0bba0124029846f270e011c8d7831480931acc3e98a62808f177433d80712a6500f6007803d2a1e11bc0238a64807b298c35691b314c900b607694de801f00f402b800f005a007431880510946014c254848d009202c43fa927100c62b8c20992290b1a4dec554406380a201242518053005a1acc2308afe809300b400e84a300a61f4c0b8848d25ee18c4251805300921e5c3248667154a063c56f402d80a212a4580802d0fa62bf2016c4a900a22c0402b84a3091a01a4031867d0f2e4a1c332802d09dd018e254806280d301a42838ae080d346dc56b864f00f9015e02884a300a612a42468057160201a402a806d15fa193c03980af236e2b5c03ec3ab235e2be2039c4af08262ae453282250fca2a9a036c4a900ae01443e98b0080d312a402b806380a24c845804061a3be489498940578946014c25480631266018c03484a300a6123402b82d700c204ca02bc0630946015a030c0610d4602ba031c46100c60144254848d00aa1f4ca508ad929a21b043ff93650a762bd2034c051157601243e98ab68093128c02440638946014c00480630d662ada031c48d0952128c004805700a6018405791b71265018611282d7096a04a48fd80bf05761b042fc87ff040d015e0b8805280a31a5c01ec4a300a612a40048932803b00f4549801d152a1ab40048066807b4dc4029801d152a1abc358803d152500760268057003a2a2402891b7150e2a048d78a8f03fe07643e187890fb22a148d98a9309223fca02bc0510bba48c40294051815e0074544867b00a22a1c8d78a81005a2a1403787d31526019c31487850d662a0c02984df250d00b62e2802c80a302bc00e8a89150201448d78a8e80a31bd40ff804c803b1ae4029806f003a2a4a027c6b126e2014a024c6b300a5011e3578052807b002c033400189b6000201cc2cf01e500ce27181448023000c186400988e603da003c5c50779000e00887d300160024003800303f62aa454f86af154d00460048007000602e4008917300462a7c55380318d662a9200fc93300a5005609686b102fd0046001800700650026018800700060c241859337007200cc33d91af0f2e4c848b985dd0c3212b4038920902220dc402091b70012007c00a832b01160efc246801119ca33a466983bb199100463598caf00222e2200fca97003e04cc5534039816604442398040806709b466c897d19b500c6185803102220212018c6470612)))) (q (q (ReplayFast.packedGroup 5 0x7fc8798fe502f2015a005c00f0332011c021800b0075003e256822905e6003c022816b0041003e007801d0ede0102007c2f3095a038c02b81ff009604a40074015827202a2003c79701a2001a009c00501cd001e8b980310cbe006c011803700b200fc01b801b0cbe008c01880590056199433d8049000e00bc316824d002a004c014802d00010166015865f0c921acc2488067049a18c407e80a68063197c00d8023006e00c432f801b004600e201bc65f006d015e11b908c80a3359c0ff8cc2805700ac32f80d1006f4a1c00d802300a500ae32f801b09f24a1c011802b0cce1acc56f402b89f2197c333801b250e008c01b400b83fe174c0154007800e002a00fc007003d013e00389328097001c45f4049800e2a4a023c007196101160038cd28087001c6824041800e35aa01fc00715f900ee0038d108073001c5534037800e2b8201ac007157100be0038af88053001c5644025800e2ffa010c007199100760038d9280370b8c008401989f2006400d801d00421a8c01282ed005e13e40939173007e00a40cf90ce805f0ac4099402580361acc0028aa48043001400e801b0d662a94057825311f5007600c82d905ae012200dc7d3003319fc00480051265005e16c82f30452126489840158a4649ea009c4130c9e148c95681b08003000456b400f8f924894399400d898e197406a868104a60bbc2098e49022e104ca82400b801e12aa003c0050003001c0279337000a005c000838b2472001c005863f0b864dc438b80531576007453382cd0c5a093c2df822506f6003400980550ab62bec291804d0ba646d455440138b7e486410187a50a461c8c089400d9576093c316805307162bd4290820300aa01ac2b283410c69000691c8013003246cc0379337000233d4651800d1652002c9038cf3004604e425a8121011a4362000d337001a001c31f802118d62ce409d80390ea23bec00d868d0b2a000400a810d05de03a200dd337001a008459c800b094a005409c8d470046006a010c00b240e048a00dc12705de12d486c4019802646cc6ab9207002646cc6ab94fd2366353c33f80fb0016008c8d9867f01f6003459e8019023e48e425a81390316436200cc0132472349467e863d248e53f491c8abb001a04e4599812b001634740118493096a12a48724013a472002c009801919fa006c99b8d1d1576124c095800d004612a45998139096a439200dc5cb0d51006699b91b30032001c31585210f06328c32886b9235e1e2c086819919de104c2b487da803301bc8d98c55000e002c006802316521e0c65192bb011a0a740cc83b50181004e009801780de002c99b93710245) (ReplayFast.packedGroup 3 0xcdc2e8800b00a612dc20983d3060e1fbc1f987650051003e007805308de2adc0078053006a1ab40058aba801f004c55b800f0fa62aea009c6b30069003e3578034801b001456f400baa76000c8b9850d0bba1f4c00391af0d721e2c009800b001a2fdc5fa8bfb004a2ff41dd83fd092a15949c38bf2801b001c009808d0f161ae48d787d30bba45cc286800b014a00548ae947b023a0132005d1fd014a002c007822905e6005c006809525de3fc4395868723950036179800d1ace01441b0868722c5005e00d8cc3002e2a6a00dc2f3012a3fc43438480801f06640078ca7194a32bc1dd849507fa14cc651400f85f2)) (q (ReplayFast.packedGroup 2 0x4e003800e801745cc002800a801f0154000c00101a2002e0298009009d000600080af001e002c01c825305de013411481352399002e02680130016014a009c019001d00060098009236e00048b991af00661acc56a8af7060e2b1a009c5dd0012000421c800f246204cc16b803c800346dc00091af005e) (q (ReplayFast.packedGroup 1 0x3440004003800a002400182bc800b0014004801101a2003c990801e80030024002801f0016000433580272642004a000c00500124c8400380010019) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31801 : (runProg 6 (evenMask 217) (s31801,get4 s31801 0) p31801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h45 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31801 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,Z7042,(R u1 Z8 1)⟩,⟨Z938,Z4673,Z938,Z938⟩,⟨Z2058,(R (R Z5221 u87 87) u91 91),Z2058,Z2058⟩,⟨(R u57 Z2926 57),Z6064,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z243,Z4080,Z7196,Z243⟩,⟨Z1336,(R (R Z4784 u78 78) u91 91),Z1336,Z1336⟩,⟨(R u45 Z2306 45),Z5387,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3170 64),Z6306,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4242 u87 87),Z7437,(R u4 Z554 4)⟩,⟨(R Z1574 u32 32),(R Z4903 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2463,Z5537,Z2463,Z2463⟩,⟨Z3454,(R Z6576 u95 95),Z3454,Z3454⟩⟩,⟨⟨Z714,Z4396,(R Z7734 u95 95),Z714⟩,⟨(R u117 Z1903 117),(R (R Z5088 u86 86) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z5751,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3680,Z6795,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u78 78),Z7071,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4705,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5266 u87 87),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u121 Z2943 121),Z6126,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z329 u72 72),(R Z4128 u86 86),Z7253,(R Z329 u72 72)⟩,⟨(R Z1417 u32 32),(R (R Z4807 u78 78) u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2368,Z5417,Z2368,Z2368⟩,⟨(R Z3237 u61 61),Z6364,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u45 Z603 45),Z4278,Z7462,(R u45 Z603 45)⟩,⟨(R Z1734 u42 42),(R Z4959 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5574,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,Z6642,Z3530,Z3530⟩⟩,⟨⟨Z736,Z4488,(R Z7794 u95 95),Z736⟩,⟨Z1949,(R Z5129 u86 86),Z1949,Z1949⟩,⟨(R u117 Z2743 117),Z5841,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,Z6844,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4001 u78 78),Z7103,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R Z4740 u78 78),Z1146,Z1146⟩,⟨(R Z2212 u44 44),(R Z5312 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2979 121),Z6182,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4169 u86 86),Z7322,(R u65 Z422 65)⟩,⟨Z1481,(R Z4842 u78 78),Z1481,Z1481⟩,⟨Z2411,(R Z5453 u91 91),Z2411,Z2411⟩,⟨Z3337,Z6424,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4309,(R Z7522 u95 95),Z653⟩,⟨Z1799,Z5005,Z1799,Z1799⟩,⟨Z2602,Z5677,Z2602,Z2602⟩,⟨Z3579,Z6732,Z3579,Z3579⟩⟩,⟨⟨Z773,Z4536,Z773,Z773⟩,⟨Z1973,(R Z5172 u86 86),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5954,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3789,Z6890,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R Z4041 u78 78),(R Z7141 u95 95),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1288,(R (R Z4763 u78 78) u86 86),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5338,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u121 Z3027 121),Z6238,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z493,(R Z4197 u87 87),Z7384,Z493⟩,⟨Z1520,(R Z4874 u78 78),Z1520,Z1520⟩,⟨Z2436,(R Z5498 u91 91),Z2436,Z2436⟩,⟨Z3385,Z6512,Z3385,Z3385⟩⟩,⟨⟨Z669,(R Z4352 u91 91),(R Z7599 u95 95),Z669⟩,⟨(R u68 Z1848 68),(R (R Z5059 u86 86) u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z5707,Z2663,Z2663⟩,⟨Z3633,Z6768,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),Z4615,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2012,(R Z5194 u87 87),Z2012,Z2012⟩,⟨(R u117 Z2843 117),Z6016,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3837,Z6942,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7047,(R u65 Z20 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z4682,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u120 Z2068 120),(R Z5228 u87 87),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2930 121),Z6078,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z4104,(R Z7206 u95 95),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1340,(R Z4790 u78 78),Z1340,Z1340⟩,⟨(R (R u45 Z2320 45) u61 61),Z5398,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R Z3183 u61 61),(R Z6316 u95 95),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4247 u87 87),(R Z7444 u95 95),(R u68 Z574 68)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z4918 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u64 Z2470 64),Z5552,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3467,(R Z6590 u95 95),Z3467,Z3467⟩⟩,⟨⟨Z718,Z4404,(R Z7739 u95 95),Z718⟩,⟨(R Z1919 u109 109),(R (R Z5099 u86 86) u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2728 53),Z5800,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,Z6802,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3980 u78 78) u86 86),Z7076,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z4722,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5283 u87 87),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u57 Z2947 57),(R Z6136 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4134 u86 86),Z7275,(R u4 Z339 4)⟩,⟨(R u96 Z1432 96),(R (R Z4812 u78 78) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2391 106),(R Z5424 u91 91),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6372,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u45 Z615 45),Z4288,Z7475,(R u45 Z615 45)⟩,⟨(R u106 Z1743 106),Z4967,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5579,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,Z6666,Z3536,Z3536⟩⟩,⟨⟨Z744,Z4496,Z744,Z744⟩,⟨Z1955,(R Z5136 u86 86),Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z5846,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,(R Z6849 u95 95),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),Z7120,(R u4 Z152 4)⟩,⟨Z1155,(R Z4748 u78 78),Z1155,Z1155⟩,⟨(R u108 Z2221 108),(R Z5318 u91 91),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2999,Z6192,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R Z4178 u86 86),Z7343,(R u65 Z430 65)⟩,⟨Z1498,(R Z4847 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2415 45),(R Z5462 u91 91),(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3352,Z6436,Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4316 u91 91),(R Z7537 u95 95),Z657⟩,⟨Z1813,Z5036,Z1813,Z1813⟩,⟨Z2610,Z5688,Z2610,Z2610⟩,⟨Z3585,Z6738,Z3585,Z3585⟩⟩,⟨⟨(R Z782 u32 32),Z4546,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1977,(R Z5177 u86 86),Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z5970,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3795,(R Z6908 u95 95),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4045 u78 78),Z7150,(R u1 Z186 1)⟩,⟨Z1302,(R (R Z4768 u78 78) u87 87),Z1302,Z1302⟩,⟨(R u108 Z2275 108),Z5356,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3039 121),(R Z6258 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z517,(R Z4208 u87 87),Z7398,Z517⟩,⟨(R u96 Z1539 96),(R Z4886 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2446,(R Z5506 u91 91),Z2446,Z2446⟩,⟨Z3415,Z6538,Z3415,Z3415⟩⟩,⟨⟨Z676,(R Z4362 u91 91),Z7619,Z676⟩,⟨(R u68 Z1857 68),(R (R Z5070 u86 86) u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2688 u56 56),Z5722,(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3642,Z6775,Z3642,Z3642⟩⟩,⟨⟨Z869,Z4650,Z869,Z869⟩,⟨Z2025,(R Z5203 u87 87),Z2025,Z2025⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6033,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,⟨Z3854,Z6982,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3890,Z7055,(R u65 Z25 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4689,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2083,(R Z5233 u87 87),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z6094,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,Z4116,Z7223,Z281⟩,⟨Z1358,(R Z4796 u78 78),Z1358,Z1358⟩,⟨(R u45 Z2351 45),Z5405,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨(R Z3207 u128 128),Z6334,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u91 91),Z7451,(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),(R Z4930 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2485 108),Z5557,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3472,Z6602,Z3472,Z3472⟩⟩,⟨⟨Z722,Z4414,Z7764,Z722⟩,⟨Z1931,(R Z5106 u86 86),Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z5808,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z6814,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3987 u78 78),Z7084,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4728,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5297 u87 87),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u57 Z2953 57),Z6154,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4148 u86 86),Z7296,(R u4 Z352 4)⟩,⟨Z1447,(R Z4819 u78 78),Z1447,Z1447⟩,⟨(R u45 Z2403 45),(R Z5429 u91 91),(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨(R u64 Z3270 64),Z6390,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z637,Z4293,Z7490,Z637⟩,⟨(R u106 Z1755 106),Z4977,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,Z5586,Z2560,Z2560⟩,⟨Z3543,Z6702,Z3543,Z3543⟩⟩,⟨⟨Z753,Z4505,Z753,Z753⟩,⟨Z1963,(R Z5145 u86 86),Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z5855,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R Z6854 u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4026 u78 78),Z7125,(R u4 Z157 4)⟩,⟨(R u57 Z1245 57),(R (R Z4752 u78 78) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2226,(R Z5325 u91 91),Z2226,Z2226⟩,⟨(R u57 Z3003 57),Z6202,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z452,(R Z4184 u86 86),Z7358,Z452⟩,⟨Z1506,(R Z4853 u78 78),Z1506,Z1506⟩,⟨Z2419,(R Z5478 u91 91),Z2419,Z2419⟩,⟨Z3359,Z6496,Z3359,Z3359⟩⟩,⟨⟨Z661,(R Z4334 u91 91),Z7580,Z661⟩,⟨Z1817,Z5041,Z1817,Z1817⟩,⟨Z2634,Z5693,Z2634,Z2634⟩,⟨Z3593,Z6744,Z3593,Z3593⟩⟩,⟨⟨(R u96 Z794 96),Z4598,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1995,(R Z5182 u86 86),Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z5986,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3805,Z6917,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4054 u87 87),Z7175,(R u65 Z208 65)⟩,⟨Z1311,(R (R Z4773 u78 78) u87 87),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5361,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3086 108),Z6270,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4226 u87 87),Z7412,(R Z540 u91 91)⟩,⟨Z1566,(R Z4891 u78 78),Z1566,Z1566⟩,⟨(R Z2450 u109 109),Z5523,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3422,Z6546,Z3422,Z3422⟩⟩,⟨⟨Z706,Z4373,Z7694,Z706⟩,⟨(R u68 Z1863 68),(R Z5074 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,Z5736,Z2694,Z2694⟩,⟨Z3649,Z6782,Z3649,Z3649⟩⟩,⟨⟨Z888,Z4656,Z888,Z888⟩,⟨Z2029,(R (R Z5208 u87 87) u91 91),Z2029,Z2029⟩,⟨(R (R u120 Z2906 120) u128 128),Z6040,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3866,(R Z7005 u95 95),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3910,Z7062,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4698,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5256 u87 87),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z6109,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,(R (R Z4124 u86 86) u87 87),(R Z7239 u95 95),Z304⟩,⟨Z1367,(R (R Z4801 u78 78) u91 91),Z1367,Z1367⟩,⟨(R u45 Z2358 45),Z5410,(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨(R u64 Z3218 64),Z6342,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z4265,(R Z7457 u95 95),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1706,Z4949,Z1706,Z1706⟩,⟨(R u108 Z2493 108),Z5569,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3498,Z6622,Z3498,Z3498⟩⟩,⟨⟨Z731,Z4472,(R Z7783 u95 95),Z731⟩,⟨Z1939,(R Z5112 u86 86),Z1939,Z1939⟩,⟨(R u117 Z2739 117),Z5815,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,Z6833,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3992 u78 78) u91 91),Z7097,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u24 24),(R (R Z4734 u78 78) u87 87),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2189,(R Z5304 u87 87),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6172,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u86 86),Z7303,(R u1 Z398 1)⟩,⟨(R Z1471 u61 61),(R Z4824 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2407,(R Z5447 u91 91),Z2407,Z2407⟩,⟨Z3323,(R Z6414 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4304,Z7499,(R (R Z648 u78 78) u109 109)⟩,⟨Z1787,Z4996,Z1787,Z1787⟩,⟨Z2581,Z5661,Z2581,Z2581⟩,⟨Z3570,Z6718,Z3570,Z3570⟩⟩,⟨⟨(R Z757 u95 95),Z4510,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1969,(R Z5159 u86 86),Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z5866,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3783,Z6871,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4032 u78 78),Z7134,(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),(R (R Z4757 u78 78) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5331,Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z6222,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4190 u87 87),(R Z7367 u95 95),(R Z465 u42 42)⟩,⟨Z1510,(R Z4858 u78 78),Z1510,Z1510⟩,⟨Z2432,(R Z5492 u91 91),Z2432,Z2432⟩,⟨Z3376,Z6502,Z3376,Z3376⟩⟩,⟨⟨Z665,(R Z4344 u91 91),(R Z7588 u95 95),Z665⟩,⟨(R u4 Z1828 4),Z5055,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5699,Z2649,Z2649⟩,⟨Z3608,(R Z6755 u95 95),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2005,(R Z5190 u86 86),Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z6002,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3823,Z6930,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4064 u91 91),Z7184,(R u65 Z218 65)⟩,⟨Z1326,(R (R Z4779 u78 78) u87 87),Z1326,Z1326⟩,⟨(R u108 Z2287 108),Z5371,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6284,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4232 u87 87),Z7417,(R Z545 u91 91)⟩,⟨Z1570,(R Z4896 u78 78),Z1570,Z1570⟩,⟨Z2454,Z5529,Z2454,Z2454⟩,⟨Z3428,Z6562,Z3428,Z3428⟩⟩,⟨⟨Z710,Z4385,(R Z7702 u95 95),Z710⟩,⟨(R u53 Z1877 53),(R Z5083 u86 86),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2704 120),Z5744,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3674,Z6789,Z3674,Z3674⟩⟩,⟨⟨(R Z915 u86 86),Z4666,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2052,(R (R Z5215 u87 87) u91 91),Z2052,Z2052⟩,⟨(R u57 Z2918 57),Z6050,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3875,Z7031,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7043,(R u1 Z12 1)⟩,⟨Z940,Z4674,Z940,Z940⟩,⟨(R u120 Z2059 120),(R Z5223 u87 87),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2927 57),Z6070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z248,Z4088,Z7198,Z248⟩,⟨Z1337,(R Z4785 u78 78),Z1337,Z1337⟩,⟨(R (R u45 Z2316 45) u61 61),Z5388,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨(R u64 Z3171 64),Z6310,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4244 u87 87),Z7438,(R u4 Z557 4)⟩,⟨(R Z1576 u32 32),(R (R Z4906 u86 86) u91 91),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u64 Z2464 64),Z5539,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3455,(R Z6578 u95 95),Z3455,Z3455⟩⟩,⟨⟨Z715,Z4398,(R Z7735 u95 95),Z715⟩,⟨(R u117 Z1907 117),(R (R Z5090 u86 86) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z5752,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3682,Z6796,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u78 78),Z7072,(R u65 Z34 65)⟩,⟨(R u53 Z1030 53),Z4706,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5267 u87 87),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u121 Z2944 121),Z6130,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R (R Z4130 u86 86) u91 91),(R Z7259 u95 95),(R (R Z330 u72 72) u87 87)⟩,⟨Z1418,(R (R Z4808 u78 78) u91 91),Z1418,Z1418⟩,⟨(R u106 Z2385 106),(R Z5419 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3258 u128 128),(R Z6366 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z606 45),Z4280,Z7464,(R u45 Z606 45)⟩,⟨(R Z1736 u42 42),(R Z4960 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5575,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z6646,Z3531,Z3531⟩⟩,⟨⟨Z738,Z4490,Z7819,Z738⟩,⟨Z1950,(R Z5131 u86 86),Z1950,Z1950⟩,⟨(R u117 Z2744 117),Z5842,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,Z6845,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4002 u78 78),Z7104,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u24 24),(R Z4742 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2215,(R Z5313 u91 91),Z2215,Z2215⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6184,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u86 86),(R Z7323 u95 95),(R u65 Z424 65)⟩,⟨(R Z1495 u95 95),(R Z4843 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u45 Z2412 45),(R Z5455 u91 91),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3339,Z6426,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4310,(R Z7531 u95 95),Z654⟩,⟨Z1803,Z5011,Z1803,Z1803⟩,⟨Z2607,Z5678,Z2607,Z2607⟩,⟨Z3581,Z6733,Z3581,Z3581⟩⟩,⟨⟨(R Z779 u32 32),Z4541,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1974,(R Z5173 u86 86),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5958,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3791,Z6897,Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z175,(R Z4042 u78 78),(R Z7142 u95 95),Z175⟩,⟨Z1296,(R (R Z4765 u78 78) u86 86),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5339,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u121 Z3028 121),Z6242,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z512,(R Z4198 u87 87),Z7385,Z512⟩,⟨(R u96 Z1527 96),(R Z4875 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2437,(R Z5500 u91 91),Z2437,Z2437⟩,⟨Z3390,Z6518,Z3390,Z3390⟩⟩,⟨⟨Z670,(R Z4358 u91 91),(R Z7601 u95 95),Z670⟩,⟨(R u68 Z1851 68),(R (R Z5061 u86 86) u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z5718,Z2665,Z2665⟩,⟨Z3635,Z6769,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),Z4616,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2013,(R Z5196 u87 87),Z2013,Z2013⟩,⟨(R u117 Z2844 117),Z6018,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3839,Z6943,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7049,(R u65 Z21 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4685,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u120 Z2070 120),(R Z5229 u87 87),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2931 121),Z6086,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z4109,Z7217,(R (R Z277 u72 72) u86 86)⟩,⟨Z1346,(R Z4792 u78 78),Z1346,Z1346⟩,⟨(R (R u45 Z2321 45) u61 61),Z5400,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3203,Z6318,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z577 68),(R Z4248 u87 87),Z7447,(R u68 Z577 68)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z4920 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u64 Z2474 64),Z5553,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3469,(R Z6592 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z719,Z4410,Z7750,Z719⟩,⟨Z1924,(R (R Z5100 u86 86) u91 91),Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z5801,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R Z6809 u95 95),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3982 u78 78) u87 87),Z7078,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z4724,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5284 u87 87),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u57 Z2948 57),Z6138,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4136 u86 86),Z7279,(R u4 Z341 4)⟩,⟨(R u96 Z1433 96),(R Z4814 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5425 u91 91),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3263 u95 95),Z6374,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u45 Z618 45),Z4289,Z7477,(R u45 Z618 45)⟩,⟨(R u106 Z1749 106),Z4972,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5580,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,Z6689,Z3538,Z3538⟩⟩,⟨⟨Z746,Z4501,Z746,Z746⟩,⟨Z1957,(R Z5137 u86 86),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z5850,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3753,(R Z6850 u95 95),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4021 u78 78),Z7121,(R u4 Z153 4)⟩,⟨Z1235,(R Z4749 u78 78),Z1235,Z1235⟩,⟨(R u108 Z2222 108),(R Z5320 u91 91),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3000 57),Z6196,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4180 u86 86),(R Z7344 u95 95),(R u65 Z431 65)⟩,⟨(R Z1499 u95 95),(R Z4848 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u45 Z2416 45),(R Z5463 u91 91),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3353,Z6438,Z3353,Z3353⟩⟩,⟨⟨Z658,(R Z4322 u91 91),Z7562,Z658⟩,⟨Z1814,Z5037,Z1814,Z1814⟩,⟨Z2611,Z5690,Z2611,Z2611⟩,⟨Z3586,(R Z6739 u95 95),Z3586,Z3586⟩⟩,⟨⟨(R Z783 u32 32),Z4548,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1982,(R Z5178 u86 86),Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z5974,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3797,Z6910,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4046 u78 78),Z7159,(R u65 Z202 65)⟩,⟨Z1305,(R (R (R Z4769 u78 78) u87 87) u91 91),Z1305,Z1305⟩,⟨(R u108 Z2278 108),Z5357,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3052,(R Z6260 u95 95),Z3052,Z3052⟩⟩,⟨⟨Z518,(R Z4212 u87 87),(R Z7402 u95 95),Z518⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4887 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2447,(R Z5507 u91 91),Z2447,Z2447⟩,⟨Z3417,Z6540,Z3417,Z3417⟩⟩,⟨⟨Z677,(R Z4364 u91 91),Z7627,Z677⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z5071 u86 86) u87 87),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2691 u56 56),Z5723,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3644,Z6776,Z3644,Z3644⟩⟩,⟨⟨Z882,Z4652,Z882,Z882⟩,⟨Z2026,(R Z5205 u87 87),Z2026,Z2026⟩,⟨(R u120 (R u88 Z2898 88) 120),Z6034,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z3858,(R Z6983 u95 95),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3892,Z7057,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5234 u87 87),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2935 121),Z6096,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z291,Z4118,Z7224,Z291⟩,⟨Z1363,(R Z4797 u78 78),Z1363,Z1363⟩,⟨(R u45 Z2352 45),Z5406,(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨(R Z3208 u128 128),Z6336,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4256 u91 91),(R Z7453 u95 95),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R Z4932 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),Z5558,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3475,Z6606,Z3475,Z3475⟩⟩,⟨⟨Z723,Z4416,Z7766,Z723⟩,⟨Z1933,(R Z5108 u86 86),Z1933,Z1933⟩,⟨(R (R u53 Z2736 53) u61 61),Z5809,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3696,Z6816,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3988 u78 78),(R Z7086 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z4729,Z1093,Z1093⟩,⟨(R u106 Z2179 106),(R Z5298 u87 87),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),Z6158,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R Z4156 u86 86),Z7297,Z387⟩,⟨Z1450,(R Z4820 u78 78),Z1450,Z1450⟩,⟨(R u45 Z2404 45),(R Z5430 u91 91),(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨(R u64 Z3276 64),Z6394,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z639,Z4294,Z7491,Z639⟩,⟨Z1761,Z4978,Z1761,Z1761⟩,⟨Z2572,Z5654,Z2572,Z2572⟩,⟨Z3563,Z6704,Z3563,Z3563⟩⟩,⟨⟨(R Z754 u95 95),Z4506,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1965,(R Z5146 u86 86),Z1965,Z1965⟩,⟨Z2753,Z5856,Z2753,Z2753⟩,⟨Z3778,Z6859,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4028 u78 78),Z7126,(R u4 Z158 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R Z5326 u91 91),Z2228,Z2228⟩,⟨(R u57 Z3010 57),Z6206,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,(R Z4185 u86 86),Z7359,Z461⟩,⟨Z1507,(R Z4854 u78 78),Z1507,Z1507⟩,⟨Z2420,(R Z5479 u91 91),Z2420,Z2420⟩,⟨Z3372,(R Z6497 u95 95),Z3372,Z3372⟩⟩,⟨⟨Z662,(R Z4336 u91 91),Z7582,Z662⟩,⟨Z1818,Z5042,Z1818,Z1818⟩,⟨Z2635,Z5695,Z2635,Z2635⟩,⟨Z3594,Z6745,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z803 96),Z4601,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1998,(R Z5184 u86 86),Z1998,Z1998⟩,⟨(R u53 Z2819 53),Z5990,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z6923 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4056 u87 87),Z7178,(R u65 Z212 65)⟩,⟨Z1313,(R (R Z4775 u78 78) u87 87),Z1313,Z1313⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5362,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3092 108),Z6278,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z541,(R Z4228 u87 87),(R Z7414 u95 95),Z541⟩,⟨Z1567,(R Z4892 u78 78),Z1567,Z1567⟩,⟨(R Z2451 u109 109),Z5525,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3424,Z6548,Z3424,Z3424⟩⟩,⟨⟨Z707,Z4374,(R Z7697 u95 95),Z707⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5077 u86 86),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u120 Z2697 120),Z5737,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3651,Z6783,Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4662,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2030,(R (R Z5210 u87 87) u91 91),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6042,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3868,(R Z7006 u95 95),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3926,Z7064,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4701,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5257 u87 87),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),Z6110,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z307,(R Z4125 u86 86),Z7242,Z307⟩,⟨Z1394,(R (R Z4802 u78 78) u91 91),Z1394,Z1394⟩,⟨Z2362,Z5411,Z2362,Z2362⟩,⟨(R u64 Z3219 64),Z6350,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4266,(R Z7458 u95 95),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1712,Z4951,Z1712,Z1712⟩,⟨Z2495,Z5570,Z2495,Z2495⟩,⟨Z3500,Z6630,Z3500,Z3500⟩⟩,⟨⟨Z732,Z4480,(R Z7784 u95 95),Z732⟩,⟨Z1942,(R Z5113 u86 86),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z5816,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,Z6835,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3993 u78 78),(R Z7098 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z4736 u78 78) u91 91),Z1101,Z1101⟩,⟨Z2204,(R Z5305 u87 87),Z2204,Z2204⟩,⟨(R u121 Z2976 121),Z6174,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4164 u86 86),Z7304,(R u65 Z415 65)⟩,⟨(R Z1472 u61 61),(R Z4825 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2408,(R Z5449 u91 91),Z2408,Z2408⟩,⟨Z3327,(R Z6416 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4305,Z7512,(R (R Z649 u78 78) u109 109)⟩,⟨Z1788,Z4999,Z1788,Z1788⟩,⟨Z2582,Z5662,Z2582,Z2582⟩,⟨Z3574,Z6720,Z3574,Z3574⟩⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨Z1970,(R Z5162 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z5867,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3784,Z6878,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4037 u78 78),(R Z7137 u95 95),(R u68 Z165 68)⟩,⟨(R u121 Z1279 121),(R (R Z4759 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z5333,Z2241,Z2241⟩,⟨(R u57 Z3014 57),Z6226,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4192 u87 87),(R Z7368 u95 95),(R Z466 u42 42)⟩,⟨Z1517,(R Z4869 u78 78),Z1517,Z1517⟩,⟨Z2433,(R Z5493 u91 91),Z2433,Z2433⟩,⟨Z3380,Z6506,Z3380,Z3380⟩⟩,⟨⟨Z666,(R Z4346 u91 91),Z7593,Z666⟩,⟨(R u4 Z1831 4),Z5056,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z5700,Z2660,Z2660⟩,⟨Z3611,Z6760,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),Z4612,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2007,(R Z5191 u86 86),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6006,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3830,Z6935,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4066,Z7189,(R u65 Z219 65)⟩,⟨Z1328,(R (R Z4781 u78 78) u87 87),Z1328,Z1328⟩,⟨(R u108 Z2293 108),Z5372,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6286,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z546,(R Z4233 u87 87),Z7419,Z546⟩,⟨Z1571,(R Z4897 u78 78),Z1571,Z1571⟩,⟨Z2456,Z5530,Z2456,Z2456⟩,⟨Z3430,Z6564,Z3430,Z3430⟩⟩,⟨⟨Z711,Z4388,(R Z7703 u95 95),Z711⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5085 u86 86),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2706,Z5745,Z2706,Z2706⟩,⟨Z3675,Z6790,Z3675,Z3675⟩⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z4668,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R Z2053 u56 56),(R (R Z5217 u87 87) u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2920 57),Z6052,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3876,Z7038,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7044 u95 95),(R u1 Z15 1)⟩,⟨Z941,Z4676,Z941,Z941⟩,⟨(R u120 Z2062 120),(R Z5224 u87 87),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2928 57),Z6074,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z249,Z4096,Z7202,Z249⟩,⟨Z1338,(R Z4787 u78 78),Z1338,Z1338⟩,⟨(R (R u45 Z2318 45) u61 61),Z5389,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨(R u64 Z3172 64),Z6312,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4245 u87 87),Z7440,(R u4 Z560 4)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z4914 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u64 Z2468 64),Z5540,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3456,(R Z6580 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z716,Z4400,(R Z7737 u95 95),Z716⟩,⟨(R u117 Z1909 117),(R (R Z5095 u86 86) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z5797,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,(R Z6797 u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3977 u78 78) u86 86),(R Z7073 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4708,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2169 106),(R Z5278 u87 87),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2945 121),Z6132,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R (R Z4132 u86 86) u91 91),(R Z7261 u95 95),(R (R Z332 u72 72) u87 87)⟩,⟨(R Z1419 u32 32),(R (R Z4810 u78 78) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2386 106),(R Z5420 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6368 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u45 Z608 45),Z4285,Z7468,(R u45 Z608 45)⟩,⟨(R Z1738 u42 42),(R Z4963 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5576,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3533,Z6658,Z3533,Z3533⟩⟩,⟨⟨Z740,Z4492,Z7827,Z740⟩,⟨Z1952,(R Z5132 u86 86),Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z5844,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z6846,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4004 u78 78),Z7118,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u24 24),(R Z4744 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2216 108),(R Z5315 u91 91),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2981 121),Z6189,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4172 u86 86),Z7328,(R u65 Z427 65)⟩,⟨(R Z1496 u95 95),(R Z4844 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u45 Z2413 45),(R Z5458 u91 91),(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩,⟨⟨Z655,Z4312,(R Z7533 u95 95),Z655⟩,⟨Z1805,Z5022,Z1805,Z1805⟩,⟨Z2608,Z5679,Z2608,Z2608⟩,⟨Z3582,Z6735,Z3582,Z3582⟩⟩,⟨⟨Z780,Z4544,Z780,Z780⟩,⟨Z1975,(R Z5175 u86 86),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5962,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3793,Z6901,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4043 u78 78),(R Z7143 u95 95),(R u1 Z176 1)⟩,⟨Z1299,(R (R Z4766 u78 78) u86 86),Z1299,Z1299⟩,⟨(R u108 Z2273 108),Z5352,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3036 121),Z6254,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z514,(R Z4200 u87 87),Z7392,Z514⟩,⟨(R u96 Z1530 96),(R Z4883 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2444,(R Z5501 u91 91),Z2444,Z2444⟩,⟨Z3412,Z6526,Z3412,Z3412⟩⟩,⟨⟨Z671,(R Z4360 u91 91),(R Z7602 u95 95),Z671⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z5064 u86 86) u87 87),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2666,Z5719,Z2666,Z2666⟩,⟨Z3637,(R Z6770 u95 95),Z3637,Z3637⟩⟩,⟨⟨Z859,Z4620,Z859,Z859⟩,⟨Z2023,(R Z5197 u87 87),Z2023,Z2023⟩,⟨(R u117 Z2846 117),Z6022,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3840,(R Z6962 u95 95),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7051,(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4686,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u120 Z2073 120),(R Z5230 u87 87),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2932 121),Z6090,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4112,(R Z7218 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1347,(R Z4793 u78 78),Z1347,Z1347⟩,⟨Z2348,Z5401,Z2348,Z2348⟩,⟨(R Z3205 u128 128),Z6322,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4250 u87 87),Z7449,(R u68 Z580 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z4922 u87 87) u91 91),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u108 Z2481 108),Z5554,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3470,(R Z6594 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z720,Z4412,Z7755,Z720⟩,⟨Z1926,(R (R Z5101 u86 86) u91 91),Z1926,Z1926⟩,⟨(R u53 Z2731 53),Z5805,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3690,Z6811,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3984 u78 78) u87 87),Z7079,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4725,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5295 u87 87),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u57 Z2950 57),Z6142,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4141 u86 86),Z7287,(R u4 Z345 4)⟩,⟨(R u96 Z1439 96),(R Z4815 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,(R Z5426 u91 91),Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z6380,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u45 Z619 45),Z4290,Z7483,(R u45 Z619 45)⟩,⟨Z1750,Z4974,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,Z6690,Z3539,Z3539⟩⟩,⟨⟨Z749,Z4502,Z749,Z749⟩,⟨Z1959,(R Z5141 u86 86),Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z5851,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3756,(R Z6852 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4024 u78 78),Z7122,(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R Z4750 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2224 108),(R Z5322 u91 91),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3001 57),(R Z6198 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,(R Z4181 u86 86),Z7349,Z436⟩,⟨Z1500,(R Z4850 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2417 45),(R Z5474 u91 91),(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3355,Z6442,Z3355,Z3355⟩⟩,⟨⟨Z659,(R Z4324 u91 91),Z7578,Z659⟩,⟨Z1815,Z5039,Z1815,Z1815⟩,⟨Z2613,Z5691,Z2613,Z2613⟩,⟨Z3589,Z6740,Z3589,Z3589⟩⟩,⟨⟨(R Z784 u32 32),Z4552,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1984,(R Z5180 u86 86),Z1984,Z1984⟩,⟨Z2806,Z5976,Z2806,Z2806⟩,⟨Z3801,Z6913,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4048 u78 78),Z7167,(R u65 Z206 65)⟩,⟨Z1308,(R (R Z4770 u78 78) u87 87),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5358,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u64 Z3070 64),Z6262,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z520,(R Z4218 u87 87),Z7405,Z520⟩,⟨Z1564,(R Z4888 u78 78),Z1564,Z1564⟩,⟨(R Z2448 u109 109),(R Z5508 u91 91),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3418,Z6542,Z3418,Z3418⟩⟩,⟨⟨Z678,(R Z4366 u91 91),(R Z7688 u95 95),Z678⟩,⟨(R u68 Z1860 68),(R (R Z5072 u86 86) u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u56 56),Z5724,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3645,Z6777,Z3645,Z3645⟩⟩,⟨⟨Z885,Z4653,Z885,Z885⟩,⟨Z2027,(R Z5206 u87 87),Z2027,Z2027⟩,⟨(R u120 (R u88 Z2901 88) 120),Z6036,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,⟨Z3860,(R Z6992 u95 95),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3894 u78 78),Z7058,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4692,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5249 u87 87),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2936 121),Z6102,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z301,Z4120,Z7225,Z301⟩,⟨Z1364,(R Z4798 u78 78),Z1364,Z1364⟩,⟨(R u45 Z2356 45),Z5407,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3209,Z6338,Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4258,(R Z7454 u95 95),(R u108 (R u68 Z587 68) 108)⟩,⟨(R u65 Z1698 65),Z4938,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z5566,Z2489,Z2489⟩,⟨Z3489,Z6614,Z3489,Z3489⟩⟩,⟨⟨Z724,Z4418,(R Z7773 u95 95),Z724⟩,⟨Z1935,(R Z5109 u86 86),Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z5810,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,Z6829,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3989 u78 78) u91 91),Z7093,Z88⟩,⟨(R Z1097 u24 24),Z4730,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 Z2180 106),(R Z5301 u87 87),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),Z6162,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4161 u86 86),(R Z7298 u95 95),(R u1 Z389 1)⟩,⟨(R Z1469 u61 61),(R Z4821 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u45 Z2405 45),(R Z5443 u91 91),(R u45 Z2405 45),(R u45 Z2405 45)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6406,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4296,(R Z7492 u95 95),(R Z646 u78 78)⟩,⟨Z1765,Z4993,Z1765,Z1765⟩,⟨Z2576,Z5656,Z2576,Z2576⟩,⟨Z3566,Z6713,Z3566,Z3566⟩⟩,⟨⟨(R Z755 u95 95),Z4508,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1966,(R Z5147 u86 86),Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z5860,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3780,Z6865,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4029 u78 78),(R Z7128 u95 95),(R u68 Z159 68)⟩,⟨(R u121 Z1268 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z5328,Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z6210,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4186 u86 86),(R Z7364 u95 95),(R Z462 u42 42)⟩,⟨Z1508,(R Z4856 u78 78),Z1508,Z1508⟩,⟨Z2421,(R Z5488 u91 91),Z2421,Z2421⟩,⟨Z3373,(R Z6498 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4341 u91 91),Z7584,Z663⟩,⟨(R u4 Z1822 4),Z5046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z5696,Z2639,Z2639⟩,⟨Z3595,Z6749,Z3595,Z3595⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z4604,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z2001,(R Z5185 u86 86),Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R Z5994 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3808,Z6928,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4058,(R Z7179 u95 95),(R u65 Z213 65)⟩,⟨Z1317,(R (R Z4777 u78 78) u87 87),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5364,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3098 108),Z6280,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4229 u87 87),Z7415,(R Z543 u91 91)⟩,⟨Z1568,(R Z4893 u78 78),Z1568,Z1568⟩,⟨Z2452,Z5526,Z2452,Z2452⟩,⟨Z3425,Z6554,Z3425,Z3425⟩⟩,⟨⟨Z708,Z4376,(R Z7699 u95 95),Z708⟩,⟨Z1871,(R Z5079 u86 86),Z1871,Z1871⟩,⟨(R u120 Z2698 120),Z5741,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3671,(R Z6784 u95 95),Z3671,Z3671⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4664,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2032,(R (R Z5211 u87 87) u91 91),Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z6044,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3873,Z7018,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,Z7065,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4702,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5259 u87 87),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z6114,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z322,(R Z4126 u86 86),Z7244,Z322⟩,⟨Z1398,(R (R Z4804 u78 78) u91 91),Z1398,Z1398⟩,⟨Z2363,Z5415,Z2363,Z2363⟩,⟨(R u64 Z3220 64),Z6358,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z599,Z4268,(R Z7459 u95 95),Z599⟩,⟨Z1718,(R Z4952 u91 91),Z1718,Z1718⟩,⟨(R u108 Z2498 108),Z5571,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3505,Z6638,Z3505,Z3505⟩⟩,⟨⟨Z733,Z4485,(R Z7791 u95 95),Z733⟩,⟨Z1946,(R Z5114 u86 86),Z1946,Z1946⟩,⟨(R u117 Z2741 117),Z5838,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3724,(R Z6839 u95 95),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3994 u78 78),Z7099,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u24 24),(R Z4737 u78 78),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2207,(R Z5310 u87 87),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z6176,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4165 u86 86),Z7307,(R u65 Z418 65)⟩,⟨(R Z1473 u61 61),(R Z4838 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2409,(R Z5451 u91 91),Z2409,Z2409⟩,⟨Z3331,Z6418,Z3331,Z3331⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4306,(R Z7513 u95 95),(R (R Z650 u78 78) u109 109)⟩,⟨Z1789,Z5001,Z1789,Z1789⟩,⟨Z2583,Z5673,Z2583,Z2583⟩,⟨Z3575,Z6725,Z3575,Z3575⟩⟩,⟨⟨Z762,Z4528,Z762,Z762⟩,⟨Z1971,(R Z5163 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2762 53),Z5868,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3786,Z6879,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4038 u78 78),(R Z7138 u95 95),(R u68 Z167 68)⟩,⟨(R u121 Z1280 121),(R (R Z4761 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5335,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u57 Z3015 57),Z6234,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4194 u87 87) u91 91),Z7373,(R u106 Z482 106)⟩,⟨Z1518,(R Z4871 u78 78),Z1518,Z1518⟩,⟨Z2434,(R Z5494 u91 91),Z2434,Z2434⟩,⟨Z3382,Z6508,Z3382,Z3382⟩⟩,⟨⟨Z667,(R Z4349 u91 91),(R Z7597 u95 95),Z667⟩,⟨(R u4 Z1834 4),(R (R Z5057 u86 86) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z5705,Z2661,Z2661⟩,⟨Z3613,Z6764,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z4613,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2008,(R Z5192 u86 86),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6013,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3833,(R Z6937 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z225,Z4068,Z7191,Z225⟩,⟨Z1331,(R (R Z4782 u78 78) u87 87),Z1331,Z1331⟩,⟨(R u45 Z2299 45),Z5383,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6294,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4236 u87 87),Z7421,(R u4 Z548 4)⟩,⟨Z1572,(R Z4901 u78 78),Z1572,Z1572⟩,⟨Z2458,Z5531,Z2458,Z2458⟩,⟨Z3441,(R Z6570 u95 95),Z3441,Z3441⟩⟩,⟨⟨Z712,Z4393,Z7719,Z712⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5086 u86 86),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 Z2709 120),Z5746,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3677,Z6791,Z3677,Z3677⟩⟩,⟨⟨Z917,Z4670,Z917,Z917⟩,⟨(R Z2054 u56 56),(R (R Z5219 u87 87) u91 91),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2921 57),Z6058,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3877,Z7039,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7045,(R u1 Z18 1)⟩,⟨Z942,Z4681,Z942,Z942⟩,⟨(R u120 Z2064 120),(R Z5226 u87 87),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6076,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z250,Z4101,Z7205,Z250⟩,⟨Z1339,(R Z4788 u78 78),Z1339,Z1339⟩,⟨(R (R u45 Z2319 45) u61 61),Z5397,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨(R u64 Z3174 64),(R Z6314 u95 95),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4246 u87 87),Z7442,(R u4 Z563 4)⟩,⟨(R u96 Z1644 96),(R Z4915 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2469,Z5541,Z2469,Z2469⟩,⟨Z3458,(R Z6588 u95 95),Z3458,Z3458⟩⟩,⟨⟨Z717,Z4402,(R Z7738 u95 95),Z717⟩,⟨(R u117 Z1913 117),(R (R Z5096 u86 86) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z5799,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z6798,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3978 u78 78) u86 86),Z7075,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),Z4721,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5282 u87 87),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2946,(R Z6134 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z335 4),(R Z4133 u86 86),Z7274,(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),(R (R Z4811 u78 78) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2388,(R Z5422 u91 91),Z2388,Z2388⟩,⟨(R (R Z3260 u95 95) u128 128),Z6370,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u45 Z609 45),Z4286,Z7470,(R u45 Z609 45)⟩,⟨Z1739,(R Z4964 u91 91),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3534,Z6662,Z3534,Z3534⟩⟩,⟨⟨Z742,Z4493,Z7837,Z742⟩,⟨Z1954,(R Z5135 u86 86),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z5845,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z6848 u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4008 u78 78),(R Z7119 u95 95),(R u4 Z144 4)⟩,⟨(R Z1154 u24 24),(R Z4746 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2220 108),(R Z5316 u91 91),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6190,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4177 u86 86),Z7330,(R u65 Z428 65)⟩,⟨(R Z1497 u95 95),(R Z4846 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u45 Z2414 45),(R Z5461 u91 91),(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3351,Z6434,Z3351,Z3351⟩⟩,⟨⟨Z656,(R Z4314 u91 91),(R Z7536 u95 95),Z656⟩,⟨Z1808,Z5028,Z1808,Z1808⟩,⟨Z2609,Z5687,Z2609,Z2609⟩,⟨Z3583,Z6737,Z3583,Z3583⟩⟩,⟨⟨(R Z781 u32 32),Z4545,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1976,(R Z5176 u86 86),Z1976,Z1976⟩,⟨(R u117 Z2784 117),Z5966,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3794,Z6902,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4044 u78 78),Z7145,(R u1 Z180 1)⟩,⟨Z1300,(R (R Z4767 u78 78) u86 86),Z1300,Z1300⟩,⟨(R u108 Z2274 108),Z5354,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3037 121),Z6256,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z515,(R Z4206 u87 87),Z7393,Z515⟩,⟨Z1533,(R Z4884 u78 78),Z1533,Z1533⟩,⟨Z2445,(R Z5502 u91 91),Z2445,Z2445⟩,⟨Z3413,(R Z6536 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z672,(R Z4361 u91 91),(R Z7603 u95 95),Z672⟩,⟨(R u68 Z1854 68),(R (R Z5067 u86 86) u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z5720,Z2668,Z2668⟩,⟨Z3641,Z6773,Z3641,Z3641⟩⟩,⟨⟨Z864,Z4649,Z864,Z864⟩,⟨Z2024,(R Z5199 u87 87),Z2024,Z2024⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6030,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z3841,Z6967,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,Z7053,(R u65 Z24 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z4688,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R Z2078 u72 72),(R Z5232 u87 87),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2933 121),Z6092,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),Z4114,Z7221,(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1349,(R Z4794 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2350 45),Z5402,(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨(R Z3206 u128 128),Z6326,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z4252 u87 87),Z7450,(R u108 (R u68 Z581 68) 108)⟩,⟨(R u1 Z1663 1),(R Z4923 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z5556,Z2484,Z2484⟩,⟨Z3471,(R Z6596 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z721,Z4413,Z7763,Z721⟩,⟨Z1929,(R Z5104 u86 86),Z1929,Z1929⟩,⟨(R u53 Z2732 53),Z5806,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,Z6812,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3986 u78 78),Z7082,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5296 u87 87),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u57 Z2951 57),Z6146,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4144 u86 86),Z7294,(R u4 Z347 4)⟩,⟨(R (R Z1444 u84 84) u91 91),(R Z4817 u78 78),(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨(R u45 Z2402 45),(R Z5428 u91 91),(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨(R u64 Z3267 64),Z6386,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z620,Z4292,Z7484,Z620⟩,⟨(R u106 Z1752 106),Z4976,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5585,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z6694,Z3540,Z3540⟩⟩,⟨⟨(R Z752 u95 95),Z4504,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1961,(R Z5142 u86 86),Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z5852,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z6853 u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4025 u78 78),Z7124,(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4751 u78 78) u86 86) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2225 108),(R Z5324 u91 91),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3002 57),(R Z6200 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R Z4182 u86 86),(R Z7353 u95 95),Z440⟩,⟨Z1505,(R Z4852 u78 78),Z1505,Z1505⟩,⟨Z2418,(R Z5476 u91 91),Z2418,Z2418⟩,⟨Z3357,Z6494,Z3357,Z3357⟩⟩,⟨⟨Z660,(R Z4328 u91 91),(R Z7579 u95 95),Z660⟩,⟨Z1816,Z5040,Z1816,Z1816⟩,⟨Z2623,Z5692,Z2623,Z2623⟩,⟨Z3591,Z6742,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z790 96),Z4596,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1986,(R Z5181 u86 86),Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z5978,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3803,Z6914,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4052 u86 86),Z7173,(R u65 Z207 65)⟩,⟨Z1310,(R (R Z4772 u78 78) u87 87),Z1310,Z1310⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5360,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3076 u44 44),Z6266,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z526,(R Z4220 u87 87),Z7407,Z526⟩,⟨Z1565,(R Z4889 u78 78),Z1565,Z1565⟩,⟨(R Z2449 u109 109),Z5521,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3420,Z6544,Z3420,Z3420⟩⟩,⟨⟨Z705,(R Z4368 u91 91),Z7693,Z705⟩,⟨(R u108 (R u68 Z1862 68) 108),(R (R Z5073 u86 86) u91 91),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u120 Z2693 120),Z5735,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3647,Z6780,Z3647,Z3647⟩⟩,⟨⟨Z887,Z4654,Z887,Z887⟩,⟨Z2028,(R Z5207 u87 87),Z2028,Z2028⟩,⟨(R u120 (R u88 Z2904 88) 120),Z6038,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,⟨Z3861,Z6997,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3902 u86 86),(R Z7059 u95 95),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4697,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5251 u87 87),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2937 121),Z6106,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z303,(R (R Z4122 u86 86) u87 87),Z7238,Z303⟩,⟨Z1365,(R (R Z4799 u78 78) u91 91),Z1365,Z1365⟩,⟨(R u45 Z2357 45),Z5409,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨Z3211,Z6340,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),Z4260,(R Z7455 u95 95),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),Z4945,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),Z5567,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3495,Z6618,Z3495,Z3495⟩⟩,⟨⟨Z725,Z4420,(R Z7779 u95 95),Z725⟩,⟨Z1937,(R Z5110 u86 86),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z5814,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R Z6830 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3990 u78 78) u91 91),Z7096,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u24 24),Z4732,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2187 106),(R Z5302 u87 87),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2974 121),Z6170,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u86 86),Z7301,(R u1 Z392 1)⟩,⟨(R Z1470 u61 61),(R Z4823 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2406,(R Z5445 u91 91),Z2406,Z2406⟩,⟨Z3319,Z6412,Z3319,Z3319⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4302,Z7498,(R (R Z647 u78 78) u109 109)⟩,⟨Z1782,Z4995,Z1782,Z1782⟩,⟨Z2580,Z5660,Z2580,Z2580⟩,⟨Z3568,Z6716,Z3568,Z3568⟩⟩,⟨⟨(R Z756 u95 95),Z4509,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1968,(R Z5158 u86 86),Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z5862,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3782,Z6870,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4030 u78 78),Z7133,(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),(R (R Z4756 u78 78) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5329,Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z6218,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4188 u86 86),(R Z7366 u95 95),(R Z464 u42 42)⟩,⟨Z1509,(R Z4857 u78 78),Z1509,Z1509⟩,⟨Z2426,(R Z5491 u91 91),Z2426,Z2426⟩,⟨Z3375,(R Z6500 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z664,(R Z4342 u91 91),Z7586,Z664⟩,⟨(R u4 Z1825 4),Z5054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z5697,Z2647,Z2647⟩,⟨Z3596,Z6751,Z3596,Z3596⟩⟩,⟨⟨Z811,Z4609,Z811,Z811⟩,⟨Z2003,(R Z5186 u86 86),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z5998,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,Z6929,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4062 u91 91),Z7182,(R u65 Z214 65)⟩,⟨Z1320,(R (R Z4778 u78 78) u87 87),Z1320,Z1320⟩,⟨(R u108 Z2285 108),Z5370,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3100 u128 128),Z6282,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4230 u87 87),Z7416,(R Z544 u91 91)⟩,⟨Z1569,(R Z4895 u78 78),Z1569,Z1569⟩,⟨(R Z2453 u109 109),Z5527,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3427,Z6556,Z3427,Z3427⟩⟩,⟨⟨Z709,Z4380,(R Z7701 u95 95),Z709⟩,⟨(R u53 Z1874 53),(R Z5081 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2703 120),Z5742,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3672,Z6787,Z3672,Z3672⟩⟩,⟨⟨(R Z914 u84 84),Z4665,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2051 u56 56),(R (R Z5213 u87 87) u91 91),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2917 57),Z6046,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3874,Z7023,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,Z7069,(R u65 Z32 65)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5265 u87 87),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u121 Z2942 121),Z6118,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z4127 u86 86),(R Z7248 u95 95),(R (R Z328 u72 72) u87 87)⟩,⟨(R Z1415 u32 32),(R (R Z4806 u78 78) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2364,Z5416,Z2364,Z2364⟩,⟨(R u64 Z3221 64),Z6362,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z602,Z4272,Z7461,Z602⟩,⟨Z1724,(R Z4954 u91 91),Z1724,Z1724⟩,⟨(R Z2504 u128 128),Z5572,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3527,Z6640,Z3527,Z3527⟩⟩,⟨⟨Z735,Z4486,(R Z7792 u95 95),Z735⟩,⟨Z1948,(R Z5127 u86 86),Z1948,Z1948⟩,⟨(R u117 Z2742 117),Z5840,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,Z6842,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u78 78),Z7101,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1140,(R Z4739 u78 78),Z1140,Z1140⟩,⟨(R Z2210 u44 44),(R Z5311 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6178,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4166 u86 86),Z7316,(R u65 Z421 65)⟩,⟨Z1479,(R Z4840 u78 78),Z1479,Z1479⟩,⟨Z2410,(R Z5452 u91 91),Z2410,Z2410⟩,⟨Z3335,Z6422,Z3335,Z3335⟩⟩,⟨⟨(R Z651 u109 109),Z4308,Z7518,(R Z651 u109 109)⟩,⟨Z1796,Z5003,Z1796,Z1796⟩,⟨Z2585,Z5675,Z2585,Z2585⟩,⟨Z3577,Z6727,Z3577,Z3577⟩⟩,⟨⟨Z771,Z4533,Z771,Z771⟩,⟨Z1972,(R Z5164 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z5872,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3787,Z6886,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4040 u78 78),(R Z7139 u95 95),(R u68 Z172 68)⟩,⟨(R Z1282 u91 91),(R (R Z4762 u78 78) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5337,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u121 Z3026 121),Z6236,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4196 u87 87) u91 91),Z7379,(R Z487 u78 78)⟩,⟨Z1519,(R Z4873 u78 78),Z1519,Z1519⟩,⟨Z2435,(R Z5497 u91 91),Z2435,Z2435⟩,⟨Z3384,Z6510,Z3384,Z3384⟩⟩,⟨⟨Z668,(R Z4350 u91 91),(R Z7598 u95 95),Z668⟩,⟨(R u4 Z1837 4),(R (R (R Z5058 u86 86) u87 87) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z5706,Z2662,Z2662⟩,⟨Z3620,Z6766,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2010,(R (R Z5193 u87 87) u91 91),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6014,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3835,Z6940,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z228,Z4076,(R Z7193 u95 95),Z228⟩,⟨Z1335,(R (R Z4783 u78 78) u87 87),Z1335,Z1335⟩,⟨(R u45 Z2300 45),Z5385,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,Z6298,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),(R Z4241 u87 87),(R Z7435 u95 95),(R u4 Z551 4)⟩,⟨Z1573,(R Z4902 u78 78),Z1573,Z1573⟩,⟨(R u64 Z2462 64),Z5533,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3451,(R Z6574 u95 95),Z3451,Z3451⟩⟩,⟨⟨Z713,Z4394,Z7728,Z713⟩,⟨(R u117 Z1900 117),(R Z5087 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2716 u84 84),Z5750,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3679,Z6793,Z3679,Z3679⟩⟩,⟨⟨Z935,Z4672,Z935,Z935⟩,⟨(R Z2055 u56 56),(R (R Z5220 u87 87) u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2922 57),Z6060,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3878,Z7040,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31801 ok31801)
