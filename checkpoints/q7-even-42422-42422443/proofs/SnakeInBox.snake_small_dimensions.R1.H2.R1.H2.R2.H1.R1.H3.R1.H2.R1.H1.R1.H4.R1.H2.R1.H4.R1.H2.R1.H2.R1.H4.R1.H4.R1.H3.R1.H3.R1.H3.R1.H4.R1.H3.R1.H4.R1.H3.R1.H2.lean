import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s22552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116988374160179246) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 9150611976940543574062) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 999883789201817614) (lf 14698569875) (lf 14698569875)) (lf 7986798647)) (node (node (lf 11476770955) (lf 1035940071326973957) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 9298276008120105762874) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388745191374922) (lf 7231871356900223533078) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3162383)) (node (node (lf 5838921751) (lf 918828887084204060) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 1022425976996937748) (lf 33539064504349) (lf 33539064504349)) (node (lf 8707908163813707907236) (lf 7305658340891777351716) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260753)) (node (node (lf 11476967587) (lf 1135043453861691420) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 6051207673089068548108) (lf 5973286981) (lf 5973286981)) (lf 1941677) (lf 94566925828124))) (node (node (node (lf 1335443) (lf 1116991672695062580) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 9371864822732938641460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269854691476) (lf 8191029990041315360788) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8120901689)) (node (node (lf 7527046280383705464964) (lf 1117010364258517078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 87971265642528) (lf 16980353243) (lf 16980353243)) (lf 3211553)) (node (node (lf 3825475609) (lf 1135002771930857500) (lf 3825475609) (lf 3825475609)) (node (lf 1532087) (lf 124809334964316) (lf 1532087) (lf 1532087)) (node (lf 1908841) (lf 6936804530807277813808) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 1368103) (lf 6863008545114027376684) (lf 1368103) (lf 1368103)) (node (lf 1794251) (lf 6493974566855176880140) (lf 1794251) (lf 1794251)) (lf 958563) (lf 126452763508764))) (node (node (node (lf 581639) (lf 1026920779659116598) (lf 581639) (lf 581639)) (node (lf 26941189365777) (lf 7896125297933001785398) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415303) (lf 6493992585651732906004) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 3288604689) (lf 1144034161046044762) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 9372081016405773746266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2089183) (lf 1044931880908816432) (lf 2089183) (lf 2089183)) (lf 3326257)) (node (node (lf 102264984453258) (lf 1026920777309929500) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685025441) (lf 124805710479398) (lf 12685025441) (lf 12685025441)) (node (lf 9150634525732254580904) (lf 8560136028093227171896) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3285391)) (node (node (lf 3288670247) (lf 9298077842039919706156) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 6936768482219049484300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023651) (lf 918828891043889196))) (node (node (node (lf 1384583) (lf 1035930177802911802) (lf 1384583) (lf 1384583)) (node (lf 3959873587) (lf 9298077849736501100602) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 828747003898298390) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140204511772894)) (node (node (lf 14161191059) (lf 1135033558861054054) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 1022438071088152588) (lf 16711622825) (lf 16711622825)) (node (lf 1876195) (lf 999917874867585112) (lf 1876195) (lf 1876195)) (lf 3473723)) (node (node (lf 10478164998020239958028) (lf 1144026463994478620) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15369576645) (lf 124809065988176) (lf 15369576645) (lf 15369576645)) (lf 1859787) (lf 3473789)) (node (node (lf 12416589993) (lf 9298276000423524368428) (lf 12416589993) (lf 12416589993)) (node (lf 13557612686) (lf 5534689832924518449166) (lf 13557612686) (lf 13557612686)) (lf 16712114405) (lf 1144008872412823596)))) (node (node (node (node (lf 286739) (lf 1144009971790233646) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 7896026217641687826484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832787605) (lf 720654011073822734) (lf 14832787605) (lf 14832787605)) (lf 16712130775)) (node (node (lf 13624270987) (lf 1117004866700378188) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 9298122895628379537484) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 8191147084731138834454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 963853893275631750) (lf 1116987273641295900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1022405086409916438) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273252903) (lf 8191147092427720228900) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 55528894341157) (lf 6715398563727063498796) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 720660612170121228) (lf 7047159881) (lf 7047159881)) (lf 16980484301) (lf 98959536390151))) (node (node (node (lf 1089541) (lf 1144013270325116980) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8412697181293080428596) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 846761402273595412) (lf 1761367) (lf 1761367)) (lf 136905775456441)) (node (node (lf 3154255887) (lf 1144031962022789206) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968597014) (lf 9298185951520720978006) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2072797) (lf 1044923084815794208) (lf 2072797) (lf 2072797)) (lf 3260709)) (node (node (lf 10805780631) (lf 918833285130780700) (lf 10805780631) (lf 10805780631)) (node (lf 2089143) (lf 1022408385615937568) (lf 2089143) (lf 2089143)) (node (lf 136904835916005) (lf 846773492338098224) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)) (node (node (lf 88859811120682653817520134) (lf 9150404810258172526636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 8117288045344570212364) (lf 1679437) (lf 1679437)) (lf 974931) (lf 136348502523932))) (node (node (node (lf 1630343) (lf 1116992772206690358) (lf 1630343) (lf 1630343)) (node (lf 1369121227708629008) (lf 8486466144289054965814) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976533143) (lf 7231871355800711905300) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 10805715087) (lf 1117018059967332357) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 9372063007504822370404) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967087321) (lf 990893083426783288) (lf 14967087321) (lf 14967087321)) (lf 3522869)) (node (node (lf 981886983751221386) (lf 918836583665713180) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 124806381568048) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 8191345264005464424508) (lf 892971) (lf 892971)) (lf 3424627)) (node (node (lf 3825541157) (lf 9150548925446248644652) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 8191147079233580695564) (lf 130305886822541) (lf 130305886822541)) (lf 2056371) (lf 1026915279751708677))) (node (node (node (lf 1384581) (lf 1116994971229945914) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 9298122885732774887482) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 84672462323734) (lf 16711885015) (lf 16711885015)) (lf 3416479)) (node (node (lf 12013756563) (lf 1135043454465704056) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 1022405085873045518) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1876069) (lf 6125057710773940551712) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 6375612431) (lf 1117010363385823260) (lf 6375612431) (lf 6375612431)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (lf 1663147) (lf 3383707)) (node (node (lf 3154485291) (lf 9297969756748374245422) (lf 3154485291) (lf 3154485291)) (node (lf 184723389874192) (lf 693636815516778510) (lf 184723389874192) (lf 184723389874192)) (lf 2007269) (lf 918829986595848197)))) (node (node (node (node (lf 1335429) (lf 837768495663366196) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 8486340042399976734772) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443449541) (lf 792711605111881742) (lf 16443449541) (lf 16443449541)) (lf 17114783927)) (node (node (lf 1155085) (lf 1135019265344110668) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9150566957436944203852) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956382669815962) (lf 999881586957221910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 1253401) (lf 819750793317302300) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 1022435872735952918) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805324288199) (lf 846766895268331556) (lf 135805324288199) (lf 135805324288199)) (lf 3293529)) (node (node (lf 125906229436579) (lf 9297942734051098345516) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 828747003227209740) (lf 14564270277) (lf 14564270277)) (lf 8523735087) (lf 102263507337244))) (node (node (node (lf 565253) (lf 918834388467810358) (lf 565253) (lf 565253)) (node (lf 11142328842320922066958) (lf 9150611980239078457396) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232641372183) (lf 999883789604470804) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933496)) (node (node (lf 1187857) (lf 1035947767908483077) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 9372062999808240975958) (lf 12416639143) (lf 12416639143)) (node (lf 6376087639) (lf 999889287565262884) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 12416393365) (lf 1035926877187244060) (lf 12416393365) (lf 12416393365)) (node (lf 1548473) (lf 1022435873407041568) (lf 1548473) (lf 1548473)) (node (lf 136904835915977) (lf 8560136023695180660784) (lf 136904835915977) (lf 136904835915977)) (lf 3408231)) (node (node (lf 127005875298467) (lf 8486340038001930223660) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458688525) (lf 6936714439023520940044) (lf 51132458688525) (lf 51132458688525)) (lf 679987) (lf 139647037456412))) (node (node (node (lf 598033) (lf 1144014369836744758) (lf 598033) (lf 598033)) (node (lf 11879702673) (lf 9298140897932261146678) (lf 11879702673) (lf 11879702673)) (node (lf 9076770979996205891734) (lf 6936804515414115024916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054703836)) (node (node (lf 11879587985) (lf 1135032459483644004) (lf 11879587985) (lf 11879587985)) (node (lf 12416639157) (lf 1022395190134030348) (lf 12416639157) (lf 12416639157)) (node (lf 14899970264) (lf 972880883940524092) (lf 14899970264) (lf 14899970264)) (lf 3473719)) (node (node (lf 33537319477261) (lf 1116994970222805020) (lf 33537319477261) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 124806918438968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811083) (lf 3424633)) (node (node (lf 7046897705) (lf 9150566939844758159404) (lf 7046897705) (lf 7046897705)) (node (lf 1062962225558880396) (lf 8117414146134136815628) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9224480056518695862450) (lf 1035922481221517356))) (node (node (node (lf 1646737) (lf 1144016568994218042) (lf 1646737) (lf 1646737)) (node (lf 12550824083) (lf 9298140900131284402234) (lf 12550824083) (lf 12550824083)) (node (lf 1777817) (lf 6051252714582900473878) (lf 1777817) (lf 1777817)) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 1144050653854679160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414197357163462698) (lf 124804099866638) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 107598382910851810972958756) (lf 8191147090228696973344) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342661)) (node (node (lf 1318945) (lf 1117012562409111580) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 693635715870916620) (lf 15503909063) (lf 15503909063)) (lf 7315693645) (lf 3506559)) (node (node (lf 11611234467) (lf 8043699246124900122670) (lf 11611234467) (lf 11611234467)) (node (lf 1761491) (lf 8191029986742780477454) (lf 1761491) (lf 1761491)) (lf 8523817079) (lf 981880385204600878)))) (node (node (node (node (lf 1335431) (lf 1026919677798285317) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 8043699249423435006004) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832672917) (lf 6051207677487115059220) (lf 14832672917) (lf 14832672917)) (lf 9372063017957162926262)) (node (node (lf 81000833945388945089052676) (lf 1026938369496236037) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857885867424759956) (lf 9371972922318135263308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605853) (lf 792721505682587680) (lf 68725718605853) (lf 68725718605853)) (lf 3490077)) (node (node (lf 5972893719) (lf 981880382318559260) (lf 5972893719) (lf 5972893719)) (node (lf 103916399665325) (lf 137999447965728) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108013067185963206) (lf 8191147093527231856678) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3440987)) (node (node (lf 8412490009117514285188) (lf 8412526040109193527340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 972862191303327756) (lf 6107537483) (lf 6107537483)) (lf 15839592624) (lf 117656804573212))) (node (node (node (lf 1613957) (lf 981884783251111990) (lf 1613957) (lf 1613957)) (node (lf 11879702671) (lf 9372062981116543303732) (lf 11879702671) (lf 11879702671)) (node (lf 103367511432038389123694614) (lf 7969714097152671875092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1024123)) (node (node (lf 5435957263) (lf 1135026961187028997) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669463) (lf 9371972930014716657754) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827035) (lf 828759098794639408) (lf 1827035) (lf 1827035)) (lf 3457327)) (node (node (lf 14564139161) (lf 837769590141796380) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 1022420480512458788) (lf 1515681) (lf 1515681)) (node (lf 15638241449) (lf 999895880608383024) (lf 15638241449) (lf 15638241449)) (lf 3391851)) (node (node (lf 8486322024707362447494) (lf 7896125292435443646508) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 51132458639373) (lf 8191093036038052151308) (lf 51132458639373) (lf 51132458639373)) (lf 2007267) (lf 819749699241558060))) (node (node (node (lf 79791760605869320014184452) (lf 963872583899070522) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450129) (lf 9372080996614564446262) (lf 1450129) (lf 1450129)) (node (lf 1549304248486510664) (lf 8560172037099036901396) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 2089087)) (node (node (lf 3422724115) (lf 1117019159478976517) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1022407284762116108) (lf 16711622839) (lf 16711622839)) (node (lf 14899937440) (lf 990900780008177734) (lf 14899937440) (lf 14899937440)) (lf 3309881)) (node (node (lf 51129237020685) (lf 1026932871938015260) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512800755716) (lf 124807723745348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1941731) (lf 3375485)) (node (node (lf 15637749927) (lf 9150611975841031946284) (lf 15637749927) (lf 15637749927)) (node (lf 13624729743) (lf 7969885229540465754124) (lf 13624729743) (lf 13624729743)) (lf 8121131061) (lf 1116987274648551468))) (node (node (node (lf 1138699) (lf 981896874993221637) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 9298185936127558189114) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 6125057705276382412822) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 12147925139) (lf 783720896249823260) (lf 12147925139) (lf 12147925139)) (node (lf 12550758555) (lf 1022408384810631188) (lf 12550758555) (lf 12550758555)) (node (lf 134705812644005) (lf 7305793446681575456800) (lf 134705812644005) (lf 134705812644005)) (lf 3457357)) (node (node (lf 1319065) (lf 1135032458745249820) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 6936642381429482881036) (lf 5436416071) (lf 5436416071)) (lf 7315497005) (lf 100064484048903)) (node (node (lf 1417261) (lf 8486484154289517969454) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 846761401870942222) (lf 14698602707) (lf 14698602707)) (lf 8523800679) (lf 1026916381612605486))))) (node (node (node (node (node (lf 155655) (lf 1135002771930857477) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 9298185929530488422446) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832836819) (lf 1044919785475604494) (lf 14832836819) (lf 14832836819)) (lf 7986667575)) (node (node (lf 13624254603) (lf 1035940073407561804) (lf 13624254603) (lf 13624254603)) (node (lf 93091568007182266614972436) (lf 9372080998813587701818) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696389844703002698) (lf 747680006884605974) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178773)) (node (node (lf 84023517546404981246148614) (lf 963864884028997660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 124804502519828) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003056068993060733092) (lf 747687703466000420) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293521)) (node (node (lf 11476983971) (lf 1144050653250650140) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 6124994649384040972300) (lf 7047028805) (lf 7047028805)) (lf 16980484325) (lf 95666437472284))) (node (node (node (lf 1597587) (lf 1135006070465789957) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 8412679166894570913844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070428668052) (lf 720660612706992148) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 66527500640313)) (node (node (lf 918828891447050372) (lf 1135024762163740677) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 9298140915524447191126) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 972865490777735200) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 5972959257) (lf 1144009971319816220) (lf 5972959257) (lf 5972959257)) (node (lf 1532079) (lf 138003474497628) (lf 1532079) (lf 1532079)) (node (lf 66527500755045) (lf 8191183127821809025072) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 56628003282983) (lf 7527091331768779194412) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663115) (lf 6789122472035066576908) (lf 1663115) (lf 1663115)) (lf 958547) (lf 126452897726492))) (node (node (node (lf 1171591) (lf 1035927978779656246) (lf 1171591) (lf 1171591)) (node (lf 11215841098488869093392) (lf 8043699250522946633782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 6936714443421567451156) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 5436088337) (lf 1144034160575987719) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 9298194966416557129828) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 846777895350665272) (lf 14967070935) (lf 14967070935)) (lf 3375413)) (node (node (lf 119857170497674) (lf 1116992771199516700) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416589985) (lf 1022420481317765168) (lf 12416589985) (lf 12416589985)) (node (lf 909421) (lf 8191345261806441168952) (lf 909421) (lf 909421)) (lf 3482023)) (node (node (lf 3825541159) (lf 9371864818334892130348) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 7231916387398939181068) (lf 112713566560397) (lf 112713566560397)) (lf 2023635) (lf 963864887183458348))) (node (node (node (lf 1646727) (lf 1035930177937129530) (lf 1646727) (lf 1646727)) (node (lf 12282405043) (lf 9371864826031473524794) (lf 12282405043) (lf 12282405043)) (node (lf 1549304248486395928) (lf 846761402407813142) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 8523849849)) (node (node (lf 10403111059) (lf 1135033558995271782) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1022398488803180558) (lf 16711622809) (lf 16711622809)) (node (lf 1892579) (lf 1044953871141371992) (lf 1892579) (lf 1892579)) (lf 3506491)) (node (node (lf 10478164998020038557708) (lf 981902372551442460) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15369609413) (lf 127558583386192) (lf 15369609413) (lf 15369609413)) (lf 1859755) (lf 3506557)) (node (node (lf 15637815465) (lf 9372080991117006307372) (lf 15637815465) (lf 15637815465)) (node (lf 14899822734) (lf 693635716005134350) (lf 14899822734) (lf 14899822734)) (lf 2040053) (lf 810743599364210734)))) (node (node (node (node (lf 548899) (lf 1144009971924451374) (lf 548899) (lf 548899)) (node (lf 90673421238057828838834188) (lf 8043600170231632674868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832836805) (lf 6125057700878335901710) (lf 14832836805) (lf 14832836805)) (lf 16712130743)) (node (node (lf 11476885643) (lf 1117004866834595916) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 9371909871923351961676) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029675162) (lf 8191201127926667378710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293461)) (node (node (lf 7896026202252887867526) (lf 1135001672419213340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661785629) (lf 1022407285433204758) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563847118798918) (lf 6936804524210208047140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211609)) (node (node (lf 88253503491431971867082756) (lf 7527055302971760164908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 738675010679635980) (lf 13490512069) (lf 13490512069)) (lf 15906480301) (lf 98965106622492))) (node (node (node (lf 106501) (lf 1144013270459334708) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 9150566944242804670516) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775720983) (lf 84672328106004) (lf 52232775720983) (lf 52232775720983)) (lf 136905641238713)) (node (node (lf 9961448974183116652550) (lf 1026940568519524357) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437512780695877238806) (lf 9150621006130030886998) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980353229) (lf 828752501724872740) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 12416393367) (lf 963869282075574300) (lf 12416393367) (lf 12416393367)) (node (lf 2089135) (lf 1022413883174158368) (lf 2089135) (lf 2089135)) (node (lf 16712016103) (lf 7969840213335401267248) (lf 16712016103) (lf 16712016103)) (lf 3506533)) (node (node (lf 88859811120685952419553286) (lf 9297978762848117375020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 8191075021639542636556) (lf 44535388921925) (lf 44535388921925)) (lf 974899) (lf 138547391594524))) (node (node (node (lf 335877) (lf 1135007169977434117) (lf 335877) (lf 335877)) (node (lf 11879702701) (lf 9150548930943806783542) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 6789194534027151147028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566525)) (node (node (lf 11879456911) (lf 1117018060839911524) (lf 11879456911) (lf 11879456911)) (node (lf 94300641405253634983526424) (lf 9372081021903331885156) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967087265) (lf 999900282681540664) (lf 14967087265) (lf 14967087265)) (lf 3359031)) (node (node (lf 18143888187405) (lf 963872580610506780) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1130525564072607792) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 999906875724660804) (lf 909411) (lf 909411)) (lf 3473779)) (node (node (lf 7046766629) (lf 9298122878036193493036) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 6936804511016068513804) (lf 130306960629901) (lf 130306960629901)) (lf 1859795) (lf 1026915281966759980))) (node (node (node (lf 1646725) (lf 1135009369605242938) (lf 1646725) (lf 1646725)) (node (lf 12550856883) (lf 9371909862027747311674) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 972862191974416406) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 14161240211) (lf 1135043454599921784) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357230645298) (lf 1022407284896333838) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 57731139018789) (lf 6936714450018637217824) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 6375530511) (lf 1135024762163740700) (lf 6375530511) (lf 6375530511)) (node (lf 12027664485213765386246) (lf 6124958620587021942796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1126029664382959786) (lf 3408255)) (node (node (lf 3959791659) (lf 9297978763947629002798) (lf 3959791659) (lf 3959791659)) (node (lf 1513254010118275088) (lf 6051207674188580175886) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16443547829) (lf 918829990421299246)))) (node (node (node (node (lf 1597573) (lf 918833288956182580) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 9150422829054728552500) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237461) (lf 8191201123528620867598) (lf 14564237461) (lf 14564237461)) (lf 16577781975)) (node (node (lf 24740957921293) (lf 1144026463994478597) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 9298140910026889052236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 8191345243114743496726) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 1677910037) (lf 837765192095219740) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1022439171270885398) (lf 12685107381) (lf 12685107381)) (node (lf 135805324288167) (lf 8117414159328276348964) (lf 135805324288167) (lf 135805324288167)) (lf 3342681)) (node (node (lf 125905692598437) (lf 6862999537914772619308) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 846761401736724492) (lf 15638012101) (lf 15638012101)) (lf 15906709681) (lf 112159112134684))) (node (node (node (lf 1155205) (lf 918834388602028086) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 9371972909123995729972) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 1044919785878257684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521802424)) (node (node (lf 1140973581) (lf 1117012562409111557) (lf 1140973581) (lf 1140973581)) (node (lf 12416639127) (lf 9372081014206750490710) (lf 12416639127) (lf 12416639127)) (node (lf 8523604059) (lf 990883187822133286) (lf 8523604059) (lf 8523604059)) (lf 3522861)) (node (node (lf 14563877013) (lf 1116991671687872540) (lf 14563877013) (lf 14563877013)) (node (lf 1548465) (lf 1022408385884373028) (lf 1548465) (lf 1548465)) (node (lf 136904835915945) (lf 882802289357127728) (lf 136904835915945) (lf 136904835915945)) (lf 3424615)) (node (node (lf 6715398561535624495238) (lf 9150422824656682041388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140421) (lf 7231862344203410636812) (lf 51132727140421) (lf 51132727140421)) (lf 111830139851395718072385586) (lf 783720902088310828))) (node (node (node (lf 335897) (lf 1144014369970962486) (lf 335897) (lf 335897)) (node (lf 1450157) (lf 9371927874227233570870) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061472918) (lf 8117396136133673811988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054703804)) (node (node (lf 792721505079378060) (lf 1144039658134208517) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 136901614297269) (lf 1022398488668962828) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060556402848) (lf 990895282450038844) (lf 122060556402848) (lf 122060556402848)) (lf 3178809)) (node (node (lf 51129505521677) (lf 1135009369000722460) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 1022424880169648188) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3449251)) (node (node (lf 11342766245) (lf 9298140892434703007788) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464460) (lf 8191201122429109239820) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007157) (lf 1035922481355735084))) (node (node (node (lf 1646745) (lf 963882476215304197) (lf 1646745) (lf 1646745)) (node (lf 6863008549520194945170) (lf 9371927876426256826426) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711884953) (lf 6789122477532624715798) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 10182728842672787832836) (lf 1144052852273938437) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107379) (lf 1022399588717477908) (lf 12685107379) (lf 12685107379)) (node (lf 107598678076771388835266596) (lf 6936804522011184791584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 2214830105) (lf 1135026961187029020) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 5903624713299868942348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315693613) (lf 3539327)) (node (node (lf 12550774955) (lf 9298077843139431333934) (lf 12550774955) (lf 12550774955)) (node (lf 1794259) (lf 720660612304338958) (lf 1794259) (lf 1794259)) (lf 8121147495) (lf 981880385338818606)))) (node (node (node (node (lf 1204363) (lf 1026919680013271092) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 8412634130898297126964) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482261) (lf 6789077440436839301140) (lf 16443482261) (lf 16443482261)) (lf 2039929)) (node (node (lf 81000834017446539126980612) (lf 1026938371710943318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 9298194953222417596492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718491165) (lf 828750302701617184) (lf 68725718491165) (lf 68725718491165)) (lf 3522845)) (node (node (lf 2214797333) (lf 1026916379263352860) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 124807187480636) (lf 12685058221) (lf 12685058221)) (node (lf 1108013067185963174) (lf 6936804525309719674918) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3473755)) (node (node (lf 8412526037914533249156) (lf 9150395803058917769260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679563) (lf 990876589812842508) (lf 1679563) (lf 1679563)) (lf 1933488) (lf 119855693643804))) (node (node (node (lf 122887) (lf 981884783385329718) (lf 122887) (lf 122887)) (node (lf 11745419407) (lf 9372080995515052818484) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 8117288049742616723476) (lf 119311441748119) (lf 119311441748119)) (lf 1040507)) (node (node (lf 2214731789) (lf 1135026961791287386) (lf 2214731789) (lf 2214731789)) (node (lf 12282388631) (lf 9298194960918998990938) (lf 12282388631) (lf 12282388631)) (node (lf 17114587355) (lf 846773497304154160) (lf 17114587355) (lf 17114587355)) (lf 3211569)) (node (node (lf 7969822190145161576596) (lf 918834384642424860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450145) (lf 1022424878559035428) (lf 1450145) (lf 1450145)) (node (lf 136904835899593) (lf 8191327243009885143088) (lf 136904835899593) (lf 136904835899593)) (lf 3457387)) (node (node (lf 8486322024707295297670) (lf 8043699245025388494892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344237589254090412032012) (lf 6936723446222775697420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007251) (lf 837764097616855084))) (node (node (node (lf 1106053) (lf 981886982408585274) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 7896125300132025040954) (lf 1466419) (lf 1466419)) (node (lf 1549287205854838808) (lf 720660612841209878) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 8523735135)) (node (node (lf 10134659219) (lf 1117019160351539302) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 1022418279878557708) (lf 12416622761) (lf 12416622761)) (node (lf 14765719712) (lf 120956614574160) (lf 14765719712) (lf 14765719712)) (lf 3359035)) (node (node (lf 51131384569877) (lf 1035940071326973980) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758931139) (lf 1022435875822960708) (lf 13758931139) (lf 13758931139)) (lf 2056429) (lf 3391869)) (node (node (lf 11879653541) (lf 9298185928430976794668) (lf 11879653541) (lf 11879653541)) (node (lf 14966939791) (lf 972854491232206860) (lf 14966939791) (lf 14966939791)) (lf 8389566565) (lf 1135001673023848492))) (node (node (node (lf 1006739467) (lf 1026932871938015237) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 9150620990736868098106) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 6493992586751244533782) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326217)) (node (node (lf 12147957909) (lf 810742494416699420) (lf 12147957909) (lf 12147957909)) (node (lf 9224218816401005428890) (lf 1022418280415428628) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 882793493264105504) (lf 128108474179749) (lf 128108474179749)) (lf 3490125)) (node (node (lf 1319057) (lf 1144039658134208540) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 8117234002149041668108) (lf 5973286983) (lf 5973286983)) (lf 1941733) (lf 112159246352389)) (node (node (lf 24741897609229) (lf 9150566940944269787182) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 882790198889971726) (lf 14430134467) (lf 14430134467)) (lf 8523800663) (lf 1035923580733145134))))) (node (node (node (node (node (lf 155659) (lf 1135002772535476270) (lf 155659) (lf 155659)) (node (lf 90671650296583557193433100) (lf 9298194936729743179822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564352149) (lf 6493974567954688507918) (lf 14564352149) (lf 14564352149)) (lf 17114800375)) (node (node (lf 10403045515) (lf 1035940073541779532) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 8486466156383682871372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610379350171) (lf 8191102048734865047574) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 118209782145171) (lf 981879282806915100) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064438813) (lf 1022438071625023508) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074083391570215076) (lf 6789194542823244169252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673)) (node (node (lf 1351717) (lf 1144052852273938460) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 6936651388628737638412) (lf 5973352521) (lf 5973352521)) (lf 15906676941) (lf 95666571690012))) (node (node (node (lf 1597603) (lf 1135006071070359604) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 9150548929844295155764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269451923604) (lf 792718206745051156) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 113643491687329514818043960)) (node (node (lf 918828891648401540) (lf 1135024762768031830) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512781245968695334) (lf 9371927891819419615318) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980353243) (lf 990879889287249952) (lf 16980353243) (lf 16980353243)) (lf 3277089)) (node (node (lf 5973155865) (lf 819754091852234780) (lf 5973155865) (lf 5973155865)) (node (lf 2089147) (lf 138003608715358) (lf 2089147) (lf 2089147)) (node (lf 57731273498697) (lf 7231970450385677025328) (lf 57731273498697) (lf 57731273498697)) (lf 3375461)) (node (node (lf 56628540203047) (lf 8043600165833586163756) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 6936696424625011425292) (lf 14698504387) (lf 14698504387)) (lf 958515) (lf 136347495137285))) (node (node (node (lf 1237127) (lf 1116992771199516677) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 9298077847537477845046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 7231862348601457147924) (lf 135804250415255) (lf 135804250415255)) (lf 2056411)) (node (node (lf 5436219409) (lf 1035953265466703877) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 9371981942711529554020) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612375) (lf 101165405175864) (lf 140202699612375) (lf 140202699612375)) (lf 3424565)) (node (node (lf 119859250946194) (lf 1135007169977434140) (lf 119859250946194) (lf 119859250946194)) (node (lf 103366442483872) (lf 1130506872374657072) (lf 103366442483872) (lf 103366442483872)) (node (lf 893027) (lf 7969876248729490063420) (lf 893027) (lf 893027)) (lf 3359091)) (node (node (lf 7046766631) (lf 8043744281021662281772) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 792710505600253964) (lf 121509793849485) (lf 121509793849485)) (lf 2023603) (lf 963864887317676076))) (node (node (node (lf 1187973) (lf 1116994970222804997) (lf 1187973) (lf 1187973)) (node (lf 12550840499) (lf 8486466146488078221370) (lf 12550840499) (lf 12550840499)) (node (lf 1777879) (lf 882790199426842646) (lf 1777879) (lf 1777879)) (lf 25770836088)) (node (node (lf 12013723795) (lf 1144040758115811430) (lf 12013723795) (lf 12013723795)) (node (lf 9150418326558640242840) (lf 124804905680910) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1859779) (lf 999920073890840668) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 2214780943) (lf 1026938369496236060) (lf 2214780943) (lf 2214780943)) (node (lf 8412634141899923931268) (lf 5534662810227242549260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056395) (lf 3539325)) (node (node (lf 15637881001) (lf 8412526041208705155118) (lf 15637881001) (lf 15637881001)) (node (lf 14899789966) (lf 5903624714399380570126) (lf 14899789966) (lf 14899789966)) (lf 16712114357) (lf 819750798618968110)))) (node (node (node (node (lf 1138821) (lf 819754097153851444) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 9150404814656219037748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443482329) (lf 6936714440123032567822) (lf 16443482329) (lf 16443482329)) (lf 17114783975)) (node (node (lf 13624369291) (lf 1135019264605519877) (lf 13624369291) (lf 13624369291)) (node (lf 99517816152213) (lf 8412697194487219961932) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 8191237156723686408214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 963870386017198214) (lf 1144008871808172060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 68723570810925) (lf 1022408384944848918) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798886) (lf 8117396144929766834212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)) (node (node (lf 88255274414891845003001860) (lf 8412499018511429255212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 747682209934393356) (lf 14564270279) (lf 14564270279)) (lf 8523735143) (lf 100064484048924))) (node (node (node (lf 172037) (lf 837769595174993974) (lf 172037) (lf 172037)) (node (lf 11142328842871013457958) (lf 9298140896832749518900) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48934106488855) (lf 972862191840198676) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 11745239183) (lf 1026940570734198874) (lf 11745239183) (lf 11745239183)) (node (lf 12416639155) (lf 9298194958719975735382) (lf 12416639155) (lf 12416639155)) (node (lf 1826911) (lf 846766900234387492) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 14563877015) (lf 981883680853491740) (lf 14563877015) (lf 14563877015)) (node (lf 12550856879) (lf 1022424878290599968) (lf 12550856879) (lf 12550856879)) (node (lf 15638257865) (lf 8117414165925346115632) (lf 15638257865) (lf 15638257865)) (lf 3539301)) (node (node (lf 100617059360931) (lf 9371765739143089799212) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132458688581) (lf 6125057699778824273932) (lf 51132458688581) (lf 51132458688581)) (lf 811091) (lf 138547525812252))) (node (node (node (lf 598021) (lf 1135007170581987382) (lf 598021) (lf 598021)) (node (lf 11879702701) (lf 9298122883533751631926) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 6936768486617095995412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389369917)) (node (node (lf 10805715085) (lf 1135032458745249797) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289750265880) (lf 9372081023002843512934) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967054497) (lf 882808891392950332) (lf 14967054497) (lf 14967054497)) (lf 3408183)) (node (node (lf 33537319477269) (lf 981886979388424220) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 1022420481854636088) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 8191345268403510935620) (lf 909387) (lf 909387)) (lf 3539315)) (node (node (lf 3825606697) (lf 9371909854331165917228) (lf 3825606697) (lf 3825606697)) (node (lf 1062970472097464516) (lf 7231970430594467725324) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1859763) (lf 1026915282100977708))) (node (node (node (lf 1253521) (lf 1135009369739460666) (lf 1253521) (lf 1253521)) (node (lf 12282388627) (lf 8486484160886587736122) (lf 12282388627) (lf 12282388627)) (node (lf 1777865) (lf 990876590483931158) (lf 1777865) (lf 1777865)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1144050653720461432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357230645290) (lf 1022413881966198798) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 107598678076773038304280644) (lf 6936768493214165762080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 157236471267350) (lf 1144031961552699420) (lf 157236471267350) (lf 157236471267350)) (node (lf 12027736550504451858438) (lf 639588118269378572) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1941613) (lf 3441023)) (node (node (lf 3959808043) (lf 9297996778346138517550) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 6124994650483552600078) (lf 1728595) (lf 1728595)) (lf 2007221) (lf 918829990555516974)))) (node (node (node (node (lf 1138823) (lf 963869285229969460) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 9297996781644673400884) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443449493) (lf 693636815919431700) (lf 16443449493) (lf 16443449493)) (lf 16577781943)) (node (node (lf 42334217805837) (lf 1144026464464650316) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 9371927886321861476428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718605901) (lf 8560289131788860375062) (lf 68725718605901) (lf 68725718605901)) (lf 3326231)) (node (node (lf 2214797335) (lf 918829986595848220) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 1130525562327777302) (lf 12685107373) (lf 12685107373)) (node (lf 128108608413863) (lf 8191201135623248773156) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 125906229502117) (lf 7896017206044386557996) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 891797398010511372) (lf 15638143177) (lf 15638143177)) (lf 1933544) (lf 112159246352412))) (node (node (node (lf 1220741) (lf 963870384741597238) (lf 1220741) (lf 1220741)) (node (lf 11879702695) (lf 9150620987438333214772) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 6789122476433113088020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531562716496056)) (node (node (lf 2214731791) (lf 1117012563281772634) (lf 2214731791) (lf 2214731791)) (node (lf 16577405111) (lf 9150612001129799385178) (lf 16577405111) (lf 16577405111)) (node (lf 8523604055) (lf 999890387076890662) (lf 8523604055) (lf 8523604055)) (lf 3408175)) (node (node (lf 12416458905) (lf 1135006070465789980) (lf 12416458905) (lf 12416458905)) (node (lf 1548449) (lf 747687706351681572) (lf 1548449) (lf 1548449)) (node (lf 16712016101) (lf 8117450194722365145136) (lf 16712016101) (lf 16712016101)) (lf 3457383)) (node (node (lf 8486285992611741450374) (lf 9297996777246626889772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 738667310071709708) (lf 44535388872717) (lf 44535388872717)) (lf 2023669) (lf 810742499852582956))) (node (node (node (lf 598041) (lf 918836587491065914) (lf 598041) (lf 598041)) (node (lf 11879686289) (lf 9150611981338590085174) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 8117414150532183326740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054572732)) (node (node (lf 1204243) (lf 1144039658604183652) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 124804905664524) (lf 12416639145) (lf 12416639145)) (node (lf 122060556402848) (lf 999902481704796220) (lf 122060556402848) (lf 122060556402848)) (lf 3227961)) (node (node (lf 51131384602653) (lf 1144016568389681180) (lf 51131384602653) (lf 51131384602653)) (node (lf 11953832472922519257092) (lf 1022438074309378108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 614443) (lf 3187075)) (node (node (lf 11879653543) (lf 9371927868729675431980) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 8191237151226128269324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389599349) (lf 1116987274514333740))) (node (node (node (lf 1646761) (lf 963882479369502796) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 8486529196882861523002) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 6936696430122569564182) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 1144052852743716988) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107355) (lf 124804905730068) (lf 12685107355) (lf 12685107355)) (node (lf 130307766132933) (lf 8117414157129253093408) (lf 130307766132933) (lf 130307766132933)) (lf 3375437)) (node (node (lf 2214830097) (lf 1144034160575987740) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (lf 8389501005) (lf 3244417)) (node (node (lf 12550758563) (lf 9150548926545760272430) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 792718206342397966) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 1026916379263352837)))) (node (node (node (node (lf 1335435) (lf 1035926879268028468) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 9150503893848021368884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269854691524) (lf 6936651393026784149524) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121032793)) (node (node (lf 774698310208405636) (lf 1035945570965700694) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857884217955877012) (lf 9298276018015710412876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810651) (lf 846764701211131936) (lf 1810651) (lf 1810651)) (lf 3408159)) (node (node (lf 3825410069) (lf 1035923578652311580) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 138001327013948) (lf 16980091061) (lf 16980091061)) (node (lf 1044962122311188646) (lf 7231970444888118886438) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3490139)) (node (node (lf 8412526040113556504708) (lf 9297969755648862617644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 999883789067599884) (lf 14698520779) (lf 14698520779)) (lf 1900720) (lf 119855827861532))) (node (node (node (lf 188423) (lf 1026920777309929477) (lf 188423) (lf 188423)) (node (lf 792729753094504590) (lf 8486340043499488362550) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610110881991) (lf 8191075026037589147668) (lf 122610110881991) (lf 122610110881991)) (lf 1007707)) (node (node (lf 3288473613) (lf 1135026961925505114) (lf 3288473613) (lf 3288473613)) (node (lf 16577388711) (lf 9371981937213971415130) (lf 16577388711) (lf 16577388711)) (node (lf 1827031) (lf 990888685380272176) (lf 1827031) (lf 1827031)) (lf 3244337)) (node (node (lf 120409073868947) (lf 963870381587218460) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090993) (lf 124805576261668) (lf 12685090993) (lf 12685090993)) (node (lf 16712016073) (lf 7969840217733447778360) (lf 16712016073) (lf 16712016073)) (lf 3506539)) (node (node (lf 1384489) (lf 8412634126500250615852) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 7231871351402665394188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007219) (lf 918828890909671468))) (node (node (node (lf 1187975) (lf 1026922976333217797) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 8486421110491804434490) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486510616) (lf 747682210605482006) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 14093884496544902529118)) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 1022424876948422668) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 122056126218320) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 51131384569869) (lf 1117004865827602460) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369543875) (lf 1022439174357893188) (lf 15369543875) (lf 15369543875)) (lf 1941707) (lf 3416479)) (node (node (lf 12416524453) (lf 9371972904725949218860) (lf 12416524453) (lf 12416524453)) (node (lf 14966907023) (lf 999876089399083020) (lf 14966907023) (lf 14966907023)) (lf 8389566517) (lf 1135001673158066220))) (node (node (node (lf 9597722763) (lf 1026932874152804428) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 9298194943326812946490) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844770185298) (lf 6936714444521079078934) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3195149)) (node (node (lf 810731505810817156) (lf 819749693805658140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 1022420479438716948) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 891800692518862880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211601)) (node (node (lf 2617548835) (lf 1135033558256893980) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 693636815382560780) (lf 7047028807) (lf 7047028807)) (lf 2072813) (lf 119855827861509)) (node (node (lf 33538393350181) (lf 9298140893534214635566) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 84671925452814) (lf 14430134419) (lf 14430134419)) (lf 8523800631) (lf 1116988373152940037))))) (node (node (node (node (node (lf 548875) (lf 1135002772669693998) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651620) (lf 9372080992216517935150) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832787653) (lf 6936696425724523053070) (lf 14832787653) (lf 14832787653)) (lf 16712130791)) (node (node (lf 11476787339) (lf 1117004865827602437) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 9150548943038434689100) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 6936768487716607623190) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 819738705199775878) (lf 1026915279751708700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 68723570860077) (lf 124804905746454) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 6936768495413189017636) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 29140078370853) (lf 6641611587432091074604) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 8191029985643268849676) (lf 7047094345) (lf 7047094345)) (lf 15906676909) (lf 98964972404764))) (node (node (node (lf 7158066364012550996100) (lf 1135006071204577332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 9298122882434240004148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269854576788) (lf 828747003764080660) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 136905775456473)) (node (node (lf 1171471) (lf 1135024762902249558) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695318) (lf 9150611998930776129622) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810637) (lf 999887088542007328) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 10268893333) (lf 837768490630152220) (lf 10268893333) (lf 10268893333)) (node (lf 1499311) (lf 1022407286104293408) (lf 1499311) (lf 1499311)) (node (lf 15638257893) (lf 7305757426680649449520) (lf 15638257893) (lf 15638257893)) (lf 3424613)) (node (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 720652911562194956) (lf 14698504331) (lf 14698504331)) (lf 974947) (lf 136348368306204))) (node (node (node (lf 1368199) (lf 1116992772072472630) (lf 1368199) (lf 1368199)) (node (lf 1369121227842846736) (lf 9371864823832450269238) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609976631447) (lf 8117306064141126238228) (lf 122609976631447) (lf 122609976631447)) (lf 2056379)) (node (node (lf 9731956877) (lf 1035953267547095140) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 9298276031209849946212) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587355) (lf 972878684917268536) (lf 17114587355) (lf 17114587355)) (lf 3473717)) (node (node (lf 119859250946186) (lf 1144014369366392860) (lf 119859250946186) (lf 119859250946186)) (node (lf 4765294659) (lf 1022424879364341808) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 8560262131081817030716) (lf 893003) (lf 893003)) (lf 3391859)) (node (node (lf 3288670245) (lf 8412679162496524402732) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 8117360102938608271372) (lf 121509793800333) (lf 121509793800333)) (lf 2056403) (lf 981879285827190828))) (node (node (node (lf 1253509) (lf 1116994971095728186) (lf 1253509) (lf 1253509)) (node (lf 12148170915) (lf 9150548933142830039098) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 891797398681600022) (lf 16711885015) (lf 16711885015)) (lf 25770819704)) (node (node (lf 14161207443) (lf 1135043453861691397) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 137999045214222) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 1044956070164627548) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 6375612439) (lf 1035945568885194780) (lf 6375612439) (lf 6375612439)) (node (lf 1630279) (lf 693632417335984140) (lf 1630279) (lf 1630279)) (lf 2056363) (lf 3359103)) (node (node (lf 1400875) (lf 9150395804158429397038) (lf 1400875) (lf 1400875)) (node (lf 1513254010118275088) (lf 8191020979543525720078) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2072821) (lf 837765197128482862)))) (node (node (node (node (lf 1204357) (lf 819754097288069172) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 9371765743541136310324) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832836757) (lf 6936768483318561112078) (lf 14832836757) (lf 14832836757)) (lf 17114783959)) (node (node (lf 7453250302387237781643) (lf 1135019265209892940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 8486484170782192386124) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 8191246163922941165590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391)) (node (node (lf 963870385950048390) (lf 810743593928343580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 1022424877619511318) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563297027211302) (lf 7231970443788607258660) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145)) (node (node (lf 88255274414894044227608580) (lf 9150368781461153497132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 792718206208180236) (lf 15638012103) (lf 15638012103)) (lf 7449927727) (lf 100064618266652))) (node (node (node (lf 303109) (lf 918834384642424837) (lf 303109) (lf 303109)) (node (lf 11142328842871013457934) (lf 9371927873127721943092) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 52232641470487) (lf 990876590349713428) (lf 52232641470487) (lf 52232641470487)) (lf 1121531563521933528)) (node (node (lf 783705509597364358) (lf 1026940570868416602) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107957911) (lf 9298276023513268551766) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 990882088310505508) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 10805780629) (lf 1026919677798285340) (lf 10805780629) (lf 10805780629)) (node (lf 139650460467374) (lf 124805307826208) (lf 139650460467374) (lf 139650460467374)) (node (lf 15638257833) (lf 8191201142220318539824) (lf 15638257833) (lf 15638257833)) (lf 3359079)) (node (node (lf 127005338427555) (lf 8412553061706957799468) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 6789140486433576091660) (lf 42336231399437) (lf 42336231399437)) (lf 811059) (lf 139646903238684))) (node (node (node (lf 335889) (lf 1135007170716205110) (lf 335889) (lf 335889)) (node (lf 1450159) (lf 9150566945342316298294) (lf 1450159) (lf 1450159)) (node (lf 9076798002144061571222) (lf 8191147083631627206676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276)) (node (node (lf 11879456909) (lf 1135032459349426276) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 9372081032898448162936) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832836769) (lf 103364428431420) (lf 14832836769) (lf 14832836769)) (lf 3424567)) (node (node (lf 51129505521685) (lf 1035930175722176540) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 1022424879901212728) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 999920069864292432) (lf 909355) (lf 909355)) (lf 3252619)) (node (node (lf 7046832169) (lf 8412697176895033917484) (lf 7046832169) (lf 7046832169)) (node (lf 990904631520952460) (lf 846753701128798220) (lf 990904631520952460) (lf 990904631520952460)) (lf 1728691) (lf 1035922479140667397))) (node (node (node (lf 1384593) (lf 1144016568860000314) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 2040025) (lf 999883789738688534) (lf 2040025) (lf 2040025)) (lf 3383707)) (node (node (lf 1220629) (lf 1144050653250650119) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 1022424877082640398) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 107598678076773038304280612) (lf 792721500716531744) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 157236471185422) (lf 1035947767908483100) (lf 157236471185422) (lf 157236471185422)) (node (lf 15503794375) (lf 8190993956846249820172) (lf 15503794375) (lf 15503794375)) (lf 8389501029) (lf 3473791)) (node (node (lf 11745468587) (lf 7896125293534955274286) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 6936651389728249266190) (lf 6107619411) (lf 6107619411)) (lf 2023543) (lf 963865986695086126)))) (node (node (node (node (lf 1204359) (lf 981883683739484212) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 7896125296833490157620) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443482309) (lf 5903633724897170210836) (lf 16443482309) (lf 16443482309)) (lf 16577650871)) (node (node (lf 80999653353768227677749252) (lf 1144026464598868044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 9298185946023162839116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398229021) (lf 738678310154043424) (lf 51133398229021) (lf 51133398229021)) (lf 3375389)) (node (node (lf 3825410071) (lf 963865983540641820) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 124805308432416) (lf 16980091067) (lf 16980091067)) (node (lf 135805189808295) (lf 6936768496512700645414) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)) (node (node (lf 6641602578041397330052) (lf 8043591158634331406380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 84671791235084) (lf 1663051) (lf 1663051)) (lf 15839592624) (lf 117656670355484))) (node (node (node (lf 1351813) (lf 981884780365135877) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 9298276004821570879540) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215052822) (lf 6936696429023057936404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121530463204868280)) (node (node (lf 3288473615) (lf 1117012563415990362) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669479) (lf 9298185953719744233562) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070935) (lf 1044926383350677542) (lf 14967070935) (lf 14967070935)) (lf 3440943)) (node (node (lf 14563942553) (lf 1144013269854748700) (lf 14563942553) (lf 14563942553)) (node (lf 1515697) (lf 1022418281489170468) (lf 1515697) (lf 1515697)) (node (lf 15638241481) (lf 990888681219424304) (lf 15638241481) (lf 15638241481)) (lf 3359083)) (node (node (lf 8486322021408760414342) (lf 9371783753541599313964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 8117306059743079727116) (lf 51132727140365) (lf 51132727140365)) (lf 2056437) (lf 819749699107340332))) (node (node (node (lf 598057) (lf 918836587625283642) (lf 598057) (lf 598057)) (node (lf 1450153) (lf 9150620988537844842550) (lf 1450153) (lf 1450153)) (node (lf 1777753) (lf 7305793440084505690132) (lf 1777753) (lf 1777753)) (lf 1139548160517701820)) (node (node (lf 1543675923) (lf 1144039658738401380) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1022405085738827788) (lf 12416639129) (lf 12416639129)) (node (lf 14899970208) (lf 990899680496549956) (lf 14899970208) (lf 14899970208)) (lf 3277113)) (node (node (lf 33537050976269) (lf 963882476215304220) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 1022425980218163268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 109412288176133264657432618) (lf 3219847)) (node (node (lf 12416524455) (lf 8486529189186280128556) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097415308) (lf 891789697402585100) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121131109) (lf 1116987273641295879))) (node (node (node (lf 7379454317793767374980) (lf 963882479503720524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286629) (lf 9150611983537613340730) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 7969714098252183502870) (lf 16711884953) (lf 16711884953)) (lf 3260681)) (node (node (lf 10182836931263069331460) (lf 1144052852877934716) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550824107) (lf 1022407285298987028) (lf 12550824107) (lf 12550824107)) (node (lf 130307766132901) (lf 8191201133424225517600) (lf 130307766132901) (lf 130307766132901)) (lf 3440973)) (node (node (lf 1297054836503805968) (lf 1117018059967332380) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 6789068428839538032652) (lf 4899528773) (lf 4899528773)) (lf 8389500973) (lf 3342721)) (node (node (lf 12550758539) (lf 9298122879135705120814) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 828747003361427470) (lf 1728659) (lf 1728659)) (lf 8121147447) (lf 1026916381478387758)))) (node (node (node (node (lf 1597579) (lf 1116991672560844852) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 9298077846437966217268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990910679371776148) (lf 7969669061156398088212) (lf 990910679371776148) (lf 990910679371776148)) (lf 8121032761)) (node (node (lf 918813498284261508) (lf 1117010363385823237) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 9372081008709192351820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 882793498230161440) (lf 14832853197) (lf 14832853197)) (lf 3490079)) (node (node (lf 5972893717) (lf 1116988373152940060) (lf 5972893717) (lf 5972893717)) (node (lf 1135011022429913260) (lf 124807724351556) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108012517094375590) (lf 8191345251910836518950) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539291)) (node (node (lf 8412526040113757855876) (lf 9371756731943835041836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663171) (lf 1044919785341386764) (lf 1663171) (lf 1663171)) (lf 15839592624) (lf 126450682527749))) (node (node (node (lf 319495) (lf 1026920779524898870) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 6125057704176870785044) (lf 122610110881943) (lf 122610110881943)) (lf 1007675)) (node (node (lf 5435957261) (lf 1144034160575987717) (lf 5435957261) (lf 5435957261)) (node (lf 16577388695) (lf 9298276025712291807322) (lf 16577388695) (lf 16577388695)) (node (lf 17114587351) (lf 999895884635029552) (lf 17114587351) (lf 17114587351)) (lf 3309873)) (node (node (lf 120409073868939) (lf 981884780365135900) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685090977) (lf 1022424878693253158) (lf 12685090977) (lf 12685090977)) (node (lf 16712016041) (lf 8117414170323392626744) (lf 16712016041) (lf 16712016041)) (lf 3539307)) (node (node (lf 2751782949) (lf 9150503889449974857772) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 8191102043237306908684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056439) (lf 918828887084204039))) (node (node (node (lf 1253511) (lf 1026922978548154426) (lf 1253511) (lf 1253511)) (node (lf 3959857203) (lf 9150503897146556252218) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 792718206879268886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783967)) (node (node (lf 12013707411) (lf 1135033558256893957) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 124803965648908) (lf 16711622837) (lf 16711622837)) (node (lf 843875) (lf 990910675612827736) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 10478164998020239958036) (lf 1135019264605519900) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 13758963909) (lf 1044959921273897028) (lf 13758963909) (lf 13758963909)) (lf 1941675) (lf 3441021)) (node (node (lf 15637749925) (lf 9298194935630231552044) (lf 15637749925) (lf 15637749925)) (node (lf 14899822790) (lf 8191345237617185357836) (lf 14899822790) (lf 14899822790)) (lf 7852564533) (lf 1144008872278605868))) (node (node (node (lf 10403029131) (lf 1026932871938015239) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 9371981919621785370682) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844770185290) (lf 8191093041535610290198) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3244301)) (node (node (lf 1237015) (lf 837764092583575580) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1022424877485293588) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 6936723459416915230756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244369)) (node (node (lf 11208532131) (lf 1144040757645852700) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 5903633720499123699724) (lf 5436416069) (lf 5436416069)) (lf 1941709) (lf 136348502523909)) (node (node (lf 26941055082509) (lf 9371927869829187059758) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 990876589947060238) (lf 14698569923) (lf 14698569923)) (lf 7986798679) (lf 1116988374025961518))))))
set_option maxRecDepth 524288 in
private def p22552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c70685bf0b6e09646fd8d811c1508d611a81b481a3384406886329c671c24347c7550d1d38c623b807681a304d40684e2f8eba1d1c2d9470b8e161a163ab86849c5b0e0423146a38d4605da715c12d020d38a633686bc9c4f0a9c3b68e258ea61b3a711c5df1c431d4c70fc7490b651c363a7870c8d031d543404e1b8e1a1d3c35144518bf216342288e1b089d38762fc858d07c60f8470dc4ad06ce19746e1850a9c3337c437045658aca010c70bc04907c1385637e867d8eae19f2709c0cb07c5384609b80d181a201da707c30706061ed2706c53d0b29382e23b86329c1311bc31948af915e22b403b4e079abe1b32702c4630cef016433b870e9c03380433a4e0387d61c34700c74f0dfd235e46a88d700ed37fe09c80768e3b19143238144828f17ec25783ef08fa1c7439186e30ee20bb42a7865c828b05140a34dfd88d2113a0a2c01b028937ee12c825700ed37e60f5830705d937de1768deb0905109e0e3818a883f107c2dd84269bd71b94374871e8ca7180c3294db38c8236ca383c7530e0d37866f58a13027b04f46f04deb9bd615f451b42ef8c7e125c1774df58dd21b926f5cdeb0b02266a6f9c6d11be31d0c39a4deb9bd61da43ac83070c7e15b42bf857b143a28c42ed864f092a36ea6dbc5571b6e1b826f5c3070db637ac51c8d6d126537ae0f58d491bd30ca45064ddb9af21d626a4c2610cd318fc174465382020aaa229c57d0ca504f633489330e2e114c31d813d14560c5c51b84991a91114e2298a2b027b12e409e445388a637a26a4c13d1bb63522229cdeb08a628dc24a857f1439114e6f5858908a537ae24986471b9a195c51b4dc787360f32334c6690ed6371a6f4c63b027a376c6e3876b0cd21c5c6a4c4bd144a0fbc23e4711872601da36cc67700b11b56351866d8e9e1b52229ca1d092e24ca09ec323064a28e4229813c8cd71c4426ac7210db104f66a4813d1456376c1908dc7141a1db43b885fd0cd619b4383869f1bd637a426a84571bde11945124def87de10d26f5c0ff02022894399c4651bd5114e51c89e70b22352409e8a2b0c7a376c2f7865d0eda1dc4335866d0e661a7c6f78a250c2e184c5068a3509be069428783671be203fc2294df19bd2119426a4def9bb628e44f38591027a28ac31e85ef0cba1dc4336869f0eda19ac3838d4907de0c845068101086a115c26a8de982e205b26ebc5150a8119be33786ac9a9304f45158ddb1b8e1dac3348717092618f423f83991bad04fe39d8556827b191c6f482f5027a28dc2508def0aba195a09ec49d104237a409f82f505f2207c09e8dc11266376c3238d490622266c2c083a10ad537be25086550b7612226f4c3a10c8e12742464dc7864a37a451c4dbd8c8e173c13782711b8e12426a4cdbd1a911d6e334875a9bdb0d8c1e64de39bc61c1a6f5c3f1089d1c563b487149bd3376c191832113ce28346f3c5911afd3796071810e87eb0fd41fb80269bb7376c6f0c3251471114e232844d88a6170c2264ddb9bc2376a6f1c7530ed90e8e1d1839f004d378617a84ad104212cc51583a1027e0c8c19083e3015e01b403780cb0192377e17283449bbb137c2874ddb8c8e12b425984b51456355c5124dd989c60dc4309851e9baf129c50e4dd58c1e19826dfc57d1b7d374e27184e70369374633787370aad373e2ab87590ed21cda6e6c4991265372e336871c9b931d7438b4dc7874a009a6bacd750e2d37160118142869f02341a780eb004d370e6dc876c9b83139427380268df31d0c37c4daf9b5e0efa6dfc6470bce0c5c3294dbd893236ee6b38a2a9b731d4c3994d559aaa155a6d4c65d1b5208b26dbc7430e7535ce31e81ed1ae619726dac1ed04c20bc26d9c4a90bce19426d8c47b077a36be38a87690de936b638a87690eb136ae3a186b89b531ae43a1876e9b4f0b3402c86d70cef1d0433b429f806e074c0bf819a852b0a542de829e9b4b011c0ea8235036502760198217013903861fc848a81bf038406f85d09b47041c30b81089b4300d4131826d01f9367e01a813100ed363e28a838f1b1d36760bf81989b370a6414a85e50bd6077c2a04d998bda0a620f8c04703de07c40da4cfd89c213941b24cf999f20de41bb8cfa99f333f41bf8cf89b2f0e6c2b54d8f808e363a6cac0dd01f9364e0a0814305f2121c2b54d9181ba04c407e4d8f836e00941b94d8d80920e3c03b4d8b9b12027c2c5821e9b1300cc04e46a78eae1a9a6c3c1d3008e05fc0db46f38eaa1bca34ec2f102de1b743ae869c9b0b18e46c1847f05d61c542d2866f0eb2193a6c1c6390db61b8c337866d0eb21c7423e847f0b46151c32742ef85de16c42404d8185c20b8c03b4d7f8c7617f432e45458a8a193c3ac866f0db61d1417485530b6515162a285490b660ba43a487530dbd359e1f9849d0c8a12e46b34d7d8c7635b46b0865c9af735742aa83be9af31da436d4d778c8a0fcc2444d758cd21daa200c401092135762bc8d5c9ae735841764d5989ba177c2b98d589ae3099414e4d6f89c213f26b6c63b060a07ac1764d6b85be0a626b4c10102d9130e32283f90986359e1d084889acb19141fc84c3074212426b1c4e106c614126b0c76b1abf1d7436e4d5d812a082a6adc25f05d135660c484f29aaf0e841fc84909aab1d7439c4d538c7a0bb26a8c7690ecd10061ff8401004d) (ReplayFast.packedGroup 6 0x4403383210366146c01b80331cd218e401c84fd00ca003c0068325015e041c73687370bfa143c44e830d0fc620742c881e9034a2c2c63c8c0b175a05ac1008da8961707a42c881fd040636a45c1816b16d522763da8767861e1e02287c03909fa01a4008805b064200dc0198e690366146c1928e6d0c7200d428787f710361f2c46381e90bba09742bb81a515d61b3e2c885fd0ec21d7c3ac87430ea61da435c86cf0ece08c46ab82aa8a1f00e427e80690022016c0338321006e00cc73481b30a360c9473685fd001e041c0068065015e18e401a856f0bb6143c44e87e3103a16440d28e6b16161d0c3b08aea961707a426e803300721ae439a822d0a1a07fc2758bbc913b17f4006806500b602bc01b825d031239ac58587fb0b222e04304889d020231f45f58333045631ea5c0c5db0ade137431c85e318921da43a287670b6619741f684ad096a37f444e4b0b84ba17f401a8033006e16340d28b0b0c121fbc0808c7d1702306419a8c5918e12c2e2ed856f09ba18e42f18c490ed21d143b385b30cba0fb425684b51615312626e87250d8613bc13f8521058618c2585cdfd0fdd143e2ed856f0bfa0034032805b015e146c31c8035006e00e43d987b50fa216440d28e6b0a1e2bae32784931ca9143e12e84dd0ec21d7c3a187530e6a1b3c287850d054a0d9c29084eb04f6312239bc037006639a41928e6d001e019c02d8107001a01940578639107e20343f287b7108615bc2ed8591061a07a40c485f9006e399c39b876916162bac3b38d5782d6197239bc4dd1cce1da439b87670aae19741cb84ad096a12cc2b5883510720be46ab4e6d801e019c02d8107001a01940578069002206cc01b88091052235442887df11ca0c340c481a51cd5146e271851a9cd733fc63c8c0b066a05946744e6984a607cc1104b33966630a2733c4dd0e4a1ab4732c4ef040e397e290823f0b2d39766858c7d054633fa72dc7430d613956237841e9c9f00cc01c83d69ab707b46ad451b8a56181c28d4e3f847e08b271ec52b0b2d36de2f1863098b3052c3c14b3587de12bc23e4b33993a1d1e0a58b928dbb15bc26e85dd0c7200cc01c886f0dba20240f6825f05d20e5c36d87690e4a1d64276864f09260eb41ea88948dbb21bc40481ed04be0ba42c78db68c4f00e427e88cf09ba165429086270b72173462b88250bbe1b7472487db0ae6397236ec6270b72173462b88250b2a14ac470805b002200dc0348805036a2cd43a3884d0dba06945994c57806a00dc71e4b3580d2016c2ca852b002206d440286270b72397c62c88250e8f395462b46278b2a148401c84fd119e00d401b8e3f0c4e39243ed8e4f0e8e399441247478ae613742ef8e5a8c4f38fc2ca852b11c2148401c84fd119e137401a805b002200dc0348565100a06d42c786dd1cbe213430081a5166a143439787310ed21d7439287470c4e399616f83350529189e29588e1109a1804290803909fa233c26e80350066003c0088037104a177c12e84ef0b6615cc1f687db04a608842f1842303e6189c13985d09cbf397c4128e618bca316272fc80500d2016c2ca852b002206d436e880500ca00cc006805b006e0cec190833510d6089c05787db05fe33fc683822b18191b762ca852b11c2163c290803909fa233c26e8035006e397c4268601034a1434398875d0dba398441285e505be0a5414d826505fa096c4358e638c7e07b41744e61806600dc0c4825d0fb6094c110822703ce07cc17e866910d5393e19c8e4e9cbf00e427e88cf05b2393e01a8033006e0cec19a8227052a1f6c0c488249c7f165429588e10a4200e427e88cf09ba159471f8e490fb615cc19588f50bf2163472788250bbe39760c48e5b89de1c943b486db1caf0c9c191884d10d607ac17f8d489c9f0cac47a8035001e003401b82df052a0c4c43587ab0282393c6be4e5184fe1b1e39487430d8d39260198037049a07bc1104e3f8b2a14ac47080350066016c008803700d220140da8e511cae315e2ca852b11c200d4019803718ae00e427e88cf0bbe165429588e10a4213742b282d91cb638fc1a287db05fa0ca4190857303d223d443584ef0c76097c724872c9cb7177c26e823f04a61f6c2b981e909de1c9c3a986af040e0bfc72cc32110d5395e41285e518b2315e42681a5187e2eb462b8ce89ca3165429588e1100a163c290803909fa233c26e8035006e395441285e505be316414a829b109a0bf418d831304b618040d287db10d614340f4863f1ca139562ca852b11c2163c290803909fa233c26e8033006e15940c487db04a6088411381e703e60bf4435863f04be38fc4268601034a394e2868e519c320ba271fc037006608840f9858f001e00340a0832911ea17e471f8e4f895a12cc25a88bb1aae2292726cdab0dc1387e3a983ed1c3d38e625e84d898b300d401b82631c71315e0a587aa989300d401c8c4918ae142462c4e4b831233fa724cdf505d1391e31d865c9c8b1824721c4690c5d390616c860b0c6113f627084fc9c7f00cc01b822705fa0c6c41282210c76079c0f9886b0cba097c3b58d5f05d113f62f0853509f938f616f829a9c771d0c39445b7806a00e471b45658aca00d401c85c70b6e38da71cc2d9053538de23784229c6b163428546758e9e19d402c4e0187d2380402c4e0b8e4e1d4c3af45658aca)) (q (ReplayFast.packedGroup 6 0x636017818c831700bc0c5435580620d521abc03106ad026e015809a812f00ac04b409980560262081c03d020503d601680f4815700ec05541a9807e06a20d3c03f034d03de01680f686b300c41ac418f805e063a0d5c03f035503ce01680f286d701041b5436d80820db2286c4df0a191c8e3b4873c8e031da439746ef8e821bba354c7410d511ba63a087008d0f1d3c34346c98dd21b22359c6e90d651a6e374869a8df71c8c37d469f8e461a7a34cc7230d3104fe3a1813e8e4f1d4c3a846c58ea61b12378c7530e4d1b9e37386f08e271b9c38947058dce1c12390c6e70eed1afe39086be8ddb1d5c37646ab8eaa1aaa2d9c74b0b651cf63a285b28aaf1cfc2ab467b8e7a155a02cc67b00b119e633c80588ce719cc02c46718ce201623aec5911ae51b9637286e90ee6391a38bc4b305d616c431d82ed0aaa16ac2a78e470ed61d7438b848285e318fc17842eb8c7e0baa327c6390c9d11fe31e847e890718f4241447b8c7a11ea23ec63d08f9120631e848089df137427744f189ba13c2279c4dd09e536560228e2a98af179462b4d918afe166a320c57f1c9d114e32084529b1f190c6ea4d6d808a368a04ec0cf0139355e0228de481c319140704cfd83a6367263dc0351b2131c60ec8d8e98b300d46ca41b3808e06ca0dac047036906de02381b68377011c0dd437380920dca330c6430cc106e602381b8833300dc0cc448d8c8a1232245c64509151246322849089131914244448f8c8a123a32ac6410ca9028e01980a2813f00cc04f435189ca0d4207ec03501f9147e271851e82130114084410b808a042a087c045021d0436022810c815f010c05740a180660282052c0330149041e022810689ff138427f450389c2140a28ec4e30a3914662718518832f00dc0cb419f806e067a0cdc0370335067601b819c86cb00e41b242fb8c8e0bea280c4e10a01141627085048caf190432b46518c82194240ec639103913f62bd84fc989316047244c19808e374a605c03919f92fae1838d831aa52ef623784da95d7178c5754b81896a1de2575c6051c112b0e1bc8e00955b359c0a24a05815e021c044856a890b12140a2474d86e613941a685d087f70fec1fe80268d97345c69082a3190d19760218047047910be12e863b0bbe062413f86c90d861ba43b487730e9a1b2c32e85b3085e0a9a44ec5350c5d207631e863b15811fee024844c8ef3163c2fc865c8e93137426f8ac28e7717e42fd8aac8e7318242f184670c651cde2c8858d140918de2f18e368c6b18d42da86368e6b136c394c4751c611b760a58b9a8db704b409586328c4f0e6c1f145b7802a005c0a1450f85be0a52174c5e518ae173c2db405b80b60a16127859a840f11a4304844a80b7189c01c84fd006a016c008803700d2159428782070bca0b7c62b8e61052a096c2e285cf03660bf418d86310a36148431c803500721ae42bb828503d60ba436d86e10ed21d0c3ac87350e521b743fb47298e5220fc46386b189be1ac2394c639006a00e436ec5db0c9e124c21246b18b1e180435842858aee18e4019803910be1f9c416886109ba176c0f481a50b1e1804286872f0e621da43ae87250eb21ce414284ec8d731f443db87b30f76137c2c78601034a07b472942858c9e155c2498397075a0f5442a42078c4e159428782850c7200e427e805b002201a410382a10366146c36e87e31036204440e84dd03da098435c82e88dbb016c03480110aca189c2878285040e0a840d9851b0c7200e427e86dd0e521fdc42f88c703d2356c26f86b9834a18042c786e10e861ae439a822d1cbe1432394c6270aca143c14282070dba15dc12e85dd00b601a400882a10366146c31c80350072137439487e70ff607ac17486010db61b7c3b487530eb21d2444e47298aca189c2878285040e1b740c480110aee177402d8069054206cc31c81e90e52356c36d87691ccd1ca60c481f90a36189c142803710c2069418f8cfe8dbb143c39d8b808d6306942864285806600dc17e82411c1e204418687ba8483094c11342078a1e18e401c84fd006a1b742bb82071036203440885db065220a45758d6d0f0d081e2bb8639007213f4014861b0bba1ac4416883f0ef21f940f6825f1ab613740c486db0ed21c9435686c309de13cc103827f050a073c1c18241023a369a358c5dd0aee18e401c84fd006a1ac43fb885f15d6356a358c60b0bba15dc31c81890d621f9c12f81eb0e6e0ba2358c18909ba17742bb863903d22ef432787610e861ca43588e64977b124c585c0350072395239bc6db0ed2178c624466f8cde1b6a36ec50f0dba1cdc3da873b84a6166a39bc50f0c7200e427e8033006e17745c082530b2e088429081e7161620b441f87e51ab613742b785910db61b843b487430e4a1d6439d84ed0c9e155c1d687369703177431c803909fa00d43d987bb0f96356c2b78aeb8db61da43ac8aea96170b64019803700d2094c1108e3d0ac607c4007860b00ce016c58582c102122e042f185d0970316ec21d8632961700d401c85bd0b9e38da36ec6dd10520ca440646dd8c7200e427e85dd0dba0ca4416883f0fca356c2b786db0ed21d643c6864f09361cde24987368dbb00e427e88d50fbe094c2cb8e3d0a421b74472450f8a1e17941328c56913b193c2d9849307da178c21247379c9e20c2287c05b00d2) (q (ReplayFast.packedGroup 6 0x15a40fa81f708011e0e1f7848286df0c94491857d06de3cdc490436f86de11bc3c187851e8313640bc817b1e7e14f47384f3f9b0201dc29f86349e6f198c48f436f86de12f448b4ed78a56165272fc4e30c26167a70ec423078e10822cfc3f11dad11de6ea84951c390dbe3c187850afa24842cf83251246198c2c6891f123a14ac23b86070a321674171836f1bf5246e2f18e5e8b3f0c942cf857d12421e0c3c289230cc6247c2ce833708ed167e2be89210b3e247c3318f368b3f148425c891907de15f44908639095a0c7429585350b3e247448d84c112460c844888d7f1d6a1dbc12d825d1c76243c27785e50626061416f829688ef18d423a84771e7b37ec2ce459f8afa24842b6856f0aee246c47c853504a6167a79dc57f0b293ce61b88ed51e66115428f8d9503b200840d94f37864a248a79ac06d020d36f624883a71b793cce1b8861308951a8e33a86a284d7182c1354f318ba2037c1328e529e5f14ac720426b8c8e09aa6b1c5e91ac517ae2f5819506360a5a796c4b701c136c625b8db09e5724842bec57d1b653ca6293859488d711ac26c4f278982378a792c4bb0cc1174e0ef819e8b070974391431d8ba6160c48d85db0bbe248448784a9063a195278ac39306c9160e78a858312413c562ea891f08de177448785351e293c8e13185d09e4307ac3344f1f83d623e21b1c36309f93c760bf81b29cfb173c7898e7d05f53c6e2e282969e3312dc2254f1789f6108a78ac2df0c693b1e29f805b00ed039e07380e50ba1368603e80c71b12027c0578d6d87363b1a1ebc12701fa17b40838d6d1b4217420d6c021003a032409480af035a041a1e7c0d701e90f2e1eb855d079d0f161e583c50ad53c4e13781f505f53c4607882c909aa1a2a787c02b017e19c2220c51108820dca786c0bb005600f406b86730d0a052c07944f5872615fc27a4f0b8c5a3c262bd85409e0f17ac2824c8f868e0d5235fc041007a323a122c6790d7e0912763c58b1d8d3c1608f80d7085a040a2d9cdf10b6513d627a83649e0703a42e84f0181ae03ca149c1df0042037c1498eff89f2066a15cc5110a810abe15c82af0ba13bf603f809e815701ec0554efb8b9a17041604ef983b6066a388c0390e213bde1fc844e9deb17b41fa84229de702dc05a8cee980b030c05c8c04988b00b4018802f18893bc6159810c9ddf17142e7844e845f07b41174ac387162b0a776c17d0315085610a81989dd703340524ee9825204320d8c1b10a3d3b9e04281429dcb031c0524ee38b22391a770c55f05f53b7e1cc83be9d97182c7654e15817e026e1f58e1501353b7607181089db709741534ed982020a9a6a9c1ed1aa509ae13585d09d9717947654ed78bda174276ac61306e21462769c1890bbe13ba768c55505e13b3e1688ecd84c63662761c60b1d853b2e16986329d93098c16982969d8f07bc2b54ec5831209fa761c5e305b218ca72fc6051cbd3b063ad864e9d4f09847534ebf834a194a75ec3a30ad53aee35e866d059d1c0e35f87029d6711a47594ea18bba15dc7504eb980fa009a75bc14b17393ad62c68e9f0eda35fa219c5e108653ace3048eac9cdf17747374eb19b061c5a757c6051d5938762ba8e1c9d5b179416f86329d57049c0834ea984ca0bea753c71f1b9637d43b882f10a9e35fa752c5fd0e32372c71087710a9635fa3a3c7471b87370c3584ea38c0206943588df39be60a92750c30d0c9d3a7e26f86011c413a4e1848e929d3b098418482ea9a9307ac1838d489d371c8c3ac4e9984c2194a6b5c5e51ad53a5e2b482229bdf04043018dee9d2b09841754e939b060baa748c12d02193a3e0eb81b89d1b17a41b24e8b88ca0fc42104e898592092671482489d0f099414c4e8585ea0512741c129020d3a060f582ec9cff09942e84e7d83ee0fd273dc0811b1139e609a80769b630e746d84e778ec61a640b04e7586e20f7a6f1c60d0cc110d66f184348a530fcc20e44338c0e14a4317845708660d9c28c4e7383b206ca144c0df051203f2738c3390c6939ae735873c9cdf0c3c3274e6d8ea60f82735cdcb0ee2391a734c085015d399e25384d09ccb05ec6c04e5f88de18ba71bc46f1c6d395638387189ca704c407e4e4f9c3a11fa724c6e50e2d38f612f82ea9c6f178c3174e3581be03f2718c6790d7e091a715c4a709b538766d6864e9c13007c0574ce3998e187c6714ded873616142538dec9bfb16146f64df98c9e36b439e4df78b0a17a41b18d6e9bcb07b46f245838b0636ca6f2c3090c9e376c17646518bce19522c4cdc908f912ae2c484ab0ca137561f784951ba70e6423d4db1893e12226d4c49d0911369e0ed819e897f183c25f86609b470e6423f4d9d8cf21afc1244d8b889a112c1fe81069ae715bc3274d5b83da0bc25f5c6050cc12e063028b3589821982561c34906e528162648660885f17ec21744518c7611423bcc63b1c391dde0208ac28ed318fc6fb47578c7a36c234ec63f0d39151631c85448eab07ac5f5475380862812177c39905dd051e31f81468803191420047518066362a3a7c38507d11d2e31d8b808e8f18ec3bc46dd829e1b723a2c14d0e8d1d0e31f8d5a8e83137c71a42418b02090239fc5811cd108d602382348e7b18ec59a472f8c7e37e2213c02f084d0bb631f82ec89db137427640f1805a03c2285c4df0a15) (ReplayFast.packedGroup 6 0x36340508135178202ec67640a9841a349c1c78c4d022600f407f802d00a60354010819b04ea09a41e786830d121a3c35586d90a26366c28385151a2e1b2c08181ab085602a41fd8d2e8a27003c0588d8d026a0dae6768357818634a215cc01b002e003c0108ef484db0e3c00d8017001e008427d83f5033609a42f68d990ba218a415c420d989a044c01e802d00a6035400d8017001e0084011820d000e34ac1368d25072613ec7bf83f5033609d42f680f51c3a1a245e086d9057b02fc694426d885a044c010834705260f3c13a819b09d20d5c13686ea852710b4341826d8de60daa106c37b1f49015e089803d00a6006c1c98d291a4a3c3c1068bc080a7014c69081d11a62072468381c31a2e06f40108b43168a015c1498513057a06da0e5c1371ee9015e029805704d2366202bc017001e008400d83f500a634840e88d310392341c0de819b1dfe13ec003842280a7386c69881cb1a0e00840de8053032e066c2c3826d038a345c0d981ef044637dc00d81b70bd2001c02b806d013d015e17286070c5d014e0de826d0042386c69881c51a2e06dc0e58d07002e003c00d83f500a603545a18b4504ea03e41438c4d0a2e03d4693868d0e263e947c88c8700ae014c7d34e1b802e003c010801b07ea09b40de802316862d147b78c4d1c36349c1c78e331a2e06fc6838fa10bda0a1c288862908823c5c2a04fa19f1e066c77f8f169edf04c407c8fa10bc60b9270dc26d1f22321c0de8f6f04ea3e3c695842d037a09b400b800f0042006c1fa8f91190e015c029804f16862d1470d85e30c5217440748cba9c373e3c69582e5026a386c6764fa7885a116a7b7cf91190e3dbc7d2c0071a553dbe216805700a63dbc1e74fa18262037c31482e48e1f1c3c22d4f8f827218b41724e338a2a06da70dce1b056d0fee1ee8c0e856f05dc147c14b1f1e2f02136cb4516860a3c68381bf1a2e0adc136801b0042003c00b8023039634c471985151f460fec2e8862b0bd2375a719c0071a4e0a847c88c8700ae014c06a8d2b085a38cc081428f85423e44643805301aa008c7d08615056e185c68b81c51a62001c6958fa31a4e10b408186910d0a1bb47d28275051e03d46264fa580ae06f4010819b09d213ec692834706ad3e8e1c783729f4309b40de802116862d141fb82870ba217a40cd4d6f832e35bc0cd4f9f87523e76066809e9f3703346c44f9987520ed404f8bc09f2f05947c9cc871f23038c65d4a0b86f20daa504c3f3091d0ad629a857b0b2d0a460738108800f0a446768a09141634bc2648f91000e0ad45e040079a5234b45e08153018634941bf80071f250ad65058d2f1a521324696829119da054c0618a0908ca104c62682b51f2b1a147c9c6a102ed3e4665d829119da282c6978f81190e3e3e5a18b4502ca3e2e6d08c0e94170a44676846514153de603e80c7013d122e06d8108856b03cc06b848a855b0ad415685d0941f077c6c64a0b82ce122a003c67d0dda001a504c29119da11942388b43168a046c0908115189a34846438405082a036c7c5448b9ef2321a148c339099a34bc267846d08ca11c40bd8f79190e122c6b38a0905223e1c0a18cba941334842ce8f8f03be076468386cb1976051406e8325189a0a5413d8a09141e12bc5054f8f990e32ec0a180851f1d122e19083271f22122c0a28cba89170fcc2458489011a05027c8cd2f003602bc7c7c16b181d3de67bc8cba9f1b0fcc2454f8b855e042a003c3b902a60d5400380989f1301fc3a84f87801e005c03b4291801a005403b428785220a1c2e84f7181ce3dc21a5c34b06c93e1607e85e301bd3e0e0f285408eef0724017812101861dda040c081010615aa7c0c43f1ef119ae231866b059d3dfe27d83649ed300b47b44f7d805a047c1c28f6884ab160412a4f7b895219427bcc12d1db93dde0638d889eeb00cc066807681370dfc05c83b500f6026a7b9c57b0b290f661ec856a846708cc2b5420d86ea01c43758c8f0752027a102c2050a92083270dce1b08b53dc6096843f021119e633c84d505913dbe385845a9edb038c6ca4dc187e2119c2f18422969b00c41c086d88e8b1d145b84b1b9636054456a42258ac613842738225013e01bc067819b043d2ce60428dc0844b158c1124b3796722cdc5a6827d15f52bc605a8af0844b089477c82229ec3172c2dc835308452d8e7b08b5f06fe2d8a7b5c27d1dd93da636c868901e53d9e063807d015d3be627084e71df13d9606280b715e12ce659c8afd04ee2bda59cc27904f62ce27b1c031005e2cea7b0c38707062d627afc0bb01862b7a7aec02d00622bfa7adc01500ba027a5a8c28f16a110f61c6843c9c6738cc22d4f55824e036c07e4b5189c2139c7aa4adb96a22d3c1da8ada9eb3006c04f4f578aaa1202605c4e109ce077c0cd425584aa166a255c4ab181510f627184e5087a0dca7a9c22b04891e2e3c3878b00ed2b8601a8f5295a72b4c570814b16092b4e0a7815315a53d560ee819a9ea7037403f8dc09ea31c7c6fa82ea9baf0e3c6eb46778cee116a6b7c5871add375e0ec8dd68e1f1bbc3874f4f87420f8a7a6c1d7036d12ae2f384aa9e97033c6c449e58bba176c4f24f49825e03f27a3c51f1ce6146268ac50503be35ba5e9cbd31a2a07fc6974f45819e0f427a1c0c91cd112361ce849f091936f62e78dbc83eb)))) (q (q (ReplayFast.packedGroup 6 0x3b1a367c4e31d79114626f84508d97137c3bc41a9870206a234ac11d1e211a4e31d8ea48d1b18ec75a468b80921d3233fc63b0d9d19d61cc8756844b156411245eb896a35a22c2c1151e190f5e06d83d68acb1264749451789663922289c2611e4114260df8f6a8a0f0e54785450389663a9a27fc0c50e9d0ae60ef8efe81f303e415c448b824e122a27cc1e51f1d13a61c98f7e89ab07647194441872a1102230c57b1e5106c630a81b0815702cc055421583b6085222fc0b91de511760628c0488b304ac77843fb8bf21d0211ac1d504690f3e31f8db486ef0dbc489436b80fa3dda1acc1d31e390d5e2ad856486ab00dc67e42bd8296314215bc26305a217aa155c6150a3d0a4e0f08dfe851f116402a845c84db17a428142698bc213fa119c55d07c5089e06780a8843b032c73442118c121152045c08d011615aa0f8c0250331072e1cd857f0ad506ae13082ab1c0e19a20d4c70f06a906563238e7e831f08cc09ac0cb0ea504a6737825d1d3503b62dd85c30c6503ae1fc84c5091103a618082ea815301fc6c440a18afe078c38883cc8133044c780407b8b6a108a003cf93000e04647d24053899a0d12003c0071f49002e0758f02800f002c01e8053085a10ac6938d2f01520f746078d29070a32ec06e8c4d005a19d433f86ff01ba31340038f9700f633b202bc5851ac5002e0948ced1a52002c08b818e8017015c0058c4c80af00b401e800700a6035404c813500ae1b6434883870d0a34c40ef81e51a42341c13d80f481332d0c5a286930142015e65d80eb01d2035408180ef005a04a4676803d01fe001c029802301da015c33a867f0dfe0654607816b1a5e01ee2658d2d03522f041db815900f602620d4c06f1dfa0ea41f34195825233b407f800700de006c057823b032904a601e80ff000e01bc02980d50046045465d80eb01d20374626802d1a52030c02b86d90ce21a4c379810302ce3e5c6978c0f1cd208ec1ee8d170d96349c0f2836d0a1234c2079c34706ee0d5202bc375070e0de46988d2716862d141bf83851a4a34ac20884410ba1001e003800b81ba32ea003cf91001634c40038d2b0712015c626805301aa321c01e81291ed203cc215842d1a5e02a469340f387121874079870b08bd065619c86ca8253321c0038d2b0252349c2168d29001634c40038d2b00ae31341c48053032904a6643801b025201c41c58d291a4a3e6409a80071a56313401e800b1a620e2402b802d00a6008436c86730d121bb41e7835904ea13a4275819b1a0d065601e802d0cee04d65a18b45014302fc0504129990e00f40058d31000e34ac1c48057189a00b4029801b026a065433a86ff025234bc1ee8d29181e3e5c67684cb1a5a05645e08f9f07cd04a60038d2b00ae035400b800f0856059c0b5810319da32ec60780c91cd208ec0948076832b04d40038d2b00ae035400b800f016205d4054807719da34bc215816b020632ec6078129047639a209ac03d001634c40038d2b0712015c626802d00a6005c00786930d2a1b6438980b100ee02a4697842b1a520e240618ced08c204d43118d2081530f7469480b9181d028605c819480af06ac626400b989a005c0e5800b0236047c67680931a55002e7d280a10152015c626805301aa003c07986830d121aac37781f1043a0ea41088d2507022d34647835906aa349c274800b071e36346eb85411a2e141c0d4836b025304a409a86ca843b313402b80a903963d640f8c05301aa07c2108c0d501e61a3438980a900a6005c6948f7d070a02e405880c3181e116c3888ced0252321c215842d1a5e0f7469340a18c36015c0508d07189a014c06a80f30d1613541088d2b0c5a0872108c05701aa3134079868d0e26186c1088462843b348413d82ce8397313402b80a91782001c69580d500a60af40e541f18162072e7be8d28815300f40548c8681270e540e54057989a3e44643805719da001c69583570422044c01e802d00a61b6435282b680af313402b8f91190e028468381f11782056469680931f0e08742678d2a843b34a40588113007a00b402980d5070a1b6434480f504f6063e19c8d208127313405080571f22321c0f88bc1022600f4683802d00a603540108137026a34ac690827b01ea1a2434586a909aa024c0c5818f1dda002c2748d17043a349c7198dd70542186c165421d86f60a4a049c05301261b64108c3851a51083610e855f044d07c60898d0700a6035400d801700423dd40668d89026e04d43a881f91a5634840f7827b01ea1a0c344868f0d523bb468b81b303e20a8428a8f051a4d015e7c983951a560e4c692838f1a4e0d1c6948375085a015c3798a0a814302847c941ab823e3e92054c0210046010401f80a91a4e345c082838f0a2a0dca0cacf8b178102a6020803f1a4e38cc68b40a196862d141068d2704da3494050837f1a5102860038b4516860834693826d1a4a0e3c62680211a5602a427480a1032e06ac27b84e9022600f4016805300362d0c5a2819506b21bb433982690422365c04f4269857a2f020cac01b0752027c0ca41ab822600f4016805301aa005c05880591ed21b9c1ac81ab051e33b20d5c06d1eea06565e083b51a51028605484f909d231345a28b43041a349c1368d25022600f401680530036003c13a8269032a0f3c14c86890dde1b641ac80b10752) (q (ReplayFast.packedGroup 6 0x15e0f585f707f6277c6b386631d2a303c6fa87730dbe38943708e5b1c7618fc549857918ea02546ae823f030a166c2ce855d0af6148455b84dd0bae13b402b84ad097a391c2c8865280af15e41f1836b17a609fc5e740538bee277c3318e950dc6372c0298ef5086e2a2423284bd09a1014e0f582610bee0fec4ef80571ace198c74a85ed0dbe1c9c3708e5b1c7618fc549857918ea08fc2cd859d0af6148455b84dd0bae388427683ed06a6107422b84650c4a3bcc161805284ff196c1d5813e80af277c331805704fe303c485427f8cc6277c02b8d6712e624d42ec82c70f5617dc130863f0a261bac36f854b12f238944b5857b054e119425e80ff0b36165426c844d04ae09640bc8d8c80af277c33185f71ace0a042bf8285094e015c60789d30eba264202bc2810bee198c4ef8d67143e0b1c2ec8e950afe0a1425382610dbe1b1413f818500ae07e43758eed14061d763ae8c8e850317dc33189df143e359c74a86e31b960a042498a97181e274c4e08ef187323a2e259847e952f098433189df0bb23a543718dcb03f21bac7768ef5028e22444478a9708ca12f47b985370af613642cd8d5382f237ea140c3fb0cc6277c2fb8a1f058e359c74a8281181e274c4e08437092e272c69f84650672136a140c5d9058e277c33185f704c207e428986eb0dbe1b8c3628dcb050203bc7768ef5086e2a5c54485e91d15287e1308d67145a0bac37184371b96289c23284bd181e13444ce84a71dea287a4efc3fb1ef51dde25a8aa28ebb12b43ae43fb9e063bfc6b386630afa0bf42fb831b07f6274c21b89cb07e2119425e8f331e02277a21bcdf50ee61b8c6e583ef095e391c2a6848287f737d43b986df1c4a359c331857d05fa17dc0f583fb095a12f472385910ca610dc3a4c96b07de354a21bc57d0cc6359c36f8e2503d60fec25684bd1bea1dcc2fb8e470b22194c2a686e31b9610dc19a847f0926136a329c261154627f40808653049e0a1434e81a10abe029c11e44379bea1dcc2fb83fb095a391c2a684bd03d61b8c6e58d670cc615f417e845708e211b421b847f0ed2125c1f788a5114e2a246fd8d90886f0a840868df50ee617dc723858d0a860b9c0a286e30d3e1b7c3838e250dc238ec3318261117622f45518abb1bf637dc080859d156e17ac153843718d214842eb877709dd0fee3718dcb1ace198c2be82fd0bee0fec4b9874907e211947998f0112f91d266b389731e0a25ac24984a707de12bc6e9895e87f71b8c6e586e11be2359c17e8f0b07e2119479984d909a20d0424984a70b3616742ae857b0a420f7c3a4836707f62aec7788a9a9e171b8c34c8dcb1ace0bf47828493094e051c54980951de613640b881609de7359c55182e7054211c40a2810d096a04046374147828e3bcc5444f05866a135a781c2fd1d293c062c685168a9737d43b986df07de12bc2a58e209dff15f41738efd981e0c7a77bc4651e653bd624b8ef387323bc42d684809de307ac31f83990af2321c32d847e88ab0dc422a46eb831215cc3754eed8dbe1b143708df1145a274c163827f03122adc2bd8f7308c20a142908abb0d6227f276dc4b909ad3b66037806d05c936966d283449d9315ec2cd45b389be16cc3584ec7849e0cba74dc2c71db534b60f68dda9a53098417844c784c218f46948d2d1d350f2626383a107923c926edc6691bb6193a75ac6c504fd1a4e259869308f90f5601c803307a90a960d286df1c4a0a92753c0e7021d3a962fb81a50d62187c1524e19879e38643584df78af637da2a5c54b1c8d3a6e7ab82f09d27184c1b88f331eda1152694c2611a5139fe1278d909cdb094c6c84d538966145c2a68768898b01fc7ce43a78b020882111c581044503ae6c18d5281c334942cd400b8c8a183c26280eb01c215841d3800a9c9f00dc01a829c9c930dc4719c6131e8d37760d28ddc9c3708fc6c84dff871e11326fbc5270b3137ce2bf8c8a87a30e6c1e84dc582ae2e222c1c5f70b05127e2bf849f073a0f4a343c6870dfd36f623486091ded36d612e86031db1146630385189b63011c024851e9b3705fc0da4d2b89be34aa6cbc06d1eb1002e00581409ad336e435845e58bca3b226b1c57309d934c61fc85d09a5f1c542404d2d8dbe12042a88e209a5717fc7104d298c7e1c6438f8e211bea154c1784cf7806e00cc1064cf5803e008c0a04c8b87360f4a63ac0950af2082261ecc5517a2052c67a4c07980e31d40b58cf69827055c0ac8cf497df304c645816917dd304e0b3816518252f9660b8c3d02d62f925bfcbab16d205ac5bf4d2783e6099418c82fa83eb07d46de82fa8793170c24843c387860f242b54b77829a05445bb4d25819e029268bc01f1b8933f62b185691cd933b62828d15032d323e1cd857f0c4e0dac1e94c878732155c09f8df50e360bba628c07f0145303e1298c058b02166a368c1ed04c20694152822d1b561b425e0c5b51e35021e04382fa969b1164086812705310ffe1ff83a509112d1625c83e29687160410fc1f3043d282e3a78f128d5b15c426e818903d20c2c6e886ad1ab9244e0d28df30ef3148c358475787f236c23a7c01d0042050a3a6c399092a393a3a0c09506162ec2389c6b30ec91c3e12f80e88ddf097c17f8f208dd7177c37086df1c761b14277861f04fd10be26e842e8cd7049433546e78a7a) (ReplayFast.packedGroup 6 0x186c78b83950c422d6a0edcb59038600fc16586d30dae1aac0d3800102fa1b6459d8b6306f200dc0ed8d8d16ad3e6603e8f4a9f2f187c5af409d80fa0272572c16515c93e4e2e08f7714c906de27184e703aa06da7c8ce770b2d3e3e01a84e709ca021406e80269f1b07ac6ed4f8b89c6139c0ec81b68da318042c786d083c307842b085cb0ab216e41e98421019e367a1c4c38307122d6a7a6c4e309ce3d32068c1e50b8216e40688f689f0f3e1c4f1890d136f0c244db4f879f0e2a0c18889549f0f0c1c18289849eff1acc1054f7d872a3c5e0f18f169e5313842738f2895b32cf456c83b516753dde2ac83370b353dd662487de9b5b36b42a74f6f86763da27b5c3331ed315642cd4f5986360d12221c4e309ca110c1b94f57894e0d92796c5590b2908d627184e7046a3bea109c4e109ce084c794c1db03313c861c884209a2712c423b4b3981c62ce2251c27904f6344a1cec4a3073a3c7e2bf83cc813707fc04d4f1d8f560c2c4124f1b861a0c443c54f198a7a14fc03b485790ae3c3e021804907c9216e02480430b5921663068db090af216425c885b0092010c1f085ad0aba215c6d9849510d921660248043097a130442c88711e1e1a4c6d883e10c0e15744348db30cc621b2787c5ff0972130442d88710b1a29b2728c55d0b29146629585189aab15dc6aa4a0f806e283a0ebc1d703651d5e6d48465093a0fe47288421083e17a43ab4e6b893a3e32728c4651ca11d5e2328f2d0eae0fe41a580730716316473584209d63162c6e34eab9dc635846ad4e81813e02942c0808081b7036c75543d58ad2157c1ea469d84c21a72726c3051d0116be18484991d6116b61cd83e08b4f163c72644378bf610da240cf0f1b9612641cc84808a9f15dc188864e87f712bc1f7843707f60bc43b5854f1c8d168e12f85dd1bb516862fd84b51c8d151e08081aa8a8b17e472342a58c020a92240c577060e07ac24085a30b62376a1e0c5ad0b42169c2d7854485db07b417643bb8782151c1dd4f1789c613842a04f118ec238ec3ae4f0f860e15dc0f586e30ec6126432785a50cd13c3624a864e9c9b140c0d28e4d04593c2e0f282e49cef077c0cc45a99cee3a822a6c7151aa211fc23e854d0b52391a782c49b0aea39ba698c07f004d19163228d308dcb16c42d486e51ab53c0e2f68037006a0a6a780c313065d3bfe0d982db1b493bd65388ef380a62942778c32306dd3bb66bf8ee313d53b4e19b859c9cd716ec2da8f188dab04840bb86d505912d161d08b449bf30c144d54555895a35fa0fdc55503f535560f48d54820b11541b88e75036204141d14a7f82e6380253ec6a90dad1a76080869c94f712c46ea4a758afe16044de4a6d895e39aa532c46f0bc618ca52ec4cb099e3d0251ec7591aa23b8a0fdc1fb077d28461ef89b1871a0dca4a7c0850281218612982228d2721842be8a7d129e26c450885dd14ba29fc3318a7b08de3b0c51e825d14da126434983ef097a29924d8c94f136215f453e8a5d14fe198c53d846f1d660b7c31a8a650a6a29d42ed856f14da12646fc4a5d898221824d8c57d14fa0c4460789b090c712f4245486190c229fc2be8a7d10c629746c7832914ca28f408084d108e204346498ed314db359c5364a5d897e359c53284b114d9218e4308a7f093a29b443184b1097e2992431c49d14da129c52e83990afa29f42ba894f028a124c4308a7f08fe372c3b18e6f142217b44314edf88de3aba431c4bf17d619845328a7b0b8a18442ea8a3d08ee040417e8b4d18dd21862be8a7d10c2218c3318a7b08de3d02769c499129d19d624b8579012a19d26d4c3f31b513b4616c860b0c653ad6290875c913b17a4304846711393a561f1839f1f453a2e1c880390086032c1494a97842e089a1dec3990af202541de837f152d394624e8f8d09a636f60978c5883ef028c62881f705f5323e00d8c1380da03f254dcea1061a062475a875e952f125c76f4a1f873204fa4efc14b1825256625b8dbc87a315fc1e8475d8ae63b4a094c5dd0251152e16d854a8e9315cc76981891ca10a9613082a50a051bae25d855d1e4a170c244465b83da3c7a329c6b50461154e38c871f1c4237d42a986688bd715fc2ca80a10b35152e0ef82948a27076c1a245018a4e1402283c66f1ab9140e1308e6289df1604126859a88ab184c22a434986920d921fdcd5f1b920fea248c5750ade2562241c46d06c90fee768848285cf12e4248422f8c7e16440f6813e828f13641a2859b0b3a157473a81e50a0d014e4ef86630bee098402981470afe0a1449081ed1b2208fc178839b0b221b846fa8dab0ee608bc72380a7095a0f8a0a3c66313be014c1308c0f121607ac178866313be014c6b3897312be0e642fb86e30d3e372c4b9843712d612f40a384931d150a062eb857109dd014e02989df0cc617dc1828d67181e274c17389c10afe129c1428c8f050212f421b89ca85cf303c4e98399092e12cc281847e85030f3c4c8427f8966391a029c9df0cc60fec2fb80531ace25cc607890b03d609fc25e874884ff25cc1738145096633520a3c4d709a205c423285eb12d5014e32c82e70542014c02bc57f050a0cba029c66313be359c74a86e31b96303c02989d31382125c77840538bee277c3318e950dc6372c029849300ae3bd40a383f108ca12f47998f011535))) (q (ReplayFast.packedGroup 6 0x4ac54b818b160a055457e418b80020344205804f029e05345aa412b8002034420584130316013a068c00102560344796412b8256013a0c5cb21029e2bd2095c17109b50016568800515a9049e09181151621035e0618af0813b00b40178af6809f013c000809d01ae2ba2081c1e51b3d035e79680430ac213842ac84e50726000c1b284ab01ae102c23983d3018e1b9a06bc4e109ca0e4c1b283a90006186c2558b2f008617042ac85b9166218cc1c2859b0196078437383c702222b5c23180bf1c05034627084e501ad0276000809d0ac2138c266846515860f7a04ec0011e5a1384272839306ca00e42e085b9000618cc42d80d0809f029c000856109c6027402740f18ab2322a06bc3931ead0356183864e8157172c27084e50b723c841b2409d958612f41f1404f814e15841f040038ab23c5c2cd40018ac200041f18b1f00022bbc00184cd1f022cb40b28b0e8003010c000852515fd000e0048b1f00062cb42658b5d00022bfc2b080dd000a2bbc6d48145009e05ac587404f825e0c84083400380022bfc2078b5b00060e145ac400380022bfc58f840f0006000457f800515de02d45ad817109b202740278b0e813b000457f800515de00ec27184e7008a049c76e8ae10852112456e809d16ae00ac38486770de61a041b680ab037a08a40d181b5167d027627084e3051e116c30d86210c3a0dd41098b4e800700040018afe812f010c75c404f80022bfc0b286708013172c2dc841c800b010c7c740038246103c5ad40019ed2000c000800515ba052c0ab8fa11659001619d800300022cb458f814d152e2d4a001c04f169e03bc0e681c9168e0a6459d400196b2013c5a7811d00022c3c06b800515ba0024078868900061aa4062809d168e2cfc11a81b68013013c5a784e109ce09d413d827916762d4c10d819c800b000458780d7007a2d640278b4f023a03bc01684e109ce02fc00180f104ea09ec59d8299181606745a38b6303f23672001c0d7007a2d640278b4f023a00b427184e50d061a2434786d906ea2d8c1bc8b5706e610a408182a105463e2c59f400196b2013c5a7811d01de00b42e684e30b72011409581a70dae1a240ea800315de00ec33986a7000a2cec14d827b01e22c7c06a80090316063404b8add03fe2d1c498800105963e7c1c4409789ce13940198d30800b2d640ea802d0256013c5a7811d00062bbc01d86730cfa069c344804501de13842ac84e709ca00dc14c821d04ea03c406a8005004e2c7c03f8add012e07e47c8421d809e03bc14c8b4700762d3c08e802d09c2139c14f819d167e07e47a94003808a000c59d803716722c7a001c1a70d1208745a38b5903aa04ac022804f169e0474016827b01e22c7c0018009167219cc01986a715ba07fc0c5421d963e076e11c821c83ab031406181db168d069e5ac86a9034e031405c809d168e2bbc59f81d5046e30620d3c02d16b204ac0278b4f023a1b6401f8b3f0006013c5a784e1034e0a7c59d827b0f11069e07785cd09c616e413a829b0d2a0a846c3412b86ea0e141bc8ef916b5014611c8e68809f0cdc5a38051167e00b401f804f0d4e02740e08339165a046c5ac81a71c0102765ac84e109ce031405c80bf168e2bbc56e809d042a3e645a98b3b03f21422027c04f00a30ac47a6404f967e01445878113009e00b401f81a70ce60cdc0958b46834f0dd427084e3034e2d62028c051066e2d1a028c051025703040954051967e070402886bb048d084e7c18b5e82570ce459640518256014459f803f005a13842718229066e2d1c0e0822b15de041c00d80af00e202c40648b2d16b2046c33981a7870a2d8c5ad862d1f050156062824680a30acc02a404f89c2139c02781bf03822cec5a38213042a014456e405585422cfc01f8691005a2c3c08980d702060cdc5a381c100aa2d740d3833915de059459641a786722cb4060867316b20f747d440558852138c272842b08622d6c4d88b5680a32d4c0ab86a102ee0d0c596400195fe0a840db8b3f0b9a138c2dc82c300020a640d28b3b053609ec4984001838600fc27084e71eba014402a8f9706fa10f45968fa505961b4c36b86ab034e00040be86d91676085456e80b30ce32bbc02185259f1e2c7a21ec05506fa3e5c02881c3007e138427382cd0da61b5c35581a7000205f436c8b3b0176085456e437d8242076e19d8b2c80ab3d7415082a301b62c3a028c2c30342170427084e30b723e5c1be8b0f1df60a8c0288b5f0c6229542928a5680a30b0c7ae837d161e0a8c7cb805500a20dd42e085610b723c5c319813316b219c41bc827516ae076c21e8e1286fb0dd42e085b906f93d7616185c10b720a647b182a3161e3d741ba837d86fa2d7c78b863308862d647d4c37916ad3d76161829906762cb47d48aff167609ec08e8f5d038600fc36c86d71f2e0b3a7d4c0b501762bbc56e8fa7847201f405880ae8713148c5af437d86ea0e241be8ef988862d5a14cc5cd0b72084c14c8ef89ec72bfc08e81c3167605f413d81a70d561b4c164467183863be459d817d034e1aac3698671165a3e947b18aff023a0b227b1cef9167619c45968fa5038605f40d386ab0da63d5458781171f2e0b2a338cb590186048459d817d1ec6070c01f81a70d561b4c3388b631f3e0b327d2c2751df22cec13b8fa186822d4a7cbcf971f3f) (q (ReplayFast.packedGroup 6 0x79c1b487e30f661ffc18685e31b820df408541e78cc615d4324858100b6207c0f3849b0f4d0da6331806700ca00d401c806900d60da43da881f0bc637041be88151e360e4440b43698cc615d431d803500720da43e587d509ba3704585846f0c6e1f0c2498ec30f020fb42fd81290f6d0da62c886630c76019c0328035007201a403581e9061a082c46585e31b820df444d8391115d082e186857509ba06241058d5906da3a843b08e5b06d204fa1b6c3ad07723dfc2ab420b861a15d4392872d0de23744359875f04160ec47504369875e082a162c5db0bba116a085c7ef07221fc2009c0130c92198c215805b06d9004e009866305d20db2009c44900d203a400882a10366192403380350066003c0098037007201ac240851b09fa016c2bf87eb102621f44418dc10b220c340c481a5021621d41b98bad18f230fc67f842f1a020cd416283690b0a33a2224c4490903198c1b644738baa177440f445b8682206a224c64900b615fc20a883083cf00cc01b825304821cfc11082fd10ce079c2d144318af610c2221c035006e0bf42878e0e887b00d401b85ed062635c2218c03700721402215c57f0b021ef2205c03909fa146c46343d9806600dc3ea8293863609020d1c25d067d06367508e0b1ab103a6215818d0bc600e401a8dc1064e0a4c585863707b20df4253849307da173c62b840b109a229441288bb111e09741cc84af08f61c7c6fa84310fb6068c18a80e910d510c60c68c571cae2092205c18d08de178c01c80350c6e173c62b80ed06fa102c215442d8bb611da205c00f001a0c8c198833902920a3c188840a885706342f18039006a370419382930c76019c032806900d61e343cb8b0b08de18dc1ec837d094e124c1f685cf0b861eac3cd879318ae18bc1cc84af0f1611ec12e85dd0a561c6474f87a0882b11bc761440b85fa068c70787ba87b312a458543c78c0e14ac31743498a361f420c6c033006e0d242be83c703f206342f685e908160bbc4678189064621ac17f83d9063e2ec21ecc0950f5506361ec83cd06fa0f1c2be8293031a17c431d840b117622941f78415104a17641a088cf09ba1d7439287230b06097c72c884c882b0a4c191886b00a6062c426440b831a198c14943d98a42093c2ce43cd806a00e41f8846508450f1e2be8293031a312433187da86fb00d401c83f3093a1092173c3f305cd06362be8349052623a462483410faa0e241e388a1031a0df424e88b4878f232c2ed83911ace22d21c8c4af08ed0e2618887a686fb0d244748c490faa1e9c240832310cd0d261a4836d853e22221a4c29f0526198c2be888e85df17b42f3882485270cac1498895053f129c320429386560a4c2be88f485270cac1a088d50526230424a8f750ae60a7c47685d7064621bc18380d503d61d6438a8d7905de1eba1a0c037007217a42bd850485270cac14988f507e63dd401a8039093a10942f6882903121ebc0198037093602545db429387e600d401c85e705250cfe26e8e22859706243a0429f865600e401a8dc111522c2c31b8493093a129c25485cf0f5e230444a88f50aea29ec6e587631cde315c414429984023422149c4a508490a3e01a80331665092e2ba874c847700d401c85ed1e0608e62e78424846f16d42e18424843b173c211421b9ea211f2109c56f0aee1f2a0f0c839102e0b1c45a41d5909a209416388e8836b02545d741a9812a1eba0d3c6170bda098c32241a3849633da0c6c0350072119420f418b84c60b4478140cb819615fc06586bf0af6062c648803f190a068c065857b06aa31fc0c68b87076a1efc43f81ff09d632242c98c9483471604065418d8196160401d836b17e1062e646818387160d22065c03b17e200fc642823b00762fc435f8b1516260f6401d8bf10316032c01f8c8500de1afc0c181b50a2a16620c5c03b17e22c540c58b130ea5062e01d8bf1007e08ec64240f1880a10542e840d78c222cd204ec981012f014c4a24051841e39ea027c6010b650016002804f013a0002027c005009e00041a985cb0b72133c2114005809e001402885590ac200041a980b1012e006c04f84a70799025e09785cd09c2139c2dc809701fa035c10a8341052d0146027800500a2025c1a180d79eca2bb405c8b4880a32d4402780050162158c00d833f06861d42027c051009e2c5a028c04f00a22cba04ec3530b720272028c04f016202e40628ae900a22caa04bc03309ce139404b4005800a02f405f804f165e0cec5a4400980020d4c0044005800a013c56b800106a6172c2dc80d1099e1092068cf61000102ae21681a8800b2b7c05c8004809f3d7c0278fa701ad02762e58424800300047b4404f818603045a44001800203442058413015603c4067812b013a2a5c0278b07000203441c8856108860f82027cae5009d0276067800101a20e4401c8561013a3a2c70b8292813b013c067809d01ae04ae03e8239015d027600080d1013a04ac027811b09ce138410a8413166e03de7ca80f6813b0004068841309ce138410a809d019e04ac1c8804f00722c0c061818b008a04b4221829300ee2c0457d81bd00820de409086a28317013c00080d108262c0c06184e709c2085457b812b15e6062c11a8b3715f606dc0e48af905461b520c5c04f000203442098e8b02ca2b8a095c00101a2102c209804f15a6) (ReplayFast.packedGroup 6 0x124c01a8493001a00a42f680e90c820df43f584950fe100d600785f7001a01942ed84dd0c7200a42f680350072140c0e286de801f016c161802903160044032800f002603a443787e7105a219c2fb8f2712261a4a02dc0290316004400680650bb615bc007801301d200d401b829505fa016c43787e7105a219c033864f0ec237c43bc8f270d25019e106802880b700a401b8035052a0c6c17e800d00ca176c2b782ef00b500460088029006e00d416f829506360bbc17e8c5704b6003403285db0ade016e1068dda802301a40748011005239840d9800d00ca176c2b7800f0bda004c01a803710de1f9c416860505be18c414a87910a420bf428d805b0d2615fc35888550e62126c7604065801e00a401b803900ca084c42f4065805200cc01b82930442003401480370072041c78387cb03160c1c41f850304c21b8436f8df11c4a019402d88ca80cb00a40c5883f002601a4033806500d6235c7528f27118d041e083857b0f95041e0068307020e08ec014818b044207b400680290bda15ec465883f0afe1754130887d1bb60df424a88ac8477004c5c0857b11a9088601480e9006e00e43fb82138af63c1a106c4930475041e0068029006e00e42b68f070425003e21e8028801b00a421e857d0682003c00687da801f0884014400d8afa0d24033800f020e00340748065015e0a7c4478033041a0cd43d58141070702545c4828f96fa05945b3420d841a15f40148035001e003401b829506721eac0a0828e841b15f44358341006600dc17e820d0fb60c143d54349831600a21a0c253047e15f414f888f01d2201400988f500521f6c21e832910d621343d581e9060a31d4337850280b715f402d4221863633da105c10118bd07862ee83031a5906d6019803706620cdc10641a987de131a0a4cd5f1ab500a62be801300ce019401c806900d605240da84fd00b615fc2c0802905420ca411088f50fbe235c44a863903d2082c2c785e31e5e2392014c1b50afa016c2c0857f007213f40a48029002603a40338065002201a403581b30a360c7c192880911ea1f7c46b8895035223920dac1490052019c03481e1062a0d2417283250682004c0338065006600dc034806b11da21443ef87af11ae0a7c1638189036a22521a4c02903c20c540a482fd0afa004c033806500d201ac1508329044223d43ef87af03d20d0446b8189053e225478287131ab9088600980e910120ca43f241e1805207562be8efc829300a417e857d002603a40198037105220943f18329101a052423981d50f6a160439f825310221e1c11085031bea116c3b2856f0c9e124c24d83d5102507560098829065205242be882508e6207c40680e90fc600a417e857703d20eb40ea8325102107562fb857d104a18e407487e3006a00e428182610dbe376c22d849309ba071670f84248293004c0e240298026052401481c5970220a2014c57d00b615fc01c84fd006600dc1208013038a00a40ea88f50fb60c9417f886a83ab004c221830d0f760c943ef41c5806600dc120801306521f7c46a889503121d043d740298afa016c2bf803909fa00cc01b824101d2004403481b30a3600a442687e50f6e20fc4188843035318e40f4858f041500a603480e9002206cc28d803909fa00cc01b82410afa00a440287db119e23840d28e4a8053097403480e9002206cc28d803909fa00cc01b8241002618e401487df0f660d243e58325034a1ae467f84eb1a3900a603480e9002206cc01c84fd0026019c0328033006e01ac01488d708161fdc19281a510be2eec67f81ff071100a601b806901d200440d9818919fe00fc0198bb10072343c01a8c430bba097403380650052003c00680af020e303472e8c7d01660b0c19c81130e922a6c6758383038a05643514149806600dc120857d002603a4033800f002201a40a488ed103e1f544748329061a06cc17288470682232c0c481071cb905260198037048215f400980e900ce019401a800f00d201ac0a48829104a1f8c3da832908e615dc40684bf021220543c38f1b020230745c28159064a3794408414980d2019c0a4832905ca17640d48033006e09042be800f001a12fc14f837d02860e7466181d5058e078441a8d1310610e762be839d1e3a1f6a1cec30d0ecd052601980370482004c3ef83b10642004c019803704821f7c2be88f5061a003c00680390f5e0d0446a81890e8232b444a839d029106a61d683af0026019c032806900d606a41a088d6835300cc01b824100261f7c2be88f5061a06245d8829f035222521d8c57d002623d418680e91012019c0328011006e01a403581b310a20b941638d0b1a3606240d288d7086223921d7c5b516690eb62da8013166a20a21c8c14b171d0e260f685a686d3177c76242ef81d207b40f587b2827f18f464340138afa004c60787db05de22942fd813e85df004c2be829f111e0da41a088cf01d220142c8863b079a0bbc35687aa827f004c2be838901d220142c8863b053e223c1a088cf0ae20da460787db03d204fc3b78d67117612bc771436987320da21c4c4dd09be233c21888e086db0c140c485070ddd0da66b388ba85d30edc69942c584fa09ec5e5410b8bda35c2009c01302160d042f6866305d2232c1ec83cd06fa176c1c488a1072222d20f3c5db0721042e331801301d200d401c82c50682))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc31988230a420b0c16c843110950a0e1af846f05050efe25a8101086a12da141c2050afa012c1af8147119a0a0c451858d0bf2178429a8e410c6a212c16182df104609740808e27096d0a0e2c685e108d218247598e450c66208c29082c305b2212c1df876d1afe12b414143bf84ba17e471282a701fe0fc4228404b86be051c02583be8863097475143bf9702013446942838bc211a4304862f0c6614ec16c82e3077e012414143bf8c1211a46c5404b86be08140a3804d00950a0e21884d8809b14d47b9404b8b1a00c400083bf082a20f42378d671afe22ac3b7876b1be237246af804b0bba206416f8eb31d5a18d444c85bf0a423754358887b0fea35b419187c91a922172025c5f90b1a0efc20a883d08de35fc3b58dc90eda1c1c7128d6711560134025828306ce11ac25e889907de040418c868d04c2097442e866b06460aa40d287f488d7359c455846f00ca22646ea8e6710f50efe6b384b311550a0e2c685f9005e00b43628db90a16148431a82c305be0a0c40c435f828e1dfc464835f113e00de2bd84bd0b2a166c29b803708d6102a1afc147119215f44738ded1ace221c4598575077e1bd438a8a7a828f051c1af85710afa239c255872b0df60efc252435f828e08141af84150ae212ac39586fb077e11cc6b3883688e708145c08472896f12d46bf44738ae212ac39586fb077e11bc6b388bf0b1a15c4255872b0df60efc3be87251aa2155422443bf805600c41cc8495077d0d7e2be84730bf218041af88f288e715c42be802f0062105442584730bbe208c16f8eb308de3b7c31a88a311e614842c684f10e4a354425b447388de15c4018802f09e61cb436484730e4a1c046a886350a421ac4401832b11e61ce42c688a3096f391c2578d67117111ce017802d05860b7c1418822828f08142be84b7028e223473f83570afe2e04479803100020e6c6c88f3b026a1484365435f8652212a0a3c14700620004253846f06be136c0bd817910b6110a1afc5e308de01cc1af841d083e171c2e18ead1f090a0e12e8282828f051c3f4856f09561c943808d51040a11bc761882f0d62148448d803511261d2c439427f86120bb20a3c56f09561bc43af87251aa208141958e7f112617e42c6827f10f2051c17e83cd0926391c19584c31125051e13f88790656224c2c685f90ef615bc25587251aa2093c72384b5098621cc2398146898712d4261887284ff0cac449858d0bf215bc25587251aa20cac13f8892896f221c10284e5096e39fc3fe44b78afa239c2b784ab0e4a35e438084b705da2192272c57d11ce139427587fc89cb0c8c27244eb840a15f4473856f09561c9438084b709cb219418487a4896f0c8442286b10a423cea252cd6711650816102857d11bd0d8e129859c840b00ac01884a5040a22042ba8d67116212541cc83bf0dee1be437887610956193c46285d50af6236429a8594840b0e6c252802b005e39b43e7857706c6124c6fe88c509561cb43598e1b04090d8e73687cf0aee1294015802f00623cec6c88521047e08143578e5b0de21d84278864f118a17541b188d8895700bc01885db09e5129660787cf06221e7a006c00d1e31041600681048903003479e4473801a297222dc00d1d7907d600681f4889300347a04443801a3cfa21fc00d1cf910f600686ce88630034732434f801a0d3a217c00d0e6910ae0068728881700346fd43a3801a0e8a1fac00d07e91006006840087f700346c64027801a009a03bc00d00ed0fe62c8834885d30fe41748d37076a34d2174c3b905d10fe65e38bc507662f0a1ecc49b092e274a1ebc5c50c650f5610081fd17690f362ed8d72837306e474781d90c690ef62e585c30b8e16ec75343b18a2e19341a443af87e20f5a1d6c30f0b51051e25e814686db07ac1b641e184be07821cec6391aa90df62fd83fa86f712dc3ab41fb8a9207ea1a4c5fb14d908ee2b3823a81ab15dc06a43418b221b9218cc4b11bdd0bbe24b83bc8053099401442b98af629d214fc5ed1d0d06562f68194852f17b414b429d8bda0a72065c03d01950a6e2f682b88527094c18a8b42825318e409442698116364a11dc55f19f908862f68b4c8427184c79c41e3801a0e540f18e1084230c441868936841b15741f04207850a093c2af865c838b012402283f9042104ae79d8d910afe0e6c27284e300023e8c1a983e107a23d1409541b581c63cd473441b38bda0a6a0c5c43f1d21041e0838bdb06f62f5a083c379070a2f62034c26300d103a6297859680fb01f47ce406b801a3602034c6170b3d00460088981157e125c54e40118022126c24a897080cf22dc3d4849911d501961f8820680b7191c1328e5e807300342e1862f01da079473c4037801a354a01ac6090bc6390a019c25d058e0da2014c5ed06320a5a009c57b0a6a09a2008c95d09322a42007c52d0b290036014800d04b63c0c2f683311c9d0036014818b001a01942ed856f01d2003c00880130fca07b46ed80290316004c007805b001a0c1c0da87b680270044007800d00ca176c2b78013060e3e32009c011001e003403285db0ade00a40748033006e004c32787591af2140c14987b28027003c02d800d061206d43c04011801a193424980290316003400886411062126c3c64011801e016c1618011002603a401a88ed0ffe3c9c15288da806b) (ReplayFast.packedGroup 6 0x4ea320c5ed1e450b5e75685c51ad50b5616b82d500ed18ee18889928c630c1c1868926812f254c04b89808c5f3c542cc45e18bc236421f1c36b0146020c1f14097812e2612316cca71d6e30c230acc6117ee059464d45f3957e3bd456045e7872a16722f0c18f07c115762ae859a8a033584771435987460f7a09fc501027e059c1ac45ad96322c940b48ae685170a2c078421397de301a082c10504250a2e2de828a8aaf1304313450b8236142a0f8c1df03e10a2e2e485cd05150ede1db8d4f17be0ed46a643b99ef23ac41b543b7876e2f541d98bdc876f0edc1dc8d4a82b7056c61785571845056e2d6815b029a32922d6c5ad186e155c62a45ad82b6334a0aacb1d02aa2c8a113c22708bd159e62a8c5304ee311a0acc5670b5a2e240ac8c2288eb11d40cf45cb980608ac65b45c1994a33940b38c6c8b7f2df40b38b9c851f10e40a9828e87130c1c1c445b985be0d122d9c4c109ad16be24d849714a1165e6158597194115ce2b98c988b0706540a2427b8b0609ea1a5c18306960f820adc15b0aae32721c8c3911931160e2c18c4b04ee31022d6c6dd0ace054c5b8411d82b2056c5c94113823a044a28ac515194116a610c8ca48b4f029428445a38bba11da1cfc39f193d159e2b38ca48a6714cc03b4557829e055461443ff87fe345a0fbc26503ed086610c855719a505760ae8b888433055410c459f9866052c5cf459782962e5a23acd9908ea0a522c2c5f50bee17cc524458384f609f413c8d04887310e4636457398be059c65f45678dba30ba284c509166637146114391872230922b1cb910296309a2abc15317250a2e078828b0aad08660a88b9a841f083c10c856a8ac3157474b445f8ac6117c2b08b7302ba30ea2b1c56302a205340aa8b7a8ac730f40a7815316f115860ad89df1751117e5d289df186d045608a845e8aaf04cc71a452589ba137c562445d87460f8213dcd071a4209ec6264205840a009a05ac0b508b9117e05c8c17022e30d2060c37307bd02d606080b488bb02d406280bd174d00be016802f00562dd21c6c3e5071a048211cc5bd047100ee01e803a873f2fec0b28c6486b305a45f4412187c60f941cf8372823b030422e41138226117208ac11b0229044e0628524807700fc01d8bec81870d6477f8267053902e608e811b022631ca05ac0b50176030c5e240b5974202fc67740b3816a02cc05f80b916d102ce5d380b3181102d605d80c3016a2db208ac121022a306a063c043018e01da22ec45f08ba304207bc11b01ed0f561ea8e468aab0a8c33c4549815a034a08fc11b023d15165f18c2302ca305229dcebb0485149605b8c088a2b2ff40b28c68869b0d34212451382d20594610450f82ca2e1a08fc11f022631da285c1150246307a146c5ed051a1742223c4470779027604e8952877f17ec1df4509966605443a2450787321da2280cbf318b605ac65344fb85be2992263c60307de125426344e38bda138c30a8f2288fb0fbc258847c830306040cb44f3803602ba0f8c4fb03e213a21d7c3af091513c65fa8c9902ca317a250c70f1ac21682246c095176e2ed41d98bb2887332940b28bfe82df1a2c0b7837287db332c618827b196103b6076842287ab17f42fc85fb14910da61c28462862f2e74672815918610b8602381d900ed013e12e804e8573067c2e982e10c690a661ea82b884072f4c14c81fd04062f2214cc29917710bc61b486c71ab10ae668881ff179d04ae182812a84e718246ff862e836b00c4017802b176505be011802504e504fe6378165180104ae0f58579027d03fe17889dd09e226bc09582b913b605bc4e7866313b20c8c190898d134e12cc2fe8ee30eda1dac7128dc9120e126423383f907da16c44e380ff097a3a4c4eb416f89e226bc09582b913b60bc44ee866313b20c8c190816f138e25640da8b4482df13c44d782f113ba17ec25a8323064226344d38ee302021dc434f816f014e2d12095c317139e13c44d782f113ba0c8c190898d134e16442598d7f0ed6372415c89db025610e44de8399092a11fa21cc4f1135e0c844d382f113ba0c8c4c68591096635fc3b687071cce115c2328319138d0ae62788dbf135d04ae25e82f113ba13c44d78323131a164419089a7062e273c2598d7f0ed637243b687070bfa191c4e38a7b07de04044de843906ce0ae40958d91026a16b218bc4b909421dac3ad831713b613c44d787cd03ea123418989bd120e3c144cc44a185e2277427889af064626342c885a11aca271a18bc4f1135e128418b44f189e215f44ed447584ce0662006c17b02f213cc0068475090113ce0bd8179001a39c2278c90705e227742788d67139d0bc6178832b13190bc61788f2713ad0bc619489a7034a12fc4e38325135e07b413082f11c0e3a62278c4b30b5d13ae13182d3036513960cc82db0a25130e2c78ddc8957055c5d14317862e195432b85bd1dc112960ef81e50365094612880ad08e708342cd446b85f63c4c2e6845b84e2116a233c4b308f91146131829681ff17f430484670e720fc401a82c30a420a9c07f8450886b07a433d44318b1a15121fac1d31b350d7e205859a820b18546d8810486a315e472d86f9012a35ea141c63d143d08161fa835080ff01fc0a041478c0a3c92025c2050afa051c1af804b119a178414188f306561814401846f1d5e)) (q (ReplayFast.packedGroup 6 0x48c171804e867b0ccc2ae42e380020d5c1ac82e3067a18dc7c286290b39013e31a8521009e1cdc25b83d50ede0d2471d83f79552289c3ae89ca809f20745598ac115962b3452c8a0714760fbc2ef804e8247186c21f86370dca12ac33387750e1a04c409183691c5a333c37b8cfa826300041ab81311f0a18a4769434f8bc60f1c3a78d170c7231ec31b85c307ee0d3c71b8ee71f460f8231cc63500123e8c06e8ee708b9173656589e3059628ea2a7c49d0b9914961e6854f01fd0ae615c844388861492223c48b088e18da292c5e3078e303c761806b863e0cbc1ab824f0b3a0d1429e862900d605bc12844439d960b7c31a80090a7a03ec221840b0b760cbc12880ad18e208f215cc41509b212742f183c7095a13f424986a30b9a06e6607832305721ae40dc83ab152a2a3c5218a8d143226ec4f8825d079a06940f4867e87571ae41d586390eb2354429246399e0a0f34514452588620f542c889f8875715d431c8525157a2ae451789d513fe1b9c0c4818d079a163c0f48d030756373a351c49d0926136425684fd0b9a19de6078323025319dc094856f0bba176c50d456f8a9a1d642a789b907f2262a094ca8b148e2a64510856f025119de33b85dd0bb6279451983f9144519de339824b06220c3c35983f9130d19ce35d824a8b9b13f42dccc0f06263ab416f8a0b00b22f022acc4ad08fa11fc1cc84bd1515139e64f8ca1076a2e22272c4c109b104a61f78128857716341a44289800204c414482ba89c32a945298a950dce04046418c81076a2e0a25bca5115462aec4fe8dc3096d11ae4e689c31baa27521f5c67717c90f5e1d8896d096225d21d8c4b3096a258a1c0c4b30eed0d66198843e846b32740b38c62844f28fc72689aa844b0c4c2dc42218be217ec4b441f79a4e07da10acf79036e04fa0dfc5bd07ad06de0868d97021d01ee232807a824f3c3c1ac40e581ca0882076c3150ce50346323846a80b313940ce403f8bf60ec2018c22702b500262f180ec800300c40048001006315647c98f691efa1652001c1b3063d00067b784d90002218c06840019ed6156400080d1181e16547b48f291f261734001807318b2001619b82968003049c00280591ed60e04000835309c2139c3948f691eee08d40db803f1e5a303c73b80310e5a2b6c0e48ad880b303447b585cd09c215642738f69042a3ddc14b85951f26000c039805901fa129c00d822480b3156425380e0806300c40df81770d4a1ba41f5872a8063000401880590d461c141f58b2e8e5b000401886a3162d06fe59381bf1651049e093872c870300041bf838116c11cce0ef82968e5b2cc408c8b08807f00fc01e8b0c8e572d040df8b3c8e532c6c58b4051819e0144740415582aa2c62391c2d108a10fee23086ac87b73e8c29783fa831f0f6c0c7859a8e2713d42ce470f839a091c71482c88e13106c71a401d803a008460980ae8a17142c66144878c42338a046c08d090e050a380c6ef0c423502045c59301151bbe30f861d1a79059664e8c6302ca2fe2020c041007a319a356c59d0bc33c242cd411d823a30a20e3c1cd038e32aa03fc0dd00fd12ae6688ca302a22e621e8c33b0d5909ce1e8839b1586178210cc4ab198500e6304844d0432113c024827300711ab619985088297052c651466f88ca13622cfc59f195118ee5488ab514de27441b68a2a8b77157c2cd45a98466166a255cb9102ae309a15ec2bd16ee12aa285cc9b02a22e42255c4ab19e50ee60988f0a823f142c08f428787960ee431342198b6a16ec227415d8b5208640ae8c9c823f047c1438119182d01ee1f8807b0e65052e616814b173107fe0ff8e148a671ab4377863a8247048c33745318a6214ca37dc38506fe3512255c4ab18690b1616281ff19591bde0a88b96832f077c0cb43c5881e113a028c0cf00a20f1237ac12f1c691bce4e88ab505962a42378ca370622266a31dc3090c751afe505819a8d671afc35946ad8dde1ab450a46ef86160c0418789b48d9f1b3c4ea46bb8d760844187899e8dcf27fc55e81a514a51b960518c8f01491b7664c8cbd02a62e3a36cccc91936054c5c846d78c321a2a15ecbcb057a33ca36ac2dd0e211b4e1b5862707c51b3e04a8a948d93137c2c782828d8f2abc1638a4c8d4f17ec35346c58baa177451241a38c06068a094c60302511afe187831113290f4e2bf83d28d4f17f435346bb94760c2c4f146b986220c3c4cb46b3944e0c2c4e546af8baa28e42ee8ace8d5b0c04182899c8d572afc7798ac08d5308fc2cd46a78be2292a34ac5f10bf6299a348c6631541181e29586071c6d1a3e33189b28d1b198c54340e980ee102c0744689881e136231fca8700a62902094c5dd061e193c09487590aa234ba0eecd750861004e29a801303ba18d22a9c25f0bb218fc2a945638ac6326a341c7591af23932280c5010e8514ee0e6853a8d03216c7ad44759ca20f821a6c9b115860d320ebc1d71b490a1e285811f1871067e23a8287033d19f6016802b16f107760ee8196858b2de41628bb08cf7077c23a45398a7214dc03b462b87260b8215dc62b0c521742072c0e50576043a33bc51317cd19ce0f988608a1f2eac2878b6e8ce3093c1a2466f823204946394657830637dc561441d8b86107217fc953126a0bfc48546558bf617f449e4645930a0844486413b81ba) (q (ReplayFast.packedGroup 6 0x1864274851c830b0f1c20a804d016619dc0dc40278702009a0c0ca9f1582278c2ac8399012a36ba0b1c2df0c6a3ab416f82d70b8a0c6c0f881b281d30c4c14f40b386260b5a00ec4e5093a0072027cc51009d007626c84bd00390236331895c803b124c00e80e90166257c4b98399092625cc256896b07de11ec6e58771130a0884046809d02773b8c1938920811b124c4b984ad12d60fbc23d8dcb0ee21c6c71d8985044212b47718c0f1242242c09d808d049e25e449a8eb50b3902ce249801d01d202cc07ac4ad181e03d4331813592e225443aa8908826315dc2ba890081eb260c4b0897512aa24342ea8307049502ce249801d01d212b42498c0f0276023407a80b30cc604a6484830d126503d624880f501a21d6438a866312ba25c46ea896882130c8c1b7859107a90236046818081d3178c1ab80e907e218246e08739051200d207dc63111fe0c0c47d40e981d2110a035cc0f00d503a600083570bc603a41f886091b823cc439c40e98bc60f1c25680e9130a257c4b9897d12d60e641f781dd08f503d64b0897512f610b44b640e9800213f424885e3078e0d5c2568ec3181e16e4191834f06de02cc2c883d50ed637243ad80d105fa10fc31b81310c6a06fc1a285210b260bec09a85690d9603664b3896f14f6256a068c3cd0c9e177449740b392c225d44bd896d121a176c10884768147274c6d189c0803b38e400e408b952a270c6d68558809f3de405180a5027e006c0368108800b00041908313032a0994789861905f611840024027956612c4560401d981e127426c804f0926009c24284d9095a207400e80d10a660c7c04580b30a6603645498a71156e28b41b689d281b303640198cd10e361c7c71d8df50e2e2a0453c89b50c3a1d72059c66301d218ea045c53301162b3c5598ac114762a0c2fa83ef0aa61562045c31f0a661abc0458d250165034626c84ad01a203ec13a881d01ea036401982fd0e361c7c6e58e3b1bea1dc408985f11dc604a40298305044e2644168867082530bf45348a6114f226d44f6824f0b3a0d14290845905a20a0451f81fd0415044e540830513c103d655f8a7113a617c43558d7d0b220c9c4fe40d980661c6c38c871f0df21a6c6fa8717150229a45308a79136a1a541f7809505de13742eb8e210cea05840b1817502e6036407a868707d103ee07d831106121a3a07fc263058103ee25680e90cc6274455a8a6f0d060f32074cd830e2e198c52f8a67085a29da068c4ad01a22a7c5598ac113c62a0c1cc83ef060a07ac3b440d1895a034401d87610eb21d8c72d87151af21a6423580d10ab229cc54a86cf03d635240b186691aba294c077825b030a0b440d9403b879a00ec07f8579153102ce06880b30d9e2e4a059c5591b961d8c05940d1862226da059cccf199a2e4c1e683b5153100762bd8f730bd2166c14280e10a6e102c08880d10a660c7c6768ccf0a1212ac010801d0df6394c05983e90a161bfc310870d06d1034607d83d08077193c1e685d51591009e24e804f0276009c0c080d109b212b424980e90aba167419085210ba604a47bc81b70dca029408984f107c214541cf8c45023e3b640e38dd706fe00ec7004129864620740c4819115262adc516812913a506462a681a30e4a0fda074c49d009e04ec013818101a2136425684931a4a093c6d3833301d1062654f8acb13c628ec094c09503122e2a074c32101d206ec35380331b961dc477189f313d226441658a02804f0344027849d027613642498c51011a04ec7428026806711fc39e83991511009e3a7819d09b212b440e80e90376009c2cd832102520c8c2a681a30d86272c5268a270d6600cc55440278c8e13641908d170e9e355c127819d03760cdc01381a30b2604a4359819083772a4c55b8a2d0596274a0d1c3ef08fa0fe438c89e91406068c4f541918dde1c046a341299bc22b1c54e82cb13c1009e0008337049e16541348521004e037439b82bd096e0d243638a2681d3173454f40d1893a1364256804f092603a409d818101a20bf4199859d0b360c8429081290d4e198c191856d1bc239bc3b087591c7635447718a010eba263a094c6af0115034619080d10b3a0d1476c83b90b4d0346249849d141601640c88321087e0c8c25682591a4a142420d80db02520d6400086470b2a034417b823b0a2217420c8c6bb0d5e0b8c692808a8303099418982fb1416001602c80050b7504ee000864709b215ec2308f730bd23454282818f0a6e04ec676818114160cf42b5413b8bd2191c07c82650642064436b845c81d3191c24e84d9009e124c3a78d1718a20ae40468e850755022e256859d0b3614842b6864f0ec21d6471d87150ab211ac55c875d145d009e00082590a5a022c2c980e90276009a094c19d037604a21d5c323000213643a7819d05c6191c25683211aae075c09483590b2a166c134852d08160cdc09d43598cc6378418785dd0de6092c2b742e38d761abc1718dcb0ec61492171c4ad0ab211ac54a8ab9059628ba094c129075613843318a90811b00043a780f904ca0c84189808d1dce01641f0810b052e10242c183370c3214442ce42b9800215ec2308f730bd233b40c78fa301f21172027c357009e182471b8a650bc60fc4091c2891b81013e2218c0f093a0ae4249854f09b20d3c2f183c7095a13f47618323088e) (ReplayFast.packedGroup 6 0x248c005891706ee3cac3c2837d086e097c397890f11f20b4402981a2820f002c48b83771e560c7448884c701422452005c00b097e248a005c37700162464795831d0966041c1258717122a198c6fa857f123e1dcc76b84311239041e1bb8f2b0606243c7598f3680a7003479b400b86f60dbc1bb85ed1d66042448f891100a612740058922819f041c12040b38166044a050c4a70736042c2bf885b0b363cec06780a108e205e4715410b8736129c1e940fb81f60bfa028c5bb047900ee00283290075013e26481a68077069c00281bb08e21034207840308da102c240832108da1924193859b181e156c028831f04c6138c25286ac800b069c264803b064a12740dd8471094e1034207840308da102c24080050e9e065427c83130216039c30c8461181e0162002c55d064a191c10a80ed000a13e41a282f300d6186428883de807712740d384c90376124c23884a7081a103c2368145081604d401d8e91027e0cbc6f181cb00de074201dc2850af6156c19584ef04521204290840b0aba051422b8e91009e15cc05a854907be01dc0de852f03ca091c30c816f068a0454360868b04ea0bf4390825b007619943af87590baa16143938d790c4a1c3c17581c714e504d67488659065e120420582850ab613bc11486590aba05140278573016a198c2a483df00ee06f429781e5048e18640b781150d7a09d433682cf0ac60f5c09a41d1815e007c0448a108397179c35641c794c629ac2588dd51caa0c620ddc46f034d06e61fa82c0835f15ec7b9859b0a6e102a093c3fd035e049a0d8ce751e660dc40d883fd074506de2fb8e9a8027004c4a441a78952000a017ccf5005d068e1298f58833f073412482cc833b00744ba419585ea0d120c8cce10c42332a000c00104e5063e0008708831b000437a41898002067a0c3c00105190616000820e83030004320416380020a2a0a5c001052104ee00083ae80d30004034412980020f0a08fc001055d03c600080f0821300040d3410780023a0207ac0010395039e00081948103000404040e180023dc206fc00101cd03660008da081a300043a9409d8002037a045c0010ad501ae00085d08007129c001401d8cc625c2001c4e51c72000a009c93b00a62572001c01d0026000c26c849d092612b4035822101ea257c4b9896b013a0fbc6e98dcb0ee204ea035c0f51309007671c801d0832105c00983c702c610540354013803a000c009808b09b2101c249849d095a12f440e80d101b2257c4b9896b07320fbc6e9871b1b9638ec1a98c0f000a242c49a85791ab225e41ae8461033a25f41b7873709be10d206cc0d1181e0014331897112ba25a449981290b4503464b6898512c225d44c185d508ee303c002864481171364000801d080e105c25e84ad04d6127440e84190006124c0b180e10116257c4b9896b128a24d42fd83ef04ba374c38c833f009a25e2045c003003a004c000849d082e101c13584ad097a10640b180e106a6124c60783c70116013409883230abe04241b7876f0ed638ec6f88dc90eb6036406882fd0c960bec2e28e370a421ac4276894081c320744b6898512c225d44a389370c060fbc6ea85dd04ba1c646958707067e25fc219897a8027004c26c4033870a118c38580988027004c00e84bd082e101c24e80328027007420b8419093a303c009400389b2130400140b386120c444d940a386ba0662045c00106ae0134045405180020d14156832e8067345c0c3818906420602009c74f097a058c1e3801315860622001c00309b100be00f8025074a1002001c4bd003a00cc2428419181e00bc2ad85c9050a16542cd80e1065e0e4c0f882590a120b54001402f981e106402885090b2e052c18f838501460cbc114824f033a15242ce8657072202d401181f1021e00bc08f80411c6206f436a81c6814709d40a582d104c606cc2b181f1090e19ac0e8859e80a300047bc80e100a2195c106408b9c1a063c1a54033803a022c05184bd082e101c20c849d092602cc6078321103a12b41a986a70302060c0c48107064600cc4e98abf145a2adc528825d058e0c2c1784033806635d477181a313ed060600086470af611840c78ac30c320f842e8856904de116a059c3530926303c54f81810af2278a051c0010116007420b840708321274256835309260f1c13584bd009a303c0c2873b01660c8c39b8eed0ede1dac71d8dc90066028c5168d59156d062668b8f150b3a076c23a4185953e2b2c2b88180811712f40454107862607dc284408b893a007420b8407083212b42498c0f030a022c0c480050cc6064408386c50371041e19185fb020e06da0c4c40708321d3c68b818d01d2062416e838b0816195a0c6c18d0d8a1acc33181b9950e092c550418d864206320dbc9d1145627ec51e8ea0831b124c6ab818d0cc606420c6c6630319067612787130509064618786f0831b314408389d1149e2a4404a81011d0a2e12083c54d06921d642a1858d079a39bc51884611469022e60784ad06a6041c00286bb0d5e022c2ba86730c9e1b3c4ea8a2f0ec206341a886f91cb62ae40fd857b0d520822083cc0f0e9e345c6288107030f0e2c1b984610305041e256835303121aec357808b0aea19cc32788c3117e1b3c4ea8a2f0ec2041c1a886f9030e0eec1d6817514fd0626000831306420c8c0ca810b03ae)))) (q (q (ReplayFast.packedGroup 6 0x58a05bc019027a1f1c24c8663016d02e60a081d901da0cba05bc0490fb21f1c28c80350fa60aec3e24063803217f4256813d0622018c10384ad00321fcc400824b009a176c3fc4063827a00641888ee303d21dbc72d81dc808f0c840d98857016e010c022813f095a02e40a481410032011c0308063064e0ccc19884f10c2a198c30f880b0bc2172a05cc13d0292050400c88f111ba10c43b58d5f064e09fc40040b7827a011402182a10032192402f80170c3603fc07e831f0a8a0b6412981f901721854278819f02ea02dc5f941b3828200640d981c510d2198c43841c5827a010c022830902c906ce09e805f002e03fc07e850902163d6a0a0c4c11e1d00660a08dbf0282006434080ec803305041928141064223dc0a08323100e071447585f10b221f7402480470032018442781b30a3a075c7198f470a4223440cc88a70b8a175c08085a10ede1db43b58e3b1c4a1c9c6e4875d1ac6209c1a98313052e0b0c15386250b62115c0d48493093a119c45e41b38fba04f402e80151b12011c0218045036507163ee813d00ba00546c4804302820c8c0248047008a146419081b38366216c448809516d62e0c0b58b8d177e12e42db41418afa05040f787dc8283081c0a0857d100e012428c88e30b1e21b40fb88f70bf223dc403886d027a0cbc07f8827060214042508517095a229c0e288bc8283081c0238017002a010c03080630afa21b4475880703e21f74129814103ee0cbc0a488e303f6209c15b88d10a82148c2e58cc083f723ac47b85f1027a012402183010a0212b41f241f790b20ca44718363109e148470c41f18afa07be1038807027a0054436830503da005c0a082ed0dc2396c0ee885b1121077609e805d002a07e46c480470086025463a8b6704562e320ecc1ef049a197207fc60b01fd075e02480470a4e14720d9c80711c6069442741b1892a361207fc047008a03fa0b1c04300920f841cb885b041a221426f858d08620a14607876b0fda0e743e040ff85a603fa09ec13d0afa1eb209ec049008604f41f2415180862d120a4c049008e0aaa09ec13d0f6205243cc803502a105260218b450291054633187a8829312b409e87b100921e7442d879514f6372c33187710f5210c428c87a2827b005c00a83290f1e0cac0058325028221643d181a5008e011425f87990202317209ac5cf0b8e1c8c16881630365041664d8c6102ce332a056ced5072a37640ec86131b620fc422a812d00ee0f940568104825704d40d841098b22168201bc037146e37846d940379b76042451c8037143a39fc4f38591027a284c2598341025616ac0a8412b8966391c28b876b0c9a1622084c329141a07740eb403787520524512813d1426378441084bf1472166c01b824f04a628c44f3899b09ba16440958307021105266f08149147212bc2fd81f1143a37546e587711dc60a144f341f19b9a052451c8e7f07f2279a0a4cdcd03ba04f45098de907de09840a4864b0435077625884bf1449075e09e8a1304c205462b28932809f132c027414d994e33540a6815118622e7409d80d9027d037e06f84451d2107462f284eb1d5a0d5c0b141c78aa21e0a071c0e31d0506a62da841c830b0374042c0851ace050a06bc17b02f201da032c4b101ad00d60328034824711a4032863506861674032c89d0c12042c1ab8a650246060c25e806482470fc42f186090245042e0858357010315fc1cd8d91010206147a541a3822a3642001c00309b503ee29980fa82df11c4236840a8293180c0d440df81be365208ac25906560cec25f84c109ca3c9c0e8838c800b05241998329064a0cec0b78005147e114c32885b50229001625f80050b6505be0b7833715d505be0d18d8f02de0524194833b000a135a0b7c325166a1834349860f0bde16d419b833306560cec1298453136a2a044f68a6903d206942c7810102de1adc7128db90552187c2864149864a052442b41a38cbe2cd20a4c33706660cac194833b038e05240d18f7b109d068e1818307101e068c3dc414990b2075c0a48303060e0c2400581dd1042068c3ec41dd847e094c0f687d30da206942c7816f0d6e187c6b4414983ba05247bd880683bb3dec471414983da09840d2858f0291075e13088590afa075c4718807034a163c0f6814982de052435a41d78612002c184860503da075c30081a50b1e05bc35b8db90a1a14846db41d790b21e8a0e3c04506760ccc02184c1042506ee36d814a8343069c269416f9c7e0d1209ac0450ff5044e06b857d1511035e0d08a5b01ae0c244ab40d782de2a2c08981a114b605bc54583291482098409a86690dbe38943708df101ae2a1c7528f27150904d60b78a8b0342296c0f6811281af05bc545860509f6068452d8a17060605bc5458b8101ae3c9c5438135148106860b78325151505be0b78663082a2a1a0b7c87702de296c31f800d03762ef20b7ca410bfa21dc60781c7047e093c12c825713de05bc7718663095a2a1c215844882df29044dc81e90b221dbc6d5822d034206940b78a84838f0c8c4f7859d0d1a14845208877001a06ec29584d7150a12b43a3416f8a361a3209aca8506560b1c15289ee822b28140d34113865627ba084c7171bea1dcc259800b0cb63b8c1a085070be22572083c32b0015014e0f685ff034a151a005c00b1ace2462005c1070652) (q (ReplayFast.packedGroup 6 0x2140a3800f04ca16ec17d864701e22d140124045808602e439940258b3a345c2208472801f09940a3859d0b760bec2ae85ed0c8e00940078da909ae100c68b844100d5003e0ee82651b32051c2ce84a5064a11942f38139053a00540078c0f03ae0fcc5058058804b0c8c0618147064a1194132859d094a179c6cc813903ba058c00a800f0b86147c356400f84ca129414e85ed008a10940078c0f004a13d20b1c55d07bd051e0b181ce819b079439940bb870a380204fc4a31a1a09f469f40678052030406681f30c8e083c69382fb0b7a17140c68067013e007c0a380750336064c05d419b80ea07cc17d821f0b0e02ee1b280ba828f0304033802903e6083c17d85c51a4e191c2de818d06463d9c7898147043e161c05d81830419051e066809f003e066c108814701ad084627480ba80cf00a40f9820f05f6171469386470b7a06342e78e1d018100a619c8137018203340f98067043e00a43a88f890b16161c00f801b05f6120c07e84cf0471019e06080670b39083e06084c50c8e0364313406783be019a105cc931a3e0a8c6a14209944e12d451d411d839a070c68c40658412019454a40c183e6088a038ce6900e20302045cbe50a262f840b383ea80630ccc01840478c86022a018c20b0676094c08e8031026611b4023420b8676047426d414d881e0502090c5ad0299047619d81630281004e0098960802f0cd400b841f08da11942668137067615f411c859d0aba35dc08e814502f6010c191852f1e86048208ec33b023a16ec17d411d899a0a1c607811c802f107c2368237047217b421285c7026e05ec02182db066a005a104c4b50225081e00681ce838300340e041fb83f608162be8aa283f72a9425681f9001a1a420fcc03b09ad07de0fb84b3096a27120fbc9d5096227320f8c1f1034624320fac663121107c6085857d1212198c48541ef810237ca0f1c321128d0006000857d1269000600089370c92198c0d7803683a3198c01b40018002359c4964001897e24ac3218f270652249400089290afa2e0449a80370baa131c1928926800315fc00041bb82f205ec19d81030b3906e60b8828e80930b7c02481b9001a0d120dcc229062606e42f68e4103c506e67598313170208a4295832f05be17b41ab860b04c607440dd81b883a3182c0e841e397020cba0eec049044906c62ba8399036107062498bbc82fb05f40e041d98d7619120a3c075028d075e15a83fa81873b3c06140498676096412b8048839f050426d41c19272251418388fc82fb05f41848df882fb26841888a3e81db03b426841478bd20d846b7826c823b14cc77580f3823a334a05dc5bd043902ae4a684b10966255425f804c80ab1c0c02a402b80562c8c06c402b973600ac591817d027631b401e80bb019204bc0558cb301e632f405e81c106720cd46648cd3022e0a8c1008147195e073c11480af003603f413a8e88839f091412183750d7a035c33681df059a187c67340f3867602ea055c33b019204bc591813b18da00f45cd802b197a02f466d80ab19be06cc673838701e6045c19c8cc8815700ac591813b18da03240978cbd017a336c01e8119070a03cc170862b071e335c66c83b5068e02aa079ccdb197a339c0e78e008177136c0eb8cdb1736329405d817d0826335c1bf83b507ba336407986ed0dfa0f9a0ebc17d164604ec2e041c5899a28420d9c39505c105f66178b9b01de02440ab8cd3066a05620a3c1c302fa09dc2138a7d0591028e27b8e76804b0094051405d87e204ec1e240498092050402e404d8afa25ac0d9896d12960714026814712d107162be896b12960c1c6078902828f041c194893d04c2140c37086df1be238947528f2712cd01365f5804d028e068c256896512c6044c2ed824a836715f44b5866312d206be006800388de000a0d4c4b10f05069e25e8ef683433c44750419f83520b02039c48b1d22043c08683bd0842107c01180731d190016002859a82eb0ac422841438c2e0602007c00f028505be6f88dab0bf216340f481a509861ac4118822d06ce1484053823f041a1662095c4bd0256013e25e804e815b15f44af404f86e202b200ac015009d058e00a816e82a300540d04003802a000a06bc01501ad052600a81ae805f00540174143802a0d7a0a0c015034d00ee00a803a827b00542984103802a14e207fc0150409003600a800c81db00540f140b9802a040a05bc0150901024e00a85ea80ef00540fa4067802a024a031c0150891018600a871080bf005421e405d802a10ba024c0150855011e00a840a8087005403b40018102000200cc15905ea117a00ac0430092005419d8472802f03c46cc4015802a005c00c81510285011607383210c3100660a0813d00ba00540218045008e006402f809f112e02e41c187e080bf01740a08019008e005408580631b12017c0308e7f1e01018609e84a702b9017e478885300be010c022806105ca20ac163861480c7017c0308141008e07641978d27062a094c6ef4019808e006403180670216198c4244067808e018c0218045027e12b400c813d00ba005404f88330172126c3dc84390cc60c4424e88491076013412585db1081018e0218b45008601140318067094e10e2033c10b00321924331806680c700640238043008a005402e809f017202dc09f84ad0cc60124031888b0a32) (ReplayFast.packedGroup 6 0x35c0a8403f8b3a028c2cd402f809a303c017803f000a2434010872f00421b8c6e5804914f601ce05089608093359c4ba403f805e001401f8d670246000c04b804900bb0cec0a340498b3636442b6857b015a03941cc84dd00921c6c0d44049873208bc038403f9ace00fc0058663000a39fc142857b000624244b8895d12ee0c1c0f3403f800a16446b3805d009200fc482405d8cc6070401f8970809315dc18385910cc607841e08001009225c4055805381422572017c00500a60ca408e832b001607b401781230962030c34e8399014e155c0564053820e00bc08a8d9106520014029893f127612c40d88c0502f9014e11486430852001403984ad0962378c02e896f120a0c1c0294073828a04546c88329000a04040f684291a521a7436f86e3014e389434f8e9902da08ac0b8800700e613c2002c00508de081c002c9510232198c4aa81a312920cac00583291272045408c800509823c9c602802f04661a4c47f894d014e137c2c781a50732024a03ec905023e125403e403d838600f2055c1eb0aee0a0c24a86e10ec2398c2d280d4812325a40938091095a03446f18661155617bc192861114ce292c1848e9d0dc236ac05581ed0b1e06940d5816b0461034604880d1156102460938091062227240188c048123049c0488171007603ac76d8aa081d703bc5338127093203ac055c0ab13e903be093809102e200ec32380bf0d8a359c550824b03de044a048c0ab0122049c0508031180a16a40fc855d0b3a27241f180c902f20f7c50783350405024609e8ab113ea049c00a84b915421264075854d14ce1a5c3ac816102be0f3404880ef154e06ec00c413d898202ac4fa86611bc60c943088aab14ce292c70c803101db14842ce40ab8646299c055832b156102ae32c80ab01a3359c01940ab824e0c2473f81130362359c55040958932290a049c1e9073a194a046c2f5001e316203dc09501e101762c0825501a20172032c0491de10116055804480070034001402383a203da004c17b08de133c209807b0796019420284cd0096122400483d7076e258404680ac801304bc19d859d099e13340258de30cc2072c00481df066a008a03dc4cf099a04bc025809300f50196267833b00ca104c266828680cb019403dcc0f1dd5019619a8405025e0ce424584cf099a104c236846f008616ec2ae88610b3a14bc24481b303be04f40898065040601ea032c405099a1574244812f00ca1984011cbc101fa008c0e2406580ca009a03dc0ed137626fc33184990962270c105832900f504f61db82e9034e07dc09e83250cc205145e080fb19a5069e04a848d053207f45e883b31799017e1f2823300be26c202ccb9d199631bc02c8cd4833708d466a40038afa000a0ccc57d0411064e2be8f8682fb15f40be40978afa025a059c57d016503ee2be80fa830715f40ec40278afa009a0bfc57d0be505de2be86b282c715f436341438afa16ba09ec57d07b100462be8010825715f44c041278afa2aba091c57d12e5047e2be890a823b15f44a2411b8afa25aa08cc57d12a5045e2be897c822315f456740f98afa0c7a07bc57d145903c62be8a4481db15f44e040e58afa25e2071c5bf1711032e6b383d6813f027c2b340bf8626003a058c02b087102662be80991356359c4d2849911f902ae0d38dd906e212f409340998afa26ac03d89ad0cc606bc4d4407b91fa0c942be817d134226ac03d80310baa36444d185750c9e1d646bc827f0656262202cc11700b100f601e81170aa901f60f8890080f72e044d4405d8b2a3a541f2404b89ae15740768e50806712d425981fa804b301477240218afa2612003c0071702001c00a80250cc218446c7849d064a051401984d900420ce46914033899e3a442b940258952127400a80071bc619846c78c050c220cac192800b009a12c40558973127e24141c4896e801307940e54007802a1274004859d000e009419c81e50282103c201840d0272179c02180b107ae2d2c6788c4f023605dc07b86a104ea1a141728099023e3222012c007002a127401283d70642051465f4025800e002400a849d07ae348c01084cf1d220d1474285728043136469d8ee90c4232244a1810112d1001e25485bb0b3a0054253846507e213640bd8179067206ec01280211dde11340c18a0f00f60cd4607829718b203f417d80fb000d008606d8e830046008478a842301f20a6c000833504f50096254801508ca13640bd81790b3a0fc430b844b141e16ec25383390b5201f41d3859b0ab60c8402e8181063e09ec00040098952000c09184a90006002420a8ee8801312a423780031ce2186c00a849d094e00cc0bd813d001201f40124033822204bc1eb8c4f1a7234ec0198c88804b186c025846f082a0ce41eb80cb1a7234ec6448d2317920e1408c80bf1c0a04740e48d871a110026254800308de00541f28ac31f460e3c19c8179066a008c06b81bf001200947a440c3879e37ac3c1402f8976378c01740bd84ba176431e85f702020fbc0db86cd1b92071c71740b981c63db40a8408589163b3c07240758876050a038c327001500be19584bf07420f2401780711e9d016605e82010a75013e0bf81d307ea37dc0cc4045897a04ac6ec8371009e39241f2844d035a0542007c00f039d009603a806f008a1292007c265028e003c2dd82fb01ba))) (q (ReplayFast.packedGroup 6 0x3418980010bba0bf46b383b106421954723876b01421d6c09886630c9e0704008400d803a00146b383b1005e0c8c190800b0caa3b8c3b68e25001a02fc03480010586000c33180911b6a250a006cd67001a00e4002833902f2007401783210caa0ec4191800b1dc61dbc71d8a0b00ba05242ce803f0a42015400086630eba25da01cc005181e07d200ec039003a11e4019403980ba119425e85a9039e001c1918f42803b00146b380350039001600f8039000a25fc02e8df712f6303c486803b0052000407681a08053017405f859d02f205ec014403b800a25fc022802e8073359c01c8974800b359c4ba8005007312540394005981e243401d897b007215dc26f89830baa359c4ba803d0016163c0f480a112c20e64364839d0ec21cc406a877903c6001201ecd67064600cc017403b80ba3b2201ccd670126019400081c10072148429a853f12f6068448680490d7e0a4a01cc05d0b3900ce25e8032806f303c054403180ba004c32382f901ea12f400a8d17180a31441918067003205ec7a1803108e5006e0a2801a80670514003401f864a007a016c143012a03c200fc01f028a130400340298a5e14b4021402396fe143c0b3816916c9007e02e849d0dd6166a003ce6b0036001c00f83350b8a004c17d833b0b75007e003801b066a0ce45e0833b02f605e42ce855d141e0f7a003c01b066a0ce419d817b02f2002401c801f000e17b433085bb0b3a040c2ae802302760274204844f094e1064073818100d6061c01780cf065e099c0148eeb047a023c26a80fe8047366414a854b00b2173c2778188800f007c00d833506720cec0bc80090072004c0c78325006e001c6708c2d198e334413c818300c612cc011400780360ce419d8013006e0c8c1908325003e00e40bc818f066a00240038ccf1976330c6148033018a049431081cd005a018c47780ba800f006c19c833b002600dc1918321064a007c01c8179031e0cd40048183007600cc65f80071972309425986b904f203da01dccdd185633142598279132e03dc188800080673c4c06283850b76167417d8e73032e09c47418eef006630c46378cb519960fb4016803c803f007c00dc01b0073156c01c401b82a2006c09f8027002611941908e90804f04b42f6804a8037054400d840f09ad006e33780d9012e004c03680e3004e01dc0cd801b00ba15cc0608201023e01f401d85c0804f012400980e309b20c84192833109ae00ec08280990c5a009c0cc849f08de01ec0b182c7096a044204cc001023a0b1c237812a80db025c0368012812f135c06c849d03f2050404b8de30cc22fac2e281150b3a12940e54097804e18b405f802e8097037c02582bf029501b6190832300d90226190801280eb04a46e340718c2a036436c406798f636f40ca404986360122025c5ed00ea037a024c315002500e602e859a806f0c54033806880272ab401c8013006e01240258141027201742f3859d03ca13e406382b3027d012e01b81d500d101260ea80488073004c256803901f2085c6024013802600dc02581d50a11012e0098037009607540ae4039809200dc01c801300e2142404480150241022658e80d880e30124025c0370299012601b8039002605740ad81551eaa03640b24037867600dc03885a8806f0cec01b855b0b3500de19d80490112133c0388013067200e406c8335009619f466882191976188409281cd006e16ec2ce81bb199e088c06280bb0cf60b143eb40498112133c03883390c6a14f429f80488113007c038c335001a0cec01c8015099a0ce42ae805307a628246618cd319a21884008405382f6303c05080a48027024c6b3809900e20674002800100e20c0c2ee80990126097c009800b1ab637d43b2808900e6198c0294013800201c42ee8005060638f46fa8765011202640498e7f064e004a038c0991ace024c002800104be048c0958021012e12cc2f88eab00e1026625f802e812700d401740898aea3c32043c34b1c120d92036c10d021e01b427940818b8604d2019c659006501a602e834480bf12d43018ee30eda38943b78df10b2204040d286b11d7e0aa42d88623077d016676680e9065d01561328296804b020401285a8803703640cd801b0a11012e19a8029803604ec0cd83391986133c65d8cd10052333a00dc01b09ae006c344401f8012134200dc0c9025e007c07e801b015e0c8c01ccc0f01f5007e17e81850192007c01c832304ca021c057401f81920cac25f80af003e022401883de807317b413a82fd030a032409780d9067200246b3833b0276012c30d80390c6a18cc7688bc1065e283c1148055032600cc02c8cbe80ab15841ef404b8012303c05981930322198c259803300d205fa014c385039a1884014801b1e9209d43354029839a0324057822900aa13fa00bc33505f500262678465001200a40178017082211b406b84cd0676012c2ce852f069a0f7a014c465066a0ce400480e9067600a4192864702f6133426781370bce035c0498017013202a47758f9b01b239ec789835b0036017a04cc4cf026e0ce419d84cd064a00a400480e90bce035c049801701320ffc19d804b03761c4c1e9862e813303cc18b8183096a05da049c5e70002032c05b804b03be35dc04f807d0da6080a03dc07b013100c6018817907b61672026c35502e900a618a80288093) (q (ReplayFast.packedGroup 5 0x3c00681db0b3a13e4034400d80060054004800701721c740a0840f0116084c0ab802300ba0092001c00700060374008800d129d004600180070012004403f832f1d8e01442ce80d3039e04cc0d9401180060036003808d0266073a001c00b000e002402e8195017e00640018ed9006d002e5568007981e002c19a80068017005c006800900ba004c1b5855d039e004426b84bd03161514058814f1632316c00e82e70015004e006801102b1001e00680070a12004c02e83391b320a54133803e800f005c0098ea9000e3bac7cd857f0106011c0048056800f001c006801e802700340098007000a007e00a815a802f01742dd400d801a004600a8006801b0044029800c802300346078017002100762bf8074802f01742ae81cf017e104c78f86e4802300240068c0f06d6001c25e801f065e3b1c73f80510b3a02946388250801b37cc00480db001a0704058833b0021003600480db00ba0034008c007097a007c00480b1005616742398c7100a20014197400d80ba001c25e800901b60034266855d05ce002c0088c6b0012036c19c862118c1003602e8007097a002406d800d0016073c202855d091d003662d815316f9002e004802d0202044c24b849b040900260448321001a002400b82d1001612f4042801502f60cec767812f04c61674066806103763014026819e802f2ab4003400d80160b44034400b866a002c6b383210035002e19a801509b60c9c02e832100260b4413185ed0092002c2e385c30102038402782c080170174024832100260b4420a83270b3a179c13a8015054211c455680a10b3605242ad802700e2138c05886ad00de06f40ef80a5010e02d436e81b500160f74057804100f200340b981530cf22e5c1bc8b94801b328464b8b8919f2139c0ff400b8a2a06e41cf8c9717e6026c5c44005800a0174191800b000e00160008005066a0ce400680551ace00c2006cc0f066a01740bc800902f600540dd859d0ba6077c73b80610bda14a45054005981e0cd402e8f13007e002419a833900aa017432385bb002e16f42e285cf031a005421040019ace001409180010256042c056801f004212cc0e0803502360fbc6e98dcb0ee210c430381168003000401e805d08ca12f40e7800700173d0c2d44001803a0004002801f0042048c259811b017a04740068029065a002a014c0050236007c0108123096604243b58dc90f060e6405080ac803b0014006801f0042007408d832106460474005805f0052045a00ec005003e008409184b3001a303c08f83210646016c08e800b022e379c0b7876e801b00bc6b38032800b303c00e802f1de200142c8801d005e) (ReplayFast.packedGroup 1 0x2002c002832500050016002800a8007000c6b380150036001c0a080091d0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22552 : (runProg 6 (evenMask 217) (s22552,get4 s22552 0) p22552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h112 h120
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u112 (R u103 Z2064 103) 112) 120)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1090,Z5300,Z1090,Z1090⟩,⟨(R u121 Z2128 121),(R Z6929 u13 13),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z207 65),Z4493,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1311,Z5584,Z1311,Z1311⟩,⟨(R Z2320 u13 13),Z7219,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3382⟩,⟨⟨(R u15 Z512 15),(R Z4756 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1506,Z6142,Z1506,Z1506⟩,⟨Z2609,Z7494,Z2609,Z2609⟩,Z3692⟩,⟨⟨(R u65 Z843 65),(R Z4901 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6750,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u117 Z2783 117) 120),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5362,Z1125,Z1125⟩,⟨(R u106 Z2185 106),Z7050,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u64 Z3071 64)⟩,⟨⟨Z277,Z4610,Z277,Z277⟩,⟨Z1341,Z5793,Z1341,Z1341⟩,⟨(R u112 Z2377 112),(R (R Z7301 u13 13) u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3470⟩,⟨⟨(R u4 Z563 4),(R Z4782 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z6278 u13 13),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2666,Z7633,Z2666,Z2666⟩,Z3756⟩,⟨⟨Z917,Z5088,Z917,Z917⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6781,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2916 57),(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4348,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1185,Z5445,Z1185,Z1185⟩,⟨Z2223,Z7083,Z2223,Z2223⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z351 4),Z4646,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1391,Z5837,Z1391,Z1391⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z7341 u13 13),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3551⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4807 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),(R Z6426 u104 104),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2716,Z7695,Z2716,Z2716⟩,Z3823⟩,⟨⟨(R u4 Z976 4),Z5136,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1950,Z6819,Z1950,Z1950⟩,(R u121 Z2936 121),Z4144⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4402,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1248 57),Z5530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u48 48),(R Z7177 u13 13),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1438 96),Z6014,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7389 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩,⟨⟨(R Z676 u13 13),(R Z4848 u78 78),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u106 Z1752 106),(R Z6654 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2747 117),Z3877⟩,⟨⟨(R u68 Z1013 68),Z5190,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),Z6884,(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,(R u121 Z2974 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4250,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1100,Z5318,Z1100,Z1100⟩,⟨(R u106 Z2169 106),(R Z6940 u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z214 65),Z4502,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1317,Z5678,Z1317,Z1317⟩,⟨Z2342,Z7235,Z2342,Z2342⟩,Z3417⟩,⟨⟨(R Z541 u79 79),(R Z4765 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨Z2623,Z7509,Z2623,Z2623⟩,Z3725⟩,⟨⟨Z882,Z5058,Z882,Z882⟩,⟨(R u4 Z1838 4),(R Z6764 u13 13),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2787 117),(R Z3987 u78 78)⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨Z1129,Z5391,Z1129,Z1129⟩,⟨Z2189,(R Z7058 u13 13),Z2189,Z2189⟩,Z3087⟩,⟨⟨(R u15 Z289 15),Z4618,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1366 u31 31),Z5805,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7305 u13 13),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3493⟩,⟨⟨(R u68 Z577 68),(R Z4787 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z6298,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2694,(R Z7646 u104 104),Z2694,Z2694⟩,Z3780⟩,⟨⟨Z941,Z5099,Z941,Z941⟩,⟨Z1924,Z6789,Z1924,Z1924⟩,(R u57 Z2921 57),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4360,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5476,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2233,Z7099,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u68 Z365 68),Z4681,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1415 u32 32),Z5861,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2481 112),(R Z7349 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3570⟩,⟨⟨(R Z650 u78 78),(R Z4814 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),(R Z6470 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),Z7763,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3837⟩,⟨⟨(R u4 Z984 4),Z5162,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,Z6826,Z1969,Z1969⟩,(R u121 Z2941 121),Z4165⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4412,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z5557,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2274 112),(R (R Z7182 u13 13) u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331⟩,⟨⟨(R u65 Z430 65),Z4722,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),Z6042,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2560,Z7398,Z2560,Z2560⟩,Z3620⟩,⟨⟨(R u15 Z714 15),(R Z4873 u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,(R u117 Z2751 117),Z3881⟩,⟨⟨(R u53 Z1027 53),Z5206,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),(R Z6901 u13 13),(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,(R u121 (R u106 Z2980 106) 121),Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5335,Z1108,Z1108⟩,⟨(R u106 Z2176 106),(R Z6976 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3038 121)⟩,⟨⟨Z228,Z4508,Z228,Z228⟩,⟨Z1329,Z5684,Z1329,Z1329⟩,⟨Z2347,(R Z7280 u104 104),Z2347,Z2347⟩,Z3424⟩,⟨⟨Z546,(R Z4769 u78 78),Z546,Z546⟩,⟨Z1520,Z6214,Z1520,Z1520⟩,⟨Z2647,(R Z7525 u104 104),Z2647,Z2647⟩,Z3730⟩,⟨⟨Z899,Z5071,Z899,Z899⟩,⟨(R u68 Z1859 68),(R Z6768 u13 13),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4322,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1155 u31 31),Z5405,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2207,(R Z7065 u13 13),Z2207,Z2207⟩,(R Z3100 u128 128)⟩,⟨⟨Z334,Z4629,Z334,Z334⟩,⟨(R u95 Z1372 95),Z5815,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u15 Z2414 15),(R Z7317 u13 13),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3531⟩,⟨⟨(R u68 Z586 68),(R Z4794 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6330,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2700,Z7650,Z2700,Z2700⟩,Z3786⟩,⟨⟨Z958,Z5110,Z958,Z958⟩,⟨Z1933,Z6796,Z1933,Z1933⟩,(R u57 Z2928 57),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4366,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u120 Z1218 120),Z5486,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2239,Z7118,Z2239,Z2239⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z377 68),Z4688,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1421 96),Z5954,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7357 u13 13),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3577⟩,⟨⟨Z666,(R Z4823 u78 78),Z666,Z666⟩,⟨Z1706,(R Z6510 u104 104),Z1706,Z1706⟩,(R u53 Z2731 53),Z3860⟩,⟨⟨(R u4 Z990 4),Z5169,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1973 u104 104),Z6844,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2945 121),Z4170⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4420,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7188,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3351⟩,⟨⟨Z461,Z4728,Z461,Z461⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z6078 u104 104),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨Z2583,Z7431,Z2583,Z2583⟩,Z3641⟩,⟨⟨Z758,(R Z4880 u78 78),Z758,Z758⟩,⟨(R u103 Z1808 103),(R Z6732 u13 13),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2759 53),Z3885⟩,⟨⟨(R u117 Z1056 117),Z5250,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6914,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3000 57),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4289,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,Z5355,Z1118,Z1118⟩,⟨(R u106 Z2180 106),Z7039,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3050⟩,⟨⟨Z250,Z4597,Z250,Z250⟩,⟨Z1337,Z5697,Z1337,Z1337⟩,⟨Z2358,(R Z7295 u13 13),Z2358,Z2358⟩,Z3456⟩,⟨⟨(R u4 Z555 4),(R Z4776 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1531,(R Z6236 u13 13),Z1531,Z1531⟩,⟨(R Z2660 u119 119),Z7575,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3737⟩,⟨⟨Z913,Z5082,Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z6774 u13 13),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4338,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u95 Z1163 95),Z5416,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2215,Z7077,Z2215,Z2215⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z341 4),Z4641,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1377,Z5827,Z1377,Z1377⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z7332 u13 13),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3540⟩,⟨⟨(R u68 Z592 68),(R Z4799 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6362,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u120 Z2705 120),(R Z7675 u104 104),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3803⟩,⟨⟨Z968,Z5129,Z968,Z968⟩,⟨Z1942,Z6803,Z1942,Z1942⟩,(R u121 Z2932 121),Z4132⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4388,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5508,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R Z2263 u42 42) u48 48),Z7150,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3211⟩,⟨⟨(R u1 Z395 1),Z4697,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1427 96),Z5974,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7379 u13 13),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3586⟩,⟨⟨Z670,(R Z4843 u78 78),Z670,Z670⟩,⟨(R Z1738 u42 42),(R Z6606 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2738 117),Z3873⟩,⟨⟨(R u68 Z1006 68),Z5180,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2016 103),Z6864,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2950 57),Z4180⟩⟩,⟨⟨⟨Z175,Z4481,Z175,Z175⟩,⟨Z1300,Z5575,Z1300,Z1300⟩,⟨Z2295,Z7202,Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u106 Z476 106),(R Z4751 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u95 Z1487 95),Z6118,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2601,Z7461,Z2601,Z2601⟩,Z3675⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4892 u78 78),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u4 Z1825 4),Z6738,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2763 53),Z3915⟩,⟨⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z6922 u13 13),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3010 57),Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4245,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,Z5301,Z1093,Z1093⟩,⟨(R u106 Z2163 106),(R Z6930 u13 13),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z208 65),Z4494,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1312,Z5586,Z1312,Z1312⟩,⟨(R Z2321 u13 13),(R Z7221 u104 104),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3412⟩,⟨⟨Z517,(R Z4759 u78 78),Z517,Z517⟩,⟨Z1507,(R Z6146 u104 104),Z1507,Z1507⟩,⟨Z2610,(R Z7495 u104 104),Z2610,Z2610⟩,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z4902 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z6751,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2784 117),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5384,Z1126,Z1126⟩,⟨(R u106 Z2186 106),(R Z7053 u13 13),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3072⟩,⟨⟨(R Z279 u78 78),Z4613,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1349,Z5794,Z1349,Z1349⟩,⟨(R u106 Z2379 106),(R Z7302 u13 13),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3471⟩,⟨⟨(R u4 Z564 4),(R Z4783 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z6280 u13 13),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2668,Z7640,Z2668,Z2668⟩,Z3763⟩,⟨⟨Z924,Z5090,Z924,Z924⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6782,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2917 57),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4350,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1203 u32 32),Z5446,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z7085,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z352 4),Z4647,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u103 Z2438 103),(R Z7343 u13 13),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3563⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4810 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z6454,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2721 53),Z7727,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3830⟩,⟨⟨(R u4 Z978 4),Z5137,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,Z6821,Z1957,Z1957⟩,(R u121 Z2937 121),Z4154⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4404,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1265 121),Z5531,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7178 u13 13),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),Z6030,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7390 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩,⟨⟨(R Z677 u13 13),(R Z4868 u78 78),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u106 Z1755 106),(R Z6666 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2748 117),Z3878⟩,⟨⟨(R u68 Z1015 68),Z5192,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),(R Z6885 u13 13),(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,(R u121 (R u106 Z2975 106) 121),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4252,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1101,Z5319,Z1101,Z1101⟩,⟨(R u106 Z2173 106),Z6946,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z218 65),Z4504,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1320,Z5679,Z1320,Z1320⟩,⟨Z2344,Z7254,Z2344,Z2344⟩,Z3418⟩,⟨⟨Z543,(R Z4766 u78 78),Z543,Z543⟩,⟨Z1517,Z6178,Z1517,Z1517⟩,⟨Z2634,Z7512,Z2634,Z2634⟩,Z3726⟩,⟨⟨Z885,Z5061,Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z6765 u13 13),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2789 117),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4312,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z5394,Z1135,Z1135⟩,⟨Z2196,(R (R Z7062 u13 13) u104 104),Z2196,Z2196⟩,Z3093⟩,⟨⟨(R Z304 u39 39),Z4625,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1367 u31 31),Z5808,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2391 106),(R Z7309 u13 13),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3498⟩,⟨⟨(R u68 Z580 68),(R Z4790 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z6302,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u120 Z2697 120),Z7647,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3782⟩,⟨⟨Z942,Z5100,Z942,Z942⟩,⟨Z1925,Z6790,Z1925,Z1925⟩,(R u57 Z2922 57),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4361,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u96 Z1210 96),Z5478,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2236,Z7107,Z2236,Z2236⟩,(R u64 Z3171 64)⟩,⟨⟨(R u68 Z366 68),Z4682,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1418,Z5862,Z1418,Z1418⟩,⟨(R u112 Z2484 112),(R Z7350 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3572⟩,⟨⟨Z663,(R Z4817 u78 78),Z663,Z663⟩,⟨(R u65 Z1692 65),Z6484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z7805 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3839⟩,⟨⟨(R u4 Z986 4),Z5163,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,Z6829,Z1970,Z1970⟩,(R u121 Z2942 121),Z4166⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4414,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1274 121),Z5558,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2275 112),(R Z7183 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨(R u65 Z431 65),Z4724,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u13 13) u31 31),Z6046,(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨Z2576,Z7401,Z2576,Z2576⟩,Z3632⟩,⟨⟨(R u15 Z723 15),(R Z4874 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1787 u39 39),Z6718,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R u117 Z2752 117) u119 119),Z3882⟩,⟨⟨(R u53 Z1032 53),Z5220,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6903,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z2981 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z5337,Z1113,Z1113⟩,⟨(R u106 Z2177 106),Z6998,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z242,Z4509,Z242,Z242⟩,⟨Z1334,Z5685,Z1334,Z1334⟩,⟨Z2348,Z7287,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u4 Z548 4),(R Z4770 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),Z6222,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2648,Z7527,Z2648,Z2648⟩,Z3732⟩,⟨⟨Z903,Z5074,Z903,Z903⟩,⟨(R u68 Z1860 68),(R Z6769 u13 13),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2898 120),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4324,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,Z5407,Z1158,Z1158⟩,⟨Z2210,(R Z7066 u13 13),Z2210,Z2210⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z335 4),Z4637,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u95 Z1373 95),Z5816,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u15 Z2417 15),(R Z7328 u13 13),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3534⟩,⟨⟨(R u68 Z587 68),(R Z4796 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6350,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2701,(R Z7661 u104 104),Z2701,Z2701⟩,Z3787⟩,⟨⟨Z964,Z5112,Z964,Z964⟩,⟨Z1935,Z6798,Z1935,Z1935⟩,(R u57 Z2929 57),Z4122⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4368,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5487,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2240,Z7124,Z2240,Z2240⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z384 u104 104),Z4689,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1424,Z5958,Z1424,Z1424⟩,⟨(R u112 (R Z2502 u104 104) 112),(R Z7358 u13 13),(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,Z3581⟩,⟨⟨Z667,(R Z4824 u78 78),Z667,Z667⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,(R u53 Z2732 53),Z3861⟩,⟨⟨(R u68 Z999 68),Z5170,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1974 u104 104),Z6845,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2946,Z4172⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4477,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1282,Z5565,Z1282,Z1282⟩,⟨(R u106 Z2284 106),Z7191,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3352⟩,⟨⟨(R Z462 u42 42),Z4729,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u95 Z1474 95),Z6102,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2585,Z7434,Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u15 Z759 15),(R Z4881 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,(R u53 Z2760 53),Z3886⟩,⟨⟨(R u117 Z1058 117),Z5256,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6917 u13 13),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z3001 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4290,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z5357,Z1119,Z1119⟩,⟨(R u106 Z2181 106),Z7042,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3052⟩,⟨⟨Z251,Z4598,Z251,Z251⟩,⟨Z1338,Z5700,Z1338,Z1338⟩,⟨Z2368,(R Z7296 u13 13),Z2368,Z2368⟩,Z3458⟩,⟨⟨(R u4 Z557 4),(R Z4778 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1537 96),(R Z6254 u13 13),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2661 u119 119),Z7578,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3738⟩,⟨⟨Z914,Z5085,Z914,Z914⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6775 u13 13),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4340,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u95 Z1172 95),Z5417,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2219,Z7078,Z2219,Z2219⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z345 4),Z4642,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u95 Z1379 95),Z5830,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2430 112),(R Z7333 u13 13),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3546⟩,⟨⟨Z595,(R Z4801 u78 78),Z595,Z595⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6370,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2706,Z7679,Z2706,Z2706⟩,Z3806⟩,⟨⟨Z969,Z5130,Z969,Z969⟩,⟨Z1946,Z6808,Z1946,Z1946⟩,(R u121 Z2933 121),Z4134⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4392,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1235,Z5523,Z1235,Z1235⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7173 u13 13),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u65 Z415 65),Z4698,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1431 96),Z5986,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R Z7384 u13 13) u104 104),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3589⟩,⟨⟨Z671,(R Z4844 u78 78),Z671,Z671⟩,⟨(R u106 Z1743 106),Z6610,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2739 117),Z3874⟩,⟨⟨(R u68 Z1008 68),Z5181,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2018 103),(R Z6869 u104 104),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z2951 57),Z4182⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4489,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,Z5578,Z1302,Z1302⟩,⟨Z2316,Z7203,Z2316,Z2316⟩,Z3359⟩,⟨⟨(R u106 Z482 106),(R Z4752 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1498,Z6126,Z1498,Z1498⟩,⟨Z2602,(R Z7462 u104 104),Z2602,Z2602⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z4893 u78 78),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u4 Z1827 4),Z6744,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u117 Z2780 117) 120),Z3926⟩,⟨⟨Z1082,Z5289,Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z6924 u13 13),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57),Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1097,Z5305,Z1097,Z1097⟩,⟨(R u106 Z2166 106),Z6934,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z212 65),Z4496,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1313,Z5675,Z1313,Z1313⟩,⟨Z2325,Z7224,Z2325,Z2325⟩,Z3413⟩,⟨⟨Z535,(R Z4760 u78 78),Z535,Z535⟩,⟨Z1508,Z6154,Z1508,Z1508⟩,⟨Z2611,Z7501,Z2611,Z2611⟩,Z3696⟩,⟨⟨Z864,(R Z4903 u78 78),Z864,Z864⟩,⟨(R u4 Z1836 4),Z6754,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2785 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,Z5387,Z1127,Z1127⟩,⟨(R u106 Z2187 106),(R Z7056 u13 13),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3076⟩,⟨⟨(R Z280 u78 78),Z4614,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1363 u31 31),Z5795,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2380 106),(R Z7303 u13 13),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3472⟩,⟨⟨(R u4 Z566 4),(R Z4784 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z6284 u13 13),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2669,Z7644,Z2669,Z2669⟩,Z3775⟩,⟨⟨Z935,Z5094,Z935,Z935⟩,⟨(R u117 Z1914 117),Z6783,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2918 57),(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4357,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1205 u56 56),Z5452,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2225,Z7087,Z2225,Z2225⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z353 4),Z4673,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1396,Z5856,Z1396,Z1396⟩,⟨Z2439,(R (R Z7347 u13 13) u104 104),Z2439,Z2439⟩,Z3566⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4811 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6456,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u53 Z2722 53),Z7743,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3833⟩,⟨⟨(R u4 Z980 4),Z5157,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1959,(R Z6823 u104 104),Z1959,Z1959⟩,(R u121 Z2938 121),Z4156⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4409,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1268 121),Z5554,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z7180 u13 13),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64)⟩,⟨⟨(R u65 Z427 65),Z4706,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1444,(R Z6038 u13 13),Z1444,Z1444⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7392 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u15 Z710 15),(R Z4870 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1761,Z6714,Z1761,Z1761⟩,(R u117 Z2749 117),Z3879⟩,⟨⟨(R u68 Z1016 68),Z5202,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z6886,(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,(R u121 Z2976 121),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5324,Z1102,Z1102⟩,⟨(R u106 Z2174 106),Z6949,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z219 65),Z4505,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1322,Z5681,Z1322,Z1322⟩,⟨Z2345,Z7269,Z2345,Z2345⟩,Z3420⟩,⟨⟨(R Z544 u79 79),(R Z4767 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1518,Z6182,Z1518,Z1518⟩,⟨Z2635,Z7518,Z2635,Z2635⟩,Z3727⟩,⟨⟨Z888,Z5067,Z888,Z888⟩,⟨(R u68 Z1853 68),(R Z6766 u13 13),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53),(R Z3990 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4314,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1151 u31 31),Z5395,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2198,(R Z7063 u13 13),Z2198,Z2198⟩,Z3098⟩,⟨⟨(R u103 Z317 103),Z4626,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u95 Z1368 95),Z5809,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2401,(R Z7310 u13 13),Z2401,Z2401⟩,Z3527⟩,⟨⟨(R u68 Z581 68),(R Z4791 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u95 Z1590 95),Z6318,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u120 Z2698 120),Z7648,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3783⟩,⟨⟨Z954,Z5101,Z954,Z954⟩,⟨Z1929,Z6793,Z1929,Z1929⟩,(R u57 Z2926 57),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4362,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u120 Z1212 120),Z5479,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2237,Z7108,Z2237,Z2237⟩,(R u64 Z3174 64)⟩,⟨⟨(R u68 Z371 68),Z4685,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1419 u32 32),Z5868,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2487 112),(R Z7354 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3574⟩,⟨⟨Z664,(R Z4818 u78 78),Z664,Z664⟩,⟨(R u65 Z1700 65),Z6494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z7812,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3841⟩,⟨⟨(R u4 Z987 4),Z5164,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1971 u104 104),Z6840,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2943 121),Z4168⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4416,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1277 121),Z5561,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7184 u13 13),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3337⟩,⟨⟨Z436,Z4726,Z436,Z436⟩,⟨(R (R Z1471 u13 13) u31 31),Z6054,(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨Z2581,Z7424,Z2581,Z2581⟩,Z3633⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u31 31),(R Z4875 u78 78),(R (R u15 (R Z728 u13 13) 15) u31 31),(R (R u15 (R Z728 u13 13) 15) u31 31)⟩,⟨(R Z1790 u39 39),(R Z6725 u104 104),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2753,Z3883⟩,⟨⟨(R u53 Z1038 53),Z5233,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,(R u121 (R u106 Z2982 106) 121),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4278,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨(R u106 Z2178 106),(R Z7037 u13 13),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z3040 121)⟩,⟨⟨Z248,Z4510,Z248,Z248⟩,⟨Z1335,Z5686,Z1335,Z1335⟩,⟨Z2356,Z7290,Z2356,Z2356⟩,Z3430⟩,⟨⟨(R u4 Z551 4),(R Z4772 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1528 96),Z6224,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2649,Z7528,Z2649,Z2649⟩,Z3733⟩,⟨⟨Z908,Z5079,Z908,Z908⟩,⟨(R u68 Z1864 68),(R Z6772 u13 13),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4334,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u95 Z1160 95),Z5409,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2212,Z7071,Z2212,Z2212⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z339 4),Z4638,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u95 Z1374 95),Z5825,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u15 Z2420 15),(R Z7329 u13 13),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3538⟩,⟨⟨(R u68 Z589 68),(R Z4797 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6351,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u120 Z2703 120),Z7663,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3789⟩,⟨⟨Z966,Z5113,Z966,Z966⟩,⟨Z1937,(R Z6800 u104 104),Z1937,Z1937⟩,(R u121 Z2930 121),Z4126⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4374,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u120 Z1224 120),Z5496,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2241,Z7133,Z2241,Z2241⟩,(R Z3207 u128 128)⟩,⟨⟨Z387,Z4690,Z387,Z387⟩,⟨(R u96 Z1425 96),(R Z5966 u13 13),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z7359 u13 13),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3583⟩,⟨⟨Z668,(R Z4825 u78 78),Z668,Z668⟩,⟨(R Z1734 u42 42),Z6554,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2735 53),Z3866⟩,⟨⟨(R u68 Z1002 68),Z5171,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,Z6860,Z1975,Z1975⟩,(R u57 Z2947 57),Z4178⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4478,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,Z5572,Z1288,Z1288⟩,⟨(R u112 Z2285 112),Z7192,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3353⟩,⟨⟨(R Z464 u42 42),Z4730,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u95 Z1476 95),(R Z6106 u13 13),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2598,Z7449,Z2598,Z2598⟩,Z3671⟩,⟨⟨(R u15 Z760 15),(R Z4882 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,(R u53 Z2761 53),Z3889⟩,⟨⟨(R u117 Z1067 117),Z5282,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6920 u13 13),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3002 57),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,Z5360,Z1123,Z1123⟩,⟨(R u106 Z2183 106),Z7043,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z275 u78 78),Z4602,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1339,Z5705,Z1339,Z1339⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z7297 u13 13),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3462⟩,⟨⟨(R u4 Z560 4),(R Z4779 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),(R Z6256 u13 13),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2662 u119 119),Z7589,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3739⟩,⟨⟨Z915,Z5086,Z915,Z915⟩,⟨(R u117 Z1905 117),(R Z6776 u13 13),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4345,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1178 u119 119),Z5426,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2220,Z7079,Z2220,Z2220⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z346 4),Z4644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u95 Z1385 95),Z5831,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R Z7339 u13 13),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3547⟩,⟨⟨Z644,(R Z4804 u78 78),Z644,Z644⟩,⟨(R u96 Z1643 96),(R Z6378 u104 104),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u120 Z2709 120),Z7692,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3808⟩,⟨⟨Z970,Z5132,Z970,Z970⟩,⟨Z1948,Z6810,Z1948,Z1948⟩,(R u121 Z2934 121),Z4142⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4397,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),Z5527,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z7175 u13 13),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1432 96),Z5998,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7385 u13 13) u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨Z672,(R Z4846 u78 78),Z672,Z672⟩,⟨(R u106 Z1746 106),Z6618,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2740 117),Z3875⟩,⟨⟨(R u68 Z1010 68),Z5182,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2021 103),(R Z6871 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2953 57),Z4184⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4490,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z5579,Z1305,Z1305⟩,⟨(R Z2318 u13 13),Z7205,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3373⟩,⟨⟨(R Z487 u78 78),(R Z4753 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨Z2607,(R Z7468 u104 104),Z2607,Z2607⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R Z4896 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6748 u13 13),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2781 117) 120),Z3942⟩,⟨⟨Z1087,Z5290,Z1087,Z1087⟩,⟨(R u121 Z2125 121),(R (R Z6926 u13 13) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3012 57),Z4241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1098,Z5312,Z1098,Z1098⟩,⟨(R u106 Z2167 106),Z6936,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z213 65),Z4501,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1316,Z5677,Z1316,Z1316⟩,⟨Z2336,Z7228,Z2336,Z2336⟩,Z3415⟩,⟨⟨(R Z540 u79 79),(R Z4762 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1509,(R Z6170 u13 13),Z1509,Z1509⟩,⟨Z2613,Z7502,Z2613,Z2613⟩,Z3719⟩,⟨⟨Z875,Z5057,Z875,Z875⟩,⟨(R u4 Z1837 4),Z6761,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2786 117),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,Z5388,Z1128,Z1128⟩,⟨(R u106 Z2188 106),(R Z7057 u13 13),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3086⟩,⟨⟨Z281,Z4616,Z281,Z281⟩,⟨(R Z1364 u31 31),Z5804,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7304 u13 13),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3489⟩,⟨⟨(R u68 Z574 68),(R Z4785 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z6294,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u120 Z2693 120),Z7645,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3778⟩,⟨⟨Z938,Z5096,Z938,Z938⟩,⟨(R u117 Z1917 117),(R Z6787 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2920 57),(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4358,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5453,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2228,Z7091,Z2228,Z2228⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),Z4674,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1398,Z5860,Z1398,Z1398⟩,⟨(R u103 Z2441 103),(R Z7348 u13 13),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3568⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4812 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z6462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),Z7761,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3835⟩,⟨⟨(R u4 Z982 4),Z5159,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,Z6825,Z1968,Z1968⟩,(R u121 Z2940 121),Z4160⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4410,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),Z5556,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2271 106),(R Z7181 u13 13),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u64 (R (R (R Z3290 u32 32) u48 48) u56 56) 64)⟩,⟨⟨(R u65 Z428 65),Z4721,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z6040 u13 13),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7393 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R u15 Z712 15),(R Z4871 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1765,(R Z6715 u13 13),Z1765,Z1765⟩,(R u117 Z2750 117),Z3880⟩,⟨⟨Z1023,Z5205,Z1023,Z1023⟩,⟨(R (R Z2052 u39 39) u48 48),Z6898,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u121 (R u106 Z2978 106) 121),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5326,Z1105,Z1105⟩,⟨(R u106 Z2175 106),Z6972,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z225,Z4506,Z225,Z225⟩,⟨Z1328,Z5682,Z1328,Z1328⟩,⟨Z2346,Z7275,Z2346,Z2346⟩,Z3422⟩,⟨⟨(R Z545 u79 79),(R Z4768 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1519,Z6202,Z1519,Z1519⟩,⟨Z2639,Z7523,Z2639,Z2639⟩,Z3729⟩,⟨⟨Z890,Z5070,Z890,Z890⟩,⟨(R u68 Z1854 68),(R Z6767 u13 13),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53),(R Z3992 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4321,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1153 u31 31),Z5396,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2202,(R Z7064 u13 13),Z2202,Z2202⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z328 u79 79),Z4628,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1370,Z5814,Z1370,Z1370⟩,⟨Z2413,(R Z7316 u13 13),Z2413,Z2413⟩,Z3530⟩,⟨⟨(R u68 Z583 68),(R Z4793 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z6326 u104 104),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u120 Z2699 120),Z7649,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3784⟩,⟨⟨Z956,Z5109,Z956,Z956⟩,⟨Z1931,Z6795,Z1931,Z1931⟩,(R u57 Z2927 57),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4364,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5485,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2238,Z7115,Z2238,Z2238⟩,Z3183⟩,⟨⟨(R u68 Z372 68),Z4686,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1420 u32 32),Z5872,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2493 112),(R (R Z7356 u13 13) u104 104),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3575⟩,⟨⟨Z665,(R Z4821 u78 78),Z665,Z665⟩,⟨(R u65 Z1703 65),Z6502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R Z7837 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3854⟩,⟨⟨(R u4 Z989 4),Z5166,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1972 u104 104),(R Z6842 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2944 121),Z4169⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4418,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7185 u13 13),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3341⟩,⟨⟨Z440,Z4727,Z440,Z440⟩,⟨(R Z1472 u13 13),Z6070,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2582,(R Z7428 u104 104),Z2582,Z2582⟩,Z3637⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u31 31),(R Z4878 u78 78),(R (R u15 (R Z731 u13 13) 15) u31 31),(R (R u15 (R Z731 u13 13) 15) u31 31)⟩,⟨(R u103 Z1797 103),Z6728,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 Z2758 53),Z3884⟩,⟨⟨(R u117 Z1053 117),Z5249,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2095 57),Z6907,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2999,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4282,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z5354,Z1116,Z1116⟩,⟨(R u106 Z2179 106),Z7038,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 Z3041 121)⟩,⟨⟨Z249,Z4512,Z249,Z249⟩,⟨Z1336,Z5696,Z1336,Z1336⟩,⟨Z2357,(R Z7293 u13 13),Z2357,Z2357⟩,Z3451⟩,⟨⟨(R u4 Z554 4),(R Z4775 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R Z6234 u13 13),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2659,Z7568,Z2659,Z2659⟩,Z3735⟩,⟨⟨Z911,Z5080,Z911,Z911⟩,⟨Z1871,(R (R Z6773 u13 13) u104 104),Z1871,Z1871⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4337,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,Z5415,Z1161,Z1161⟩,⟨Z2214,Z7072,Z2214,Z2214⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z340 4),Z4640,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1376,Z5826,Z1376,Z1376⟩,⟨(R u112 Z2428 112),(R Z7330 u13 13),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3539⟩,⟨⟨(R u68 Z590 68),(R Z4798 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6358,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u120 Z2704 120),(R Z7674 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3801⟩,⟨⟨Z967,Z5114,Z967,Z967⟩,⟨Z1939,Z6802,Z1939,Z1939⟩,(R u121 Z2931 121),Z4130⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4376,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5500,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2242,Z7145,Z2242,Z2242⟩,(R Z3208 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4692,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),Z5970,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z7373 u13 13),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3585⟩,⟨⟨Z669,(R Z4840 u78 78),Z669,Z669⟩,⟨(R Z1736 u42 42),Z6602,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2736 53),Z3868⟩,⟨⟨(R u68 Z1004 68),Z5178,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1976 u104 104),(R Z6863 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2948 57),Z4179⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4480,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1299,Z5574,Z1299,Z1299⟩,⟨(R u112 Z2287 112),Z7197,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3355⟩,⟨⟨(R Z466 u42 42),Z4732,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u95 Z1484 95),Z6114,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2599,Z7450,Z2599,Z2599⟩,Z3674⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4891 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),Z6737,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2762 53),Z3892⟩,⟨⟨(R u117 Z1069 117),Z5283,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6921 u13 13),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3003 57),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z5361,Z1124,Z1124⟩,⟨(R u106 Z2184 106),Z7048,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z276 u78 78),Z4609,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1340,Z5707,Z1340,Z1340⟩,⟨(R u112 Z2376 112),(R Z7299 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3465⟩,⟨⟨(R u4 Z561 4),(R Z4781 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1551 u78 78),(R Z6262 u13 13),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2665 u119 119),Z7627,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3741⟩,⟨⟨Z916,Z5087,Z916,Z916⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6777 u13 13),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4346,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z2222,Z7082,Z2222,Z2222⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z347 4),Z4645,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u95 Z1386 95),Z5835,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 Z2433 112),(R Z7340 u13 13),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3550⟩,⟨⟨Z645,(R Z4805 u78 78),Z645,Z645⟩,⟨(R u96 Z1644 96),Z6418,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u120 Z2710 120),Z7693,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3809⟩,⟨⟨(R u4 Z973 4),Z5135,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1949,Z6815,Z1949,Z1949⟩,(R u121 Z2935 121),Z4143⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4398,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),Z5529,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),(R Z7176 u13 13),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u95 Z3256 95)⟩,⟨⟨(R u65 Z421 65),Z4701,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1433 96),(R Z6006 u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7388 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R Z675 u13 13),(R Z4847 u78 78),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R u106 Z1749 106),Z6622,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2741 117),Z3876⟩,⟨⟨(R u68 Z1012 68),Z5185,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z6878,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,(R u57 Z2955 57),Z4186⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4491,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1310,Z5580,Z1310,Z1310⟩,⟨(R Z2319 u13 13),Z7212,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3375⟩,⟨⟨Z493,(R Z4754 u78 78),Z493,Z493⟩,⟨Z1505,Z6138,Z1505,Z1505⟩,⟨Z2608,Z7491,Z2608,Z2608⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z4897 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6749,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2782 117) 120),Z3962⟩,⟨⟨Z1088,Z5291,Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z6928 u13 13),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3013 57),Z4242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22552 ok22552)
