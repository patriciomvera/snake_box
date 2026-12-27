import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35725 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 8191201127926667378710) (lf 90117)) (node (lf 88858040197222780681601030) (lf 112159246352438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 981880382318870574) (lf 13356277955) (lf 13356277955)) (node (lf 1827031) (lf 1022407284762116108) (lf 1827031) (lf 1827031))) (node (node (lf 1646727) (lf 3473717) (lf 7231952430489609371686) (lf 1646727)) (node (lf 95119232770189) (lf 1035940073541779532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 8855464075059188760628) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243881) (lf 124807186710560) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3422724115) (lf 3457383) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 1144034161046044762) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 8043744288718243676218) (lf 132505178579089) (lf 132505178579089)) (node (lf 892973) (lf 12751495230) (lf 892973) (lf 892973))) (node (node (lf 12550627467) (lf 1026915282100977708) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 9150422824656682041388) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 1117015860944044116) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 7231862345302922264590) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1138823) (lf 3244301) (lf 114359544709146) (lf 1138823)) (node (lf 7046766629) (lf 131950321729590) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 8486529190285791756334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958062288) (lf 1022425976594284558) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 2885902347) (lf 3244349) (lf 8191201142220318539824) (lf 2885902347)) (node (lf 1433647) (lf 119855827861588) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 981896874993221686) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 1022431475628900388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981059645284720644) (lf 3424627) (lf 127558247841886) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 1080989263820882020) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385299) (lf 8855464078357723643962) (lf 5973385299) (lf 5973385299)) (node (lf 1974511) (lf 16846028880) (lf 1974511) (lf 1974511))) (node (node (lf 14966841499) (lf 918829990421299246) (lf 14966841499) (lf 14966841499)) (node (lf 9224227824150619963546) (lf 8265105209906579554348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087627) (lf 9150566962934502342742) (lf 6376087627) (lf 6376087627)) (node (lf 8121147479) (lf 122055320911886) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1155205) (lf 3227927) (lf 12751192096) (lf 1155205)) (node (lf 3154485291) (lf 981886982274367546) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 837768492375031860) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280644) (lf 1044959918052671508) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3244369) (lf 107764488110136) (lf 13758505101)) (node (lf 131403519221927) (lf 136347495596039) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966939847) (lf 1008926169741606966) (lf 14966939847) (lf 14966939847)) (node (lf 909421) (lf 15235072038) (lf 909421) (lf 909421))) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 1144050653720461432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 81373255860236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1297089471455625232) (lf 1144009971790233646) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548469) (lf 9371972904725949218860) (lf 1548469) (lf 1548469)) (node (lf 6107603021) (lf 9150593986731289870426) (lf 6107603021) (lf 6107603021)) (node (lf 66527500640313) (lf 91269397528596) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335879) (lf 3309861) (lf 7674674287159932289060) (lf 335879)) (node (lf 1417261) (lf 1144016568994218042) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1116991671688134708) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 16845553686) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3490139) (lf 8191327249606954909756) (lf 2214731789)) (node (lf 62125695672337) (lf 1008926172224684122) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 1117024657037197366) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958059) (lf 1022439173552586808) (lf 1958059) (lf 1958059))) (node (node (lf 1269787) (lf 783720902088310828) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 8412526040109193527340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 9371981929517390020684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023669) (lf 103363488743436) (lf 2023669) (lf 2023669))) (node (node (lf 99517145063587) (lf 1026919677798285319) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 1008901980485500974) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 9371981940512506298464) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121530463204868280) (lf 107762072190996) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 108861718052886) (lf 286727)) (node (lf 783718705347707014) (lf 117653515976709) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8338874188302428700867) (lf 1116988373153251374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338137) (lf 1022421578413490188) (lf 6510338137) (lf 6510338137))) (node (node (lf 1646725) (lf 3473719) (lf 103365233573926) (lf 1646725)) (node (lf 130304007577765) (lf 1117004865827602437) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996997) (lf 9150620987438333214772) (lf 5167996997) (lf 5167996997)) (node (lf 62129454227529) (lf 124808529051680) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3391851) (lf 122058944790596) (lf 10403094675)) (node (lf 3959873587) (lf 1026943869403299936) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8265123232001670463546) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 15235317828) (lf 15906676941) (lf 15906676941))) (node (node (lf 12684845197) (lf 1116987273641295877) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424494424216) (lf 8265060173910305767468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509721) (lf 1117018059967332436) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 7674638246268285353998) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204363) (lf 3211535) (lf 846766893925957664) (lf 1204363)) (node (lf 11342766245) (lf 139646432886789) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 9371981913024715604014) (lf 1630279) (lf 1630279)) (node (lf 15101264080) (lf 16845488142) (lf 15101264080) (lf 15101264080))) (node (node (lf 11476770955) (lf 3195205) (lf 108863462883376) (lf 11476770955)) (node (lf 34637904994319) (lf 125351037140997) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697804) (lf 1144026463994478646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789388489) (lf 15235055652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 810731505810817156) (lf 3375481) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 1117018060974129252) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933397) (lf 9372026955618059157562) (lf 5704933397) (lf 5704933397)) (node (lf 16040911023) (lf 15235481688) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966841487) (lf 963865983540641797) (lf 14966841487) (lf 14966841487)) (node (lf 33539064504365) (lf 8412697176895033917484) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909840411) (lf 8855446079352376918102) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800631) (lf 6789077440436839301140) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3162395) (lf 13153894432) (lf 1105927)) (node (lf 3959775267) (lf 1026922976333217797) (lf 3959775267) (lf 3959775267)) (node (lf 5436416071) (lf 8855274923874838855732) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644037) (lf 124804636344342) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1215980696489771014) (lf 3375445) (lf 122058139484216) (lf 1215980696489771014)) (node (lf 7010555477762724118670) (lf 139646433132551) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 1117012562409111606) (lf 16040648847) (lf 16040648847)) (node (lf 909387) (lf 1022425978875985968) (lf 909387) (lf 909387))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 6862972516317008347180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 8486484170782192386124) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587504) (lf 936825693675978764) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476967587) (lf 837768490630152199) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 9372062976718496792620) (lf 34638576148527) (lf 34638576148527)) (node (lf 794709) (lf 9371972930014716657754) (lf 794709) (lf 794709)) (node (lf 113643491687329514818043960) (lf 7674674278363839266836) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335877) (lf 3375405) (lf 7674692301558441803812) (lf 335877)) (node (lf 26941055082509) (lf 112159246417996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 9150548929844295155764) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 1022413882771505178) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3318163) (lf 127555966140476) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 1026940570868416602) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206733) (lf 8043699252721969889338) (lf 15101206733) (lf 15101206733)) (node (lf 2056363) (lf 16845832248) (lf 2056363) (lf 2056363))) (node (node (lf 1270064576834265106) (lf 918828890909671468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 31339772813337) (lf 837764092583657516) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1008923970718318676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007219) (lf 114358605185036) (lf 2007219) (lf 2007219))) (node (node (lf 125906229436579) (lf 1080962875541815348) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819308721) (lf 1144009971319881774) (lf 12819308721) (lf 12819308721)) (node (lf 15101321431) (lf 9371981942711529554020) (lf 15101321431) (lf 15101321431)) (node (lf 892989) (lf 127553281785876) (lf 892989) (lf 892989))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 127553416003606) (lf 548875)) (node (lf 1035923583015338118) (lf 119855693643830) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 8265123225404600696878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 1044959917515800588) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1384601) (lf 3277113) (lf 8191237165519779430438) (lf 1384601)) (node (lf 130303739076749) (lf 1144026464464650316) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9372062981116543303732) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 1859616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3285391) (lf 118760544075846) (lf 12013723795)) (node (lf 12550824099) (lf 1080987064931844192) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 9150566947541339553850) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 1022439174492110918) (lf 7584211047) (lf 7584211047))) (node (node (lf 12617728148) (lf 1144008872412823596) (lf 12617728148) (lf 12617728148)) (node (lf 34638576115739) (lf 981879282807242796) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930329) (lf 1144040757645852756) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 7010609502809062080526) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597587) (lf 3178773) (lf 11811553312) (lf 1597587)) (node (lf 11879653541) (lf 918836583665713157) (lf 11879653541) (lf 11879653541)) (node (lf 12027736550504451858438) (lf 837768490630168628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811075) (lf 1022407285298987028) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3162439) (lf 127555160834096) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 126450682986501) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966989003) (lf 125351037141046) (lf 14966989003) (lf 14966989003)) (node (lf 136905372803273) (lf 1022420480646676518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1080990363466727526) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704818709) (lf 1008918473160163404) (lf 5704818709) (lf 5704818709)) (node (lf 1974385) (lf 15571116136) (lf 1974385) (lf 1974385))) (node (node (lf 122058542629006) (lf 981880385338818606) (lf 122058542629006) (lf 122058542629006)) (node (lf 1423171021246464044) (lf 9371927868729675431980) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1126021967331868874) (lf 9150611998930776129622) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114800375) (lf 828743699054985236) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 581639) (lf 3211553) (lf 14496235552) (lf 581639)) (node (lf 12550774955) (lf 1035930177937129530) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 8265060178308352278580) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 1022418280549646358) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187983) (lf 3408215) (lf 8560145037491505184828) (lf 1187983)) (node (lf 8781505959783715618958) (lf 981902375571374166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 1080987063388209206) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 9060139013) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796951) (lf 8486285994806401679404) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881943) (lf 8412724216084984234060) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085497268139327664) (lf 7010510422517748121612) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013887651) (lf 98961684070405) (lf 12013887651) (lf 12013887651)) (node (lf 1432213954964701230) (lf 8043591159733843034158) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1826911) (lf 9372026973210245202010) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 7674692292762348781588) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598033) (lf 3359023) (lf 108862657576996) (lf 598033)) (node (lf 90671650296583557193433100) (lf 981896877879017548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 9150566944242804670516) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 1022431474957811738) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940559) (lf 3391845) (lf 7969930293024530235454) (lf 14026940559)) (node (lf 11879702673) (lf 1080983764853276677) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 963872580610719802) (lf 16174948553) (lf 16174948553)) (node (lf 7584194661) (lf 1022431477239513148) (lf 7584194661) (lf 7584194661))) (node (node (lf 1532059) (lf 94567060373548) (lf 1532059) (lf 1532059)) (node (lf 11511025036863824265240) (lf 1008900880973873196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882133) (lf 1026940568519524436) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 7231790287708884205582) (lf 2023603) (lf 2023603))) (node (node (lf 6641602578041397330052) (lf 1116991671687872519) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12752224440) (lf 8855274920576303972398) (lf 12752224440) (lf 12752224440)) (node (lf 17114603743) (lf 9372063008604333998182) (lf 17114603743) (lf 17114603743)) (node (lf 69826438225983) (lf 6125057705276382412822) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 96767358402586) (lf 1138821)) (node (lf 3825541159) (lf 125351036895237) (lf 3825541159) (lf 3825541159)) (node (lf 112713432342723) (lf 8412724199592309817390) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510223393) (lf 124804099473422) (lf 6510223393) (lf 6510223393))) (node (node (lf 1138699) (lf 3440955) (lf 118758396592166) (lf 1138699)) (node (lf 8707655931444491223180) (lf 117653516222471) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1080966172666970166) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835916005) (lf 1022418281489170468) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3457393) (lf 122059750096976) (lf 1220629)) (node (lf 33538661834773) (lf 1144037459110920199) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 8855446063959214129210) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727))) (node (node (lf 12819062935) (lf 95666571755566) (lf 12819062935) (lf 12819062935)) (node (lf 11584834533905444192282) (lf 1080958476085788716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117012018962432152) (lf 8265123247394833252438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114357) (lf 107761669537806) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 106501) (lf 3293461) (lf 999902477677985824) (lf 106501)) (node (lf 15637815465) (lf 102263507550266) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 1008905279020384308) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022420479438716948) (lf 1859747) (lf 1859747))) (node (node (lf 9731940491) (lf 3293511) (lf 103366441533496) (lf 9731940491)) (node (lf 97318524510375) (lf 131950321729620) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 139646433132598) (lf 14027382927) (lf 14027382927)) (node (lf 8855486620552901755048) (lf 1022431475763118118) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025317) (lf 1144040758250029158) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1117004865827668044) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 78074720927756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297089471455625232) (lf 1080959577006932014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 9150593961442522431532) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956382669815962) (lf 9372062999808240975958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783959) (lf 7231862348601457147924) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1630343) (lf 3178789) (lf 6936723459416915230756) (lf 1630343)) (node (lf 11745452171) (lf 1116994971095728186) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 981883680853753908) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 1022435872735952918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3227993) (lf 8191246184813662093372) (lf 1140973581)) (node (lf 62125695688749) (lf 1026938371845161046) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1117018059967332406) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1022420481854636088) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 119855827861509) (lf 12416393365) (lf 12416393365)) (node (lf 34638307680279) (lf 6862999537914772619308) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 9150611993433217990732) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 7231952416195958210572) (lf 974899) (lf 974899))) (node (node (lf 55528894341157) (lf 963869285229969460) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564847) (lf 9371756733043346669614) (lf 1564847) (lf 1564847)) (node (lf 69825364451415) (lf 9150612004428334268512) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933496) (lf 7969849205141493235732) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1106053) (lf 3260721) (lf 127554355527716) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1008918475777507404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 8855446060660679245876) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 124805575901216) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 936845489248256140) (lf 3539301) (lf 127556100358206) (lf 936845489248256140)) (node (lf 11879686289) (lf 1117012562409111557) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1035930175722389562) (lf 123709085556937) (lf 123709085556937)) (node (lf 893029) (lf 15235252284) (lf 893029) (lf 893029))) (node (node (lf 12550627467) (lf 1008900880973791237) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 8043618180232095678508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1144034160575987796) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 8412526040113757855876) (lf 102263507337270) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1597507) (lf 8043699246124900122670) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 1022399588180606988) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884026638398) (lf 91269531746326) (lf 1720444884026638398) (lf 1720444884026638398)))))) (node (node (node (node (node (lf 155653) (lf 1148555359906676926) (lf 103364159832086) (lf 155653)) (node (lf 88859811084653856798556166) (lf 5637586949) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 1008901980485746734) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1022408384273760268) (lf 17114587351) (lf 17114587351))) (node (node (lf 1187973) (lf 3522869) (lf 8560118003799113007142) (lf 1187973)) (node (lf 103915460059277) (lf 1080976068271767557) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 9150611980239078457396) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755017) (lf 107758783856672) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570207763) (lf 3228009) (lf 114362363281476) (lf 5570207763)) (node (lf 1466419) (lf 1144034160575987719) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 8265105217603160948794) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 15235268670) (lf 16175177957) (lf 16175177957))) (node (node (lf 14698373275) (lf 1035922481221517356) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280857) (lf 9371783753541599313964) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297449857048) (lf 1144037459110920276) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991349) (lf 90169483231246) (lf 991349) (lf 991349)))) (node (node (node (lf 1204359) (lf 3260685) (lf 118757591285786) (lf 1204359)) (node (lf 3825606697) (lf 131950455947318) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 9150611976940543574062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101313240) (lf 1022431474152505358) (lf 15101313240) (lf 15101313240))) (node (node (lf 5033385995) (lf 3162431) (lf 103365904662576) (lf 5033385995)) (node (lf 34637904994347) (lf 123154228576340) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062963875027697860) (lf 1008918473160097846) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835915977) (lf 1022435873675477028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876947) (lf 3473779) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 1080989263955099748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 9150611983537613340730) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194287) (lf 1022439175700070488) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819030159) (lf 918829990555516974) (lf 12819030159) (lf 12819030159)) (node (lf 9224218816401005428890) (lf 9150548925446248644652) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 9371927891819419615318) (lf 6376087579) (lf 6376087579)) (node (lf 8121147447) (lf 127552879132686) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1220741) (lf 3277079) (lf 891820483057057824) (lf 1220741)) (node (lf 3959791659) (lf 981886982408585274) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 8043618184630142189620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 15234924564) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758734477) (lf 3260753) (lf 108863999754296) (lf 13758734477)) (node (lf 105015240155279) (lf 136348502523988) (lf 105015240155279) (lf 105015240155279)) (node (lf 13624729743) (lf 1026940568519524406) (lf 13624729743) (lf 13624729743)) (node (lf 893027) (lf 16845684774) (lf 893027) (lf 893027))) (node (node (lf 3825410071) (lf 3359103) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 1144050653854679160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9371909871923351961676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 82472767504396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1335331) (lf 1144009971924451374) (lf 1335331) (lf 1335331)) (node (lf 1548461) (lf 9371981911925203976236) (lf 1548461) (lf 1548461)) (node (lf 745557) (lf 9371954915616207143002) (lf 745557) (lf 745557)) (node (lf 13872496543863466164312) (lf 96766955749396) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598023) (lf 3162407) (lf 8191183121224739258404) (lf 598023)) (node (lf 33538124898341) (lf 112155823800325) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 1144013269855010868) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 124804904779802) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3277149) (lf 118759872987196) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1008926172358901850) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716473473078722576) (lf 1144046255204073526) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1859787) (lf 1044959920468590648) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707987) (lf 810742499852582956) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 8486313016404165951532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 9150666036628746534988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056437) (lf 104463000387596) (lf 2056437) (lf 2056437))) (node (node (lf 125905424130211) (lf 1026919680147488820) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325167) (lf 1035923578652377134) (lf 17114325167) (lf 17114325167)) (node (lf 15101321435) (lf 9150666047623862812768) (lf 15101321435) (lf 15101321435)) (node (lf 2089211) (lf 114359142055956) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 114359276273686) (lf 548871)) (node (lf 8486285992611741450374) (lf 117656670355510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1144009971320127534) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1022425976460066828) (lf 6510338129) (lf 6510338129))) (node (node (lf 1253521) (lf 3178809) (lf 7231979452087373643814) (lf 1253521)) (node (lf 103915728511117) (lf 1117004866700378188) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 9371981916323250487348) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 122052435230752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 3441003) (lf 127556503011396) (lf 12013707411)) (node (lf 12550840499) (lf 1035951066443415557) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 8412697184591615311930) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 16845930564) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684796045) (lf 1116987274514333740) (lf 12684796045) (lf 12684796045)) (node (lf 1531963) (lf 8412634126500250615852) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1144039658134208596) (lf 136903762043081) (lf 136903762043081)) (node (lf 958565) (lf 96766553096206) (lf 958565) (lf 958565)))) (node (node (node (lf 1335435) (lf 3244303) (lf 11006148640) (lf 1335435)) (node (lf 11879653543) (lf 139646903238710) (lf 11879653543) (lf 11879653543)) (node (lf 12027664485213765386246) (lf 9150666020136072118318) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859683) (lf 1022399588717477908) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3227973) (lf 114361021104176) (lf 13624254603)) (node (lf 61027123601455) (lf 125353251864660) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062962225558880396) (lf 117653516222518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789388457) (lf 16845668388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1144039658604183652) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385285) (lf 9372062984415078187066) (lf 5973385285) (lf 5973385285)) (node (lf 2089199) (lf 16846094424) (lf 2089199) (lf 2089199))) (node (node (lf 104463940632718) (lf 963865986829303854) (lf 104463940632718) (lf 104463940632718)) (node (lf 4094124085) (lf 8486484153190006341676) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 9150593984532266614870) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798679) (lf 82473304375316) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 122887) (lf 3244315) (lf 936857579513495584) (lf 122887)) (node (lf 3959775243) (lf 1026922978548154426) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 9371783757939645825076) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 1022407285433204758) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 127555697705016) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 139647037456468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 1144034160575987766) (lf 16040845455) (lf 16040845455)) (node (lf 909355) (lf 1022431476434206768) (lf 909355) (lf 909355))) (node (node (lf 5972893717) (lf 3473791) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 783720898799976492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8855419052257054507084) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 9395503116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013838499) (lf 918833285130780677) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 6862999539014284247086) (lf 69823216705591) (lf 69823216705591)) (node (lf 794701) (lf 8855473103149164445786) (lf 794701) (lf 794701)) (node (lf 136905775456473) (lf 7969822183543728963604) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598021) (lf 3440941) (lf 103365099356196) (lf 598021)) (node (lf 33538393350157) (lf 963882476215304197) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 9371909858729212428340) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 1022420479841370138) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 3342687) (lf 7969876249829001691198) (lf 5436219409)) (node (lf 11879702701) (lf 1035947767908483077) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 8265060181606887161914) (lf 16174948557) (lf 16174948557)) (node (lf 1663147) (lf 855787289937690684) (lf 1663147) (lf 1663147))) (node (node (lf 1270064576834265098) (lf 94563637493765) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136309) (lf 918828887084285996) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 1117010363385823316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 118756651761676) (lf 2056439) (lf 2056439))) (node (node (lf 99517413531813) (lf 1080962875676033076) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685090993) (lf 837765193840148526) (lf 12685090993) (lf 12685090993)) (node (lf 15101321431) (lf 9372026978707803340900) (lf 15101321431) (lf 15101321431)) (node (lf 208914994790460) (lf 84672461881366) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 10335027226) (lf 286739)) (node (lf 1384489) (lf 119855827861558) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8855419035764380090414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 15234859020) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646745) (lf 3309881) (lf 107763280150566) (lf 1646745)) (node (lf 130304812884109) (lf 1144026464598868044) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448781) (lf 102260219002934) (lf 5436448781) (lf 5436448781)) (node (lf 108807751456828358694338600) (lf 2056224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161207443) (lf 3375473) (lf 122059079008326) (lf 14161207443)) (node (lf 12550824083) (lf 1117015861816655968) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 9371927876426256826426) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 1044959921408114758) (lf 8523751535) (lf 8523751535))) (node (node (lf 12617728140) (lf 810743599364210734) (lf 12617728140) (lf 12617728140)) (node (lf 11584834534455804051498) (lf 1008900880974118956) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454570696) (lf 1117024657037197396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 7231970431693979353102) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 3195157) (lf 846777889042399264) (lf 1597603)) (node (lf 12416524453) (lf 918836587491065914) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 918833285130797108) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195))) (node (node (lf 9887652990688889487364) (lf 3211591) (lf 7231970454783723536440) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 126452763508820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415695) (lf 126450682986550) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803241) (lf 1022421580158320678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777044238889312262) (lf 3187075) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447573) (lf 1117019160351539302) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 1026932871938080844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 16846225512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122058542596238) (lf 1026916381478387758) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685107381) (lf 8412724198492798189612) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868826) (lf 9371972927815693402198) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712130791) (lf 846758097832902676) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1171591) (lf 3244321) (lf 14898937888) (lf 1171591)) (node (lf 11611234443) (lf 1080966174076698682) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 8486421107193269551156) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 1022420479572934678) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11745222795) (lf 3424599) (lf 104466221613116) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1008923970718318597) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 1117015860944044086) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941731) (lf 11811971120) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 8925921287) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930791) (lf 9150368781461153497132) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 91268860657676) (lf 974965) (lf 974965))) (node (node (lf 8338730055520019054755) (lf 98964972666932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 8264952088618760306734) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 9372063002007264231514) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641107641) (lf 8191201126827155750932) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598041) (lf 3440943) (lf 114360215797796) (lf 598041)) (node (lf 90673421238059478307651620) (lf 981896878013235276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 9371927873127721943092) (lf 1679563) (lf 1679563)) (node (lf 9076843046387410583718) (lf 1022439171539320858) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 3424613) (lf 114361960628286) (lf 11879456909)) (node (lf 16174686383) (lf 1080983766262743130) (lf 16174686383) (lf 16174686383)) (node (lf 16175079633) (lf 981886979388637242) (lf 16175079633) (lf 16175079633)) (node (lf 925805) (lf 1022435875286089788) (lf 925805) (lf 925805))) (node (node (lf 1794203) (lf 981879282806915077) (lf 1794203) (lf 1794203)) (node (lf 11511308765289750364200) (lf 1144008871808253996) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348809) (lf 1035947767908483156) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056419) (lf 81373390077966) (lf 2056419) (lf 2056419))) (node (node (lf 8412490009117514285188) (lf 1144013269854748677) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12752224432) (lf 9150422825756193669166) (lf 12752224432) (lf 12752224432)) (node (lf 14967070935) (lf 9372063014101892137072) (lf 14967070935) (lf 14967070935)) (node (lf 1720444884563640414) (lf 90170020102166) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 101165404979226) (lf 1204357)) (node (lf 7046766631) (lf 125353251864630) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 8855446057362144362542) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 1022408384407977998) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3473723) (lf 122056931524646) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 117656804573268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1116994970222805046) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608659657) (lf 1022420480512458788) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 127557308317776) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1144037459715145824) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 9150593969139103825978) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 1022439175163199568) (lf 8523735087) (lf 8523735087))) (node (node (lf 14966546583) (lf 837765197128482862) (lf 14966546583) (lf 14966546583)) (node (lf 105016045559963) (lf 1116987273641623596) (lf 105016045559963) (lf 105016045559963)) (node (lf 9150593986187843141784) (lf 8412697199984778100822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 108861181181966) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 172037) (lf 3326229) (lf 12616957984) (lf 172037)) (node (lf 15637881001) (lf 102263641767994) (lf 15637881001) (lf 15637881001)) (node (lf 14430036163) (lf 1080962874132054068) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3342663) (lf 104465953177656) (lf 11610988683)) (node (lf 97318524510351) (lf 131950455947348) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845521) (lf 1008923970718318646) (lf 16040845521) (lf 16040845521)) (node (lf 9150634525732254580904) (lf 1022435873809694758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 963853893275631750) (lf 3416479) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 1144046255204073477) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1144026463994544204) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 6051198665889813790732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 158336117121048) (lf 1080959577141149742) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685107381) (lf 9371954890327439704108) (lf 12685107381) (lf 12685107381)) (node (lf 6510305365) (lf 8412724223781565628506) (lf 6510305365) (lf 6510305365)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 57349) (lf 3195173) (lf 7010510435711887654948) (lf 57349)) (node (lf 12550758563) (lf 1144016568389681157) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 1008905279020630068) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1022439171270885398) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3277145) (lf 108864268189756) (lf 2214731791)) (node (lf 62125695688745) (lf 1080981565829988357) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 1144039658134208566) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958115) (lf 882806688678707256) (lf 1958115) (lf 1958115))) (node (node (lf 14563877013) (lf 125353386082309) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 810742496564248620) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 9371972922318135263308) (lf 122609976533143) (lf 122609976533143)) (node (lf 811059) (lf 101164465455116) (lf 811059) (lf 811059))) (node (node (lf 88253503491431971867082756) (lf 981883683739484212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 918829986595913774) (lf 17114325167) (lf 17114325167)) (node (lf 1576312652513886294) (lf 9371972933313251541088) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1121531563521802424) (lf 104463537258516) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1187975) (lf 3309873) (lf 7010555472807673069606) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 1026932874152804428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 9150593965840568942644) (lf 1663171) (lf 1663171)) (node (lf 66527500755045) (lf 124805710135328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3359079) (lf 7674737355146901635140) (lf 1204243)) (node (lf 16174686381) (lf 1117012563281772634) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 1080966172667183162) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693645) (lf 16845865020) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698111115) (lf 1008900883457245228) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 8264979109117012951084) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1026943867054456916) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 792711602964267022) (lf 1859763) (lf 1859763))) (node (node (lf 1368103) (lf 112155286749189) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 8265060175009817395246) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 1022401787203895308) (lf 1827035) (lf 1827035)) (node (lf 14093884494345342271550) (lf 7010555464011580047382) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 548869) (lf 9408965512754617893054) (lf 104463671476246) (lf 548869)) (node (lf 88859811120682653817520134) (lf 8926167094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 1026916379263664174) (lf 14161584323) (lf 14161584323)) (node (lf 2089183) (lf 1022413881831981068) (lf 2089183) (lf 2089183))) (node (node (lf 1253509) (lf 3408183) (lf 101166210285606) (lf 1253509)) (node (lf 103915728511141) (lf 1080976069681348684) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 9371972909123995729972) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 124807723647008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812127763) (lf 3309929) (lf 118760409858116) (lf 1812127763)) (node (lf 3691421747) (lf 1144034161180262490) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 9150548933142830039098) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 16845881406) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 1035922481355735084) (lf 10403094669) (lf 10403094669)) (node (lf 16711622825) (lf 918828887621337132) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509769) (lf 1035953265466703956) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 7305658328797149446158) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335431) (lf 3326221) (lf 127553684439066) (lf 1335431)) (node (lf 7046832169) (lf 136347495350277) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 9371972905825460846638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101313232) (lf 1044959917650018318) (lf 15101313232) (lf 15101313232))) (node (node (lf 9597722763) (lf 3350935) (lf 104465416306736) (lf 9597722763)) (node (lf 34637904994343) (lf 123151745449991) (lf 34637904994343) (lf 34637904994343)) (node (lf 936861435992506508) (lf 1035940071326974006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835915945) (lf 1022439172210409508) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12147925139) (lf 3539315) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 1117018060839911524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369429) (lf 9371972912422530613306) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 1044959922616074328) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966513807) (lf 95663149137925) (lf 14966513807) (lf 14966513807)) (node (lf 9224227823600260169882) (lf 9371909854331165917228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586587) (lf 8412724221582542372950) (lf 6107586587) (lf 6107586587)) (node (lf 8523800679) (lf 675621310113693716) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1351813) (lf 3293463) (lf 936856480001851424) (lf 1351813)) (node (lf 3959808043) (lf 1008908577555300357) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 8264979113515059462196) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 16845537300) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 114361557975096) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 139646433132549) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939791) (lf 1035947767908483126) (lf 14966939791) (lf 14966939791)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8265123241897275113548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 84671790792716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2617548835) (lf 98964972421172) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 9150666019036560490540) (lf 12685058221) (lf 12685058221)) (node (lf 745549) (lf 8486529214475047567450) (lf 745549) (lf 745549)) (node (lf 13872496543863466164280) (lf 6936804515414115024916) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 139269) (lf 3227943) (lf 101166076067876) (lf 139269)) (node (lf 33538124898317) (lf 112159112200268) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564270277) (lf 8043744285419708792884) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 1022407285701640218) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3162463) (lf 8560289152679581302844) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1026940568519524357) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 1144050653250650166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859755) (lf 12348842040) (lf 1859755) (lf 1859755))) (node (node (lf 50031738707979) (lf 94566925910060) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 8855247897879028072492) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9372026965513663807564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007267) (lf 107761535320076) (lf 2007267) (lf 2007267))) (node (node (lf 99517413499043) (lf 1035926879268028468) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341497) (lf 1080959575597170734) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862875) (lf 9372026976508780085344) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056411) (lf 118757188632596) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 118757322850326) (lf 155659)) (node (lf 1035920284480454790) (lf 117656804573238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042054213) (lf 8265105211006091182126) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 1022431474018287628) (lf 6510338081) (lf 6510338081))) (node (node (lf 1384593) (lf 3211577) (lf 8560145025396877279270) (lf 1384593)) (node (lf 130304007577741) (lf 1117004866834595916) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996941) (lf 9150666023434607001652) (lf 5167996941) (lf 5167996941)) (node (lf 66527500738601) (lf 127558583386144) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 3457387) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 12148170915) (lf 1035951068658057312) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 8486484160886587736122) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 1022431477910601798) (lf 15906480301) (lf 15906480301))) (node (node (lf 103364428988556) (lf 1144008871808172037) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638710399003) (lf 9150503889449974857772) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 1080990361923141716) (lf 136903762043033) (lf 136903762043033)) (node (lf 958549) (lf 7231952417295469838350) (lf 958549) (lf 958549)))) (node (node (node (lf 1597579) (lf 3260687) (lf 11140382752) (lf 1597579)) (node (lf 12416524455) (lf 139646432886791) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 9372026949020989390894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3260741) (lf 118759067680816) (lf 10403045515)) (node (lf 34637770711055) (lf 125351037140999) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027648652) (lf 119852807913526) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835899593) (lf 1022413883576811558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10256632912558071889926) (lf 3424633) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996995749) (lf 1144039658738401380) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385237) (lf 963882476215369804) (lf 5973385237) (lf 5973385237)) (node (lf 17114718383) (lf 1044959923018727518) (lf 17114718383) (lf 17114718383))) (node (node (lf 122056126677134) (lf 981880382318559237) (lf 122056126677134) (lf 122056126677134)) (node (lf 4094124077) (lf 8855419034664868462636) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287405265141786) (lf 9371954913417183887446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986798647) (lf 84672327663636) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 188423) (lf 3277083) (lf 13288128544) (lf 188423)) (node (lf 11745468587) (lf 1026922978682372154) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 918833285667848244) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 1022408384944848918) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1215997189231337478) (lf 3490133) (lf 7674701321951836094524) (lf 1215997189231337478)) (node (lf 8781442908838841073806) (lf 981902372551442437) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 1026943867054456886) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 811051) (lf 972874283179769904) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930803) (lf 8043564137036567134252) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110881991) (lf 9150566957436944203852) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919390896) (lf 6936714439023520940044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476983971) (lf 918833288956182580) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 7527082325669036064814) (lf 69823216705583) (lf 69823216705583)) (node (lf 696397) (lf 9371981937213971415130) (lf 696397) (lf 696397)) (node (lf 136905775325369) (lf 8191183112428646236180) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 204817) (lf 3457325) (lf 104464611000356) (lf 204817)) (node (lf 33538124849165) (lf 963882479503720524) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 8265123228703135580212) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 1022421579353014298) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731956877) (lf 3514795) (lf 107764890763326) (lf 9731956877)) (node (lf 132503030849709) (lf 1035947767908483079) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 8486421110491804434490) (lf 14027432081) (lf 14027432081)) (node (lf 9224444023323630321834) (lf 1022421581634715708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1269907) (lf 94566926155820) (lf 1269907) (lf 1269907)) (node (lf 66524279136297) (lf 94563637575724) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1144031961552699476) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 122055186694156) (lf 2023651) (lf 2023651))) (node (node (lf 125906229469349) (lf 1116991671687872517) (lf 125906229469349) (lf 125906229469349)) (node (lf 104466222612656) (lf 8043618181331607306286) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114603743) (lf 9372063007504822370404) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 828744798566613014) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 90170288537626) (lf 548883)) (node (lf 2751782949) (lf 123154228576310) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 9150566940944269787182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 16845471756) (lf 6510288977) (lf 6510288977))) (node (node (lf 1646761) (lf 3359035) (lf 108862791794726) (lf 1646761)) (node (lf 6936768500368374268044) (lf 117653516222469) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167947789) (lf 981886979388424246) (lf 5167947789) (lf 5167947789)) (node (lf 108807751488355205353373736) (lf 1022408385884373028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 3408241) (lf 127556637229126) (lf 14161240211)) (node (lf 837768498751226002) (lf 1117015861950873696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698602707) (lf 8412724206189379584058) (lf 14698602707) (lf 14698602707)) (node (lf 7584210991) (lf 15235334214) (lf 7584210991) (lf 7584210991))) (node (node (lf 12617678988) (lf 810743599498428462) (lf 12617678988) (lf 12617678988)) (node (lf 11584834534455803985946) (lf 1026915279752036396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008925627905540248) (lf 1144046255204073556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 103363622961166) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 12348489760) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 918836587625283642) (lf 15637749925) (lf 15637749925)) (node (lf 14430052551) (lf 98961684086836) (lf 14430052551) (lf 14430052551)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 9887797105876965343236) (lf 3227975) (lf 7674692312553558081592) (lf 9887797105876965343236)) (node (lf 91277957943850287122137102) (lf 126452897726548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966988999) (lf 131948912214070) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579048063176) (lf 1022424878693253158) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 134702859493557) (lf 1117019160485757030) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 1035940071327039564) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 639588115048153100) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 999903581216882830) (lf 1026916381612605486) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12685107373) (lf 8486511174787770613804) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331803290) (lf 9150666042126304673878) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16712130775) (lf 882786895388737556) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1237127) (lf 3277089) (lf 15570108448) (lf 1237127)) (node (lf 11745452195) (lf 1080966174210916410) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 9150503893848021368884) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 1022425977131155478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1433743) (lf 3178841) (lf 8191237177614407335996) (lf 1433743)) (node (lf 1450033) (lf 1026938369496236037) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 1144037459110920246) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056429) (lf 15235153968) (lf 2056429) (lf 2056429))) (node (node (lf 12416393367) (lf 112159246352389) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 9371729710346070769708) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 9150593979034708475980) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 96766418878476) (lf 958515) (lf 958515))) (node (node (lf 1351717) (lf 98961684070407) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 8412526041208705155118) (lf 1564859) (lf 1564859)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 103364025614356) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598057) (lf 3457327) (lf 118758262374436) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1008918473160097797) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 8412724202890844700724) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 1044959918455324698) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3457381) (lf 118760007204926) (lf 14026940557)) (node (lf 11879686313) (lf 1080983764853276679) (lf 11879686313) (lf 11879686313)) (node (lf 15101206673) (lf 1008908577555513402) (lf 15101206673) (lf 15101206673)) (node (lf 7584194637) (lf 1044959920737026108) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627475) (lf 981879285692973100) (lf 12550627475) (lf 12550627475)) (node (lf 94300641405253634983526424) (lf 7527109346167288709164) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769431) (lf 1080983764853276756) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403))) (node (node (lf 8412526037914533249156) (lf 1144013270325116980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12752191664) (lf 9371783754641110941742) (lf 12752191664) (lf 12752191664)) (node (lf 140202699612375) (lf 1022395190134030348) (lf 140202699612375) (lf 140202699612375)) (node (lf 1720444884563640382) (lf 6789149499130388987926) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 103364428267546) (lf 1335429)) (node (lf 3288670245) (lf 126452763508790) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 9150593962542034059310) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 1022413881966198798) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812045835) (lf 3506491) (lf 127554489745446) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 119852807913477) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1144016568389681206) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608659625) (lf 1022421580024102948) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10182981044251920580612) (lf 3359091) (lf 122060286967896) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 1035953267547095140) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 9371954898024021098554) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 1044959922079203408) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819062927) (lf 837765197262700590) (lf 12819062927) (lf 12819062927)) (node (lf 9224227824150620029098) (lf 1144008871808499756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454455960) (lf 8486484176279750525014) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 114358739402766) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 303109) (lf 3162391) (lf 936853181466918944) (lf 303109)) (node (lf 8560118009301034123428) (lf 963872583764852794) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777987) (lf 1144013269854765108) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 1022431474555158548) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3178833) (lf 7969876246530466807864) (lf 13758472331)) (node (lf 105015240155303) (lf 136347495596037) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966988943) (lf 1035945568885194806) (lf 14966988943) (lf 14966988943)) (node (lf 9150666052579047833768) (lf 1022439172344627238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1144046255673950320) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 8043744298613848326220) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074417) (lf 6936642381429482881036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 158336117121040) (lf 1116988373152940037) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685107373) (lf 8855464070661142249516) (lf 12685107373) (lf 12685107373)) (node (lf 6510305357) (lf 8486511200076538052698) (lf 6510305357) (lf 6510305357)) (node (lf 1144050661371723990) (lf 90169885884436) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 139271) (lf 3227941) (lf 91270471270436) (lf 139271)) (node (lf 12550758539) (lf 1144016568860000314) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 1026919677798547508) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1044959918186889238) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473615) (lf 3342681) (lf 8191291220809935880252) (lf 3288473615)) (node (lf 62125695688721) (lf 1080981567373705302) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 1117019159478976566) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056431) (lf 1022425979412856888) (lf 2056431) (lf 2056431))) (node (node (lf 14564139161) (lf 131950455947269) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 8043591158634331406380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 8855473095452583051340) (lf 135804653068439) (lf 135804653068439)) (node (lf 679987) (lf 7010609501709550452748) (lf 679987) (lf 679987))) (node (node (lf 88255274378863047984037892) (lf 1008905279020367877) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 95663149203502) (lf 2089151) (lf 2089151)) (node (lf 12913288357932669026390) (lf 8855473106447699329120) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9187586568371679461560) (lf 7305793440084505690132) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1253511) (lf 3375413) (lf 96768163708966) (lf 1253511)) (node (lf 97318390292645) (lf 1026932874287022156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794251) (lf 9371954894725486215220) (lf 1794251) (lf 1794251)) (node (lf 57731273498697) (lf 124806381305888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3408231) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 16174686377) (lf 1117012563415990362) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 1116994970223018042) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693613) (lf 1022431477373730878) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698373275) (lf 1008900883591462956) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 8412553061706957799468) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1035951066443415636) (lf 66526426865689) (lf 66526426865689)) (node (lf 1728691) (lf 936826793187606542) (lf 1728691) (lf 1728691))) (node (node (lf 30239724216359) (lf 112159112134710) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033730115) (lf 8855355985369596788782) (lf 5033730115) (lf 5033730115)) (node (lf 17114587355) (lf 76972457984012) (lf 17114587355) (lf 17114587355)) (node (lf 1148555360443678942) (lf 96767089967126) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 107762206408726) (lf 155655)) (node (lf 127005338427555) (lf 9060384822) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 1080959575597416494) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1022420478901846028) (lf 1843297) (lf 1843297))) (node (node (lf 1384581) (lf 3424567) (lf 7010609516003201613862) (lf 1384581)) (node (lf 97318390243469) (lf 1080976069815566412) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 8855473082258443518004) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642341) (lf 124807857881120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3359083) (lf 8560289157077627813956) (lf 10134659219)) (node (lf 3959857203) (lf 1026943867054456837) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 9371909862027747311674) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177901) (lf 1022425980218163268) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684845205) (lf 1080958477495304236) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 8043699245025388494892) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 1080989262411497556) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 91268994875406) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597575) (lf 3162383) (lf 828752495148040224) (lf 1597575)) (node (lf 7046897705) (lf 136348368306230) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 8855473078959908634670) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709958062288) (lf 15234875406) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10403029131) (lf 3547567) (lf 107763951239216) (lf 10403029131)) (node (lf 26941189316623) (lf 123154362794068) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1117004865827602486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 1044959919126413348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147957909) (lf 3252619) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 1117018059967332359) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933445) (lf 9150666026733141884986) (lf 5704933445) (lf 5704933445)) (node (lf 1958119) (lf 14496325720) (lf 1958119) (lf 1958119))) (node (node (lf 14966841495) (lf 95666437783598) (lf 14966841495) (lf 14966841495)) (node (lf 1548349) (lf 8265123224305089069100) (lf 1548349) (lf 1548349)) (node (lf 6107521051) (lf 8486511197877514797142) (lf 6107521051) (lf 6107521051)) (node (lf 8523800663) (lf 6124994653782087483412) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1613957) (lf 3326231) (lf 972885277557686304) (lf 1613957)) (node (lf 3154468875) (lf 1008908580172857402) (lf 3154468875) (lf 3154468875)) (node (lf 4899528773) (lf 8412553066105004310580) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 1022401787874983958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3342673) (lf 118759604551736) (lf 1171471)) (node (lf 105015105872015) (lf 139646903238740) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 1080983764853276726) (lf 14966907023) (lf 14966907023)) (node (lf 909411) (lf 1022420481317765168) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 783720896786710572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 8412697194487219961932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 882782497342226444) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11208532131) (lf 837768495663366196) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 6510256205) (lf 9150612001129799385178) (lf 6510256205) (lf 6510256205)) (node (lf 13872496543863466033208) (lf 7231952420594004721684) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204805) (lf 3309863) (lf 7010609514903689986084) (lf 204805)) (node (lf 33538393350181) (lf 112155823800327) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 8265105214304626065460) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 1022408385213284378) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288604689) (lf 3244383) (lf 122058407919676) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 1026940570734198874) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027432137) (lf 918836584202731578) (lf 14027432137) (lf 14027432137)) (node (lf 2056395) (lf 15235219512) (lf 2056395) (lf 2056395))) (node (node (lf 1270064574753816586) (lf 837764097616855084) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772813353) (lf 9371756731943835041836) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 9372062994310682837068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 125905692565667) (lf 1035926879402246196) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819341489) (lf 1116988373153005614) (lf 12819341489) (lf 12819341489)) (node (lf 15101321435) (lf 9372063005305799114848) (lf 15101321435) (lf 15101321435)) (node (lf 2056379) (lf 122055723565076) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 122055857782806) (lf 286731)) (node (lf 1035923583082487942) (lf 119852807667717) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042086981) (lf 9150548926545760272430) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 1022439170599796748) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1646737) (lf 3227961) (lf 104464745218086) (lf 1646737)) (node (lf 103915460010125) (lf 1144026463994478597) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448837) (lf 9372026952319524274228) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642313) (lf 811040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 3539307) (lf 114362497499206) (lf 10403111059)) (node (lf 12148170899) (lf 1080987063388209157) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 8855419042361449857082) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999))) (node (node (lf 10335977612) (lf 1144008872278605868) (lf 10335977612) (lf 10335977612)) (node (lf 33539064422427) (lf 963864884029325356) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930377) (lf 1117019159478976596) (lf 136904298930377) (lf 136904298930377)) (node (lf 958517) (lf 101164599672846) (lf 958517) (lf 958517)))) (node (node (node (lf 1335443) (lf 3326223) (lf 936845484885409824) (lf 1335443)) (node (lf 15637749927) (lf 139647037456438) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9372062977818008420398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 124804502126612) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 122057602613296) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 125353386082388) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415751) (lf 123151745450038) (lf 14027415751) (lf 14027415751)) (node (lf 136904835899561) (lf 1022418281623388198) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777027746147745798) (lf 3449251) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 1080990363332509798) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 981896874993287244) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958063) (lf 16846143582) (lf 1958063) (lf 1958063))) (node (node (lf 122058542629014) (lf 981880385204600878) (lf 122058542629014) (lf 122058542629014)) (node (lf 4094074925) (lf 9150566939844758159404) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 8486529212276024311894) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 738671705165398036) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 319495) (lf 3178785) (lf 13959299104) (lf 319495)) (node (lf 11611234467) (lf 1035930177802911802) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 8043699249423435006004) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 1022413882503069718) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11745239183) (lf 3359063) (lf 7969849227131725791292) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 981902375437156438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 1035951066443415606) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13355938164704931299370) (lf 1022439173015715888) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5972959257) (lf 95666571689989) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 9371927886321861476428) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367650955440) (lf 90169349013516) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013854883) (lf 918833285130780679) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672815) (lf 810743596075876398) (lf 69823216672815) (lf 69823216672815)) (node (lf 1567305452923551820) (lf 9150666044325327929434) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 136905641238745) (lf 101165002326036) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 335889) (lf 3522861) (lf 107763145932836) (lf 335889)) (node (lf 59927477723173) (lf 981896874993221637) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 8855419039062914973748) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3375461) (lf 108864402407486) (lf 11879456911)) (node (lf 11879702697) (lf 1035947770123173978) (lf 11879702697) (lf 11879702697)) (node (lf 15101206729) (lf 9371864826031473524794) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 1022425979681292348) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 94563637493767) (lf 1269899) (lf 1269899)) (node (lf 66524279136281) (lf 981879282806997036) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 125906229502117) (lf 1116991672560844852) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466222612656) (lf 8264979110216524578862) (lf 104466222612656) (lf 104466222612656)) (node (lf 1843423) (lf 9372026979807314968678) (lf 1843423) (lf 1843423)) (node (lf 69826975096895) (lf 10066591766) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 91269800181786) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 123154362794038) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 9371927869829187059758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510288929) (lf 1022398488803180558) (lf 6510288929) (lf 6510288929))) (node (node (lf 7379454317793767374980) (lf 3391803) (lf 114360350015526) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 117656670355540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1008908577555300406) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404901) (lf 1022413883442593828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 118761215164496) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1144037459110920197) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 8486511182484352008250) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 16845946950) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111055) (lf 95666437537838) (lf 10403111055) (lf 10403111055)) (node (lf 11584825526706189451290) (lf 1035922479140995116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570648) (lf 1144050653250650196) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114405) (lf 104463134605326) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1089541) (lf 3277077) (lf 855787287454646304) (lf 1089541)) (node (lf 12416589993) (lf 102260219002885) (lf 12416589993) (lf 12416589993)) (node (lf 15503794375) (lf 981883680853508148) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3260743) (lf 8191201146618365050936) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 131948912214021) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040730823) (lf 136347495596086) (lf 16040730823) (lf 16040730823)) (node (lf 9150666052579048063144) (lf 1022425978204897318) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 1144040758115811430) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1080976068271833164) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992432) (lf 7674485122781442850828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 158331889188880) (lf 1035923580733145134) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548475) (lf 8855446056262632734764) (lf 1548475) (lf 1548475)) (node (lf 1126020317460381850) (lf 9372026971011221946454) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783975) (lf 9932374036) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1368199) (lf 3326241) (lf 6789149506826970382372) (lf 1368199)) (node (lf 12550791339) (lf 1116994970222804997) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 9371864822732938641460) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 1022431474689376278) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3211609) (lf 107764756545596) (lf 1187857)) (node (lf 26941189365777) (lf 1026938369496236039) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 1035953265466703926) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941707) (lf 16845766704) (lf 1941707) (lf 1941707))) (node (node (lf 14563877015) (lf 9060384773) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 810742494550982700) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 9371954907919625748556) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 6936804511016068513804) (lf 974947) (lf 974947))) (node (node (lf 55528357437477) (lf 98965106884660) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 8855247898978539700270) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 8855464099248444571744) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933528) (lf 7231979442191768993812) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 122056797306916) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1008918475643289676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 8486511179185817124916) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 16845586458) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3506533) (lf 122058542137406) (lf 14027202705)) (node (lf 132503030833321) (lf 1080983766396960858) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 1026922976333430842) (lf 16174948497) (lf 16174948497)) (node (lf 7584194605) (lf 12617277500) (lf 7584194605) (lf 7584194605))) (node (node (lf 14698111123) (lf 981879285827190828) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 837764094328520748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287332425) (lf 1117012562409111636) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 82472901722126) (lf 2056371) (lf 2056371))) (node (node (lf 8412526040113556504708) (lf 1144013270459334708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12617973936) (lf 918829987132964910) (lf 12617973936) (lf 12617973936)) (node (lf 14967070935) (lf 1022398488668962828) (lf 14967070935) (lf 14967070935)) (node (lf 1720444884563509310) (lf 8560036930209727168534) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 104463939911706) (lf 1597573)) (node (lf 3825541157) (lf 126452897726518) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 9371954891426951331886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709958062288) (lf 1022420479036063758) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1812062219) (lf 3522875) (lf 101166881374256) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 119855693643860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 112155823800374) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 1022425978070679588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 127557845188696) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1035953267681312868) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 8486529196882861523002) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114734831) (lf 15235416144) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966546575) (lf 918829986595848197) (lf 14966546575) (lf 14966546575)) (node (lf 9224227824150620029082) (lf 8043744281021662281772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 118756785979406) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 565253) (lf 3211543) (lf 972881979022753824) (lf 565253)) (node (lf 1400875) (lf 963872583899070522) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 7527109350565335220276) (lf 127008023044291) (lf 127008023044291)) (node (lf 64328208785445) (lf 1022439171136667668) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11611021453) (lf 3211601) (lf 8191237175415384080440) (lf 11611021453)) (node (lf 97318524477583) (lf 136348368306260) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 1117010363385823286) (lf 16040730767) (lf 16040730767)) (node (lf 9150666052578913616040) (lf 1044959919260631078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 1144046255808168048) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 8265105227498765598796) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1297089471455625232) (lf 1116988374025961518) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685058221) (lf 9150611975841031946284) (lf 12685058221) (lf 12685058221)) (node (lf 794715) (lf 8855446081551400173658) (lf 794715) (lf 794715)) (node (lf 2039929) (lf 7010510426915794632724) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204807) (lf 3260709) (lf 96768029491236) (lf 204807)) (node (lf 6862972516324592599178) (lf 1144016568389681159) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 1080962874132299828) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 15234940950) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957263) (lf 3359067) (lf 114361826410556) (lf 5435957263)) (node (lf 62125695672361) (lf 1008926169741606917) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396644407632368042000) (lf 1144040757645852726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091))) (node (node (lf 972878684850667668) (lf 136348368306183) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 9150621000632472748108) (lf 135804116066455) (lf 135804116066455)) (node (lf 13651122103079349665842) (lf 8191201122429109239820) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88255274414891845003001860) (lf 1026919680013271092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 981880382318624814) (lf 12819325103) (lf 12819325103)) (node (lf 1576329145255452762) (lf 9150621011627589025888) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1121531562716496056) (lf 8191237155624174780436) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1384583) (lf 3424565) (lf 7010591501604692099110) (lf 1384583)) (node (lf 97318390292621) (lf 1035940071326973957) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 8486529193584326639668) (lf 1663115) (lf 1663115)) (node (lf 66528037642343) (lf 124806918242336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3424615) (lf 108864805060676) (lf 1812111379)) (node (lf 16174686353) (lf 1144034160575987717) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 1144016568389894202) (lf 123709085556881) (lf 123709085556881)) (node (lf 893005) (lf 1044959920871243838) (lf 893005) (lf 893005))) (node (node (lf 12550627475) (lf 1026915281966759980) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 8855274919476792344620) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1080987063388209236) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9224480056518695862450) (lf 9529720846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 56628540203047) (lf 112155286749191) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570601027) (lf 963865983540953134) (lf 5570601027) (lf 5570601027)) (node (lf 17114587351) (lf 124803965255692) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 101165136543766) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p35725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d437486dd0fce1d3477d89e301ea0a6c1bf8a4d15ce311a526c3ab16c1278e1bf89e322ce292c1d589de93c729341d589e29303490c4da876b0ec61f6435986b11df649141d58980a48b1f9c92283f693031ddc374876316c20d141d680432496260491c83f6a4970bec1fb4b6193c6277c1d6809724722d8405f829aa48726d43bb876b0fce1d8c5be86a71df60e1c3ed8ee902b60d14722831d188e0fdc1d682fb16c12df63b587630fae05743ec4ae7875e2df24dace930ec61dac4da87d924861b749298ae70e9a492c3b1876b0fb21ac435986e70dba0bfc04b917b00a6134292ac81f126a20fa573c6b10d662b9a928c5d51b352b9e3f292510fca170c27b8ae6a4a71d8c3b589b50fb21ac43ed92430fca02142c8815b1c8a494c27584271e1614c4928d2510b7e35c2929c7e51e4218646dd85c31af5492627b874c95cf2ba45738096a48b29345259238a2e3216c40949b5a4921a7c358823b24861ba436e83e507d60e1c782874d1dae13dc8b889b51d860b2c15289b2936b1f8c1c38b2d0fce459c9228a4d079a26d240bc817023a244441b466580ee199446d52519ae235ec2e284fd1a6549369268814a49f2364926c9271181492e79086e7008e01042538f0b1c2a124453d52498dba491e1f58748a48b1ba436e9185012e014c169485d924e2172596cb2b165a025a921c76b0dba1d8c353874924830fac3ec523f81e2025a91ec15d012d48ee17983f4a4730bfc17e8096a46f1c8c16752358fca1cac23e88050ede16c290dc7e50b6a16cc36f921aa467484c2db86ed0a3a146c1299231849e00d28a9c17122a548be189831123a948b63f187b70e4a1ffa915c3cb2335234e49788d2a453057411b922781ee025a44fc8a7113d4896444922392362402896c5f1225946be1e591ae9287250c44a87f524431d641c951e789b2479a90fd15b126d487639b82d50595486e3b78804a4330edc0be91f6a42f0edc8fb52158f4a1c5c3f952138dc61de42db521188fa1bb2907c4eb09a1483623984a2a24b119c04b51238fce448c1d1912506220c4c8ec484992662122905c8552413199403b51238fce1bac12d825d2245481e429888f924e223a902c6f30e71224e4748892a407143c2a252018cce1aea8ffc7050e8d47f638987f2a3f71c8c3a6490d921a1b3a8fcc71f0ff9475e3dc87fc92731f9c3be83110626475c2dc480b901624e2407c80f126e1faa8fbc7e704ae0f4c1d051f584ae1bb28f9c0d509a547c638680c30535237e4a288dea3df1c843a351ed8e3e200a8f5c78d18c1466e3d487f68b2f01dc8cd83788b27164c0498596a3d31f9c1f08804a3cf0b5439c456992261ce22b1c5690ede158a8f2c71b0f520f3c3fa51e38e421bb28f0c47f08f600d28efc7a50e2e1fd2331c62f0cc5471e23991c6a3bb08bc1148652a3b718d431c820a920f203c48386ce91c31b3c49b8945120d203640688e0a3b3120c8ebc4810069475623c84750069474e33c8660a3a323fc4a451cf8c6e18e401a51cd8a2a17dc2dc51cb927224ec48a51c9a24e244a438c6f723721cdc43889451225471e386918aa38b1c4c3fa51c381aa095c1ef82cea38346ac4a151bf8b8631828dec87311ff24bc47f51bb848a0ac28dcc24105b20ac28dbc9490fe546d63fd91a5a34a0ac28d9c3c3052d46c6061829ca35f0c241c951ad848a0c241cc51ab928a24da8d4c7fb234a0ad28d3c91b10e9469643a891b1295468e1048729041946860838128a33f015c104872922e946761bb807723372244332c911102d0b0602b86650582082a8ccc04701561264062434b808a08a40e381f486830d043b4834aa32f015c11582bd041146560a380ff023606ec8c9c83302d724d4428416982d600340b4519181c206da085c10d02161dfa2d7c30b0739153e3b8877d0ac1147e2a4854f0efd045608a85af0a3d463e0218159012d4636333846122f9412e0e381f2a087410c22484472089410e825844f20851306260918d088612d420084a2a31b116c22e84a2a3171f9c12886eca3131c9c8c3c4730dd945f602b917ca30b015c1168096a307088c1b8400f801e000410f81daa3030934386917f88ee1bb28bec20d0066110a8bdc05908c2025a8bcd0550e66413a42dc93510b545be02b916ea2eb08a48ba5177801e00040ed86fd03bd45d602b81c7041945ce15e916ca2e3015c116916f841a007404b516d80ae08ac10748b1926622c28b4c7e30f6245a28b5c4f9012d45a639683db0ffd459e1c28387012d45962358096a2c7060c8b0c3d522a944f63f285e32279457e0458594a2bb1cbc26b515b928a22528acc3090f520e648abd1350fe91ade35b85b8a2ab1f9c8a9c251076a0e828a8c0d5059d0e561e6871b048a1fe489a8394a26318b43c986fd226145263f29148a29f0c2c1a4514982e617ec8a4514d8c6619428a5c7e508ee16da8a4c47d0b69451e06a81b0a28b0dfc1a2514388ca1f5a8a0c41b006944fe3f285150be644f623e85b0a2771f9428a85f308fa16e289cc78f0e020ebc3f551378fee1fe43a986c10fd544d64a388979276225a899c307072544c60ec8644a25f17246c649098d9e251c49d8908a25b1f8c1ee8802a2570c4410651298802116c3cb8422a24f25144a151258b6e1df41d151238b6e1ade28d851d00691ad635a80950d6d) (ReplayFast.packedGroup 6 0x226c48d887512021c8415892bd0cc1225636e888120f60b5c7a88305078e076444a905b1335225636e888120f60b5c7a881d9003a1c043c78079010e08241e38241149e44cc44a89450e424afa527c1d92562011494c8a4ea37b4a444b0508b83fe198283fc041008a4a444b3507b808201141d38fbf136a271c1d789669f7f0bec14f42d791023efc16b89c490d31c6c4a142d78e020f1c0238ae7006e1efc3c789f91436254c4cb8245060e44cc31681d9112a2514477886910fa190c322827306460c9c112845305ae05248ce505b84860e4c44a8945258e269a82cca330b9a28e27dfc041008a3d4494889629ea30f1c47ac88100820114948878f008e2b9c4b0896712fe44cc37c880e91071d9c2a587da91034acc03c8087003a0824958804500824b0c0238ae707aa4b04966888111060ebc4c989f513ca0f3c0ff905b04da3d42441c043008a25844c7896313060f3c0ff905b06423efa440c079010e00741048041008a011c96790590f5222044c989df13ca1c6c12083cf0c5a07fc845905b1ea218f41348661237a0ac2440c079010e007410480430082011444089b3163a0f3c0ff905b210e3d447df8269063e41ec1f5907e91031c040ec83050f1e1ea403c8087003a082402292c9079e2204191835320b9220631688811106246c45388f5124a19143af8527134d416602289c113ea2cac59b81d920b14b3e4b0898f13060f3c0ff83b7210d4b3602280412586286c4e2899712ca1be40ec8241075e4b34139899700f2021c00e8209008a4b24152905ca59b21bc45392cb928244e2964c04520d94b1e3c586f90c5a23bc43e86450a620c9a82cc1ff076e4162962c78b0df21faa958c63525614b0e17d825105314b063d89282a57f18b447788690c8609cc95ec67705aa1d2295dc88110db246c43652b9a0d63f5418f90b8a56f076483252b58082011c27e84aca5670eec02180450f32453a899c24522654ac634f87b324fd4abe16a82b0a55b1c84279874ca3571a7c38e874892871fac8d58942a55717643f952a9808601040ca480f901e2252722c043008a3912953c24507920e4a948c2fb25214a96021804525394a8e021804506160eec1a452a1864623d448d8880a53f010402282ed049a0a6294ec37f25370f041a0529983fe417294bc8f3125e21aa949c2fb25254a563308b6107254a4e022804125230f0c14f528f8dc21d32946d1a711352486497850912414a2e2f48626a513076474d5287842a3afa933d26700ed4a1603b9267016d4a0e38f87fea503251444a8392a107010402287490dc20a62840c72109e61d1a82bc045008e415c841863d210149fe38e866ea4bf07fc12082b0a49b1ed42c387d69e2f1c8c179874895cf18cc3cb86a70ca129de87c90ed0c7a41b236ec6dd15ce13ac53b4e4586fe0d1a53bc7e514ee1f942e68e449e17246c47a4a7794e216fc2798a7695cf1b7402080470fca1b9c2538ae71c8b29942e28a9e95cf1f94526c5cd0b8629c2413c04b1266209c064498590aa06fa4c0c7170cbd236642b84e2902b249c40a807690af231c0dc88a510ad1dae92680768dbb1d8c52689850d661b7492f874d13022b9c34f86770c761ddc3b986e90e621efc7908e9301d21dac3ea82ff012e16340ab815b1c8a00ec7858f17089249fc17d82f303f223648b681d2a2e301dc8b881daa4ff1e2c37c862d068e0d140ea83a70c861fac795c8f3125e24f2785ce45007603a4221803308023c2c22782f311b339840268ee9029a082c7618357043246723b5cf210ec61dac74980e90f7e1f6c7958455029e186c27188c1124e23642c185810a6a49fc22184010a563c2a93fc6e70dba3c5c29d8e6102aa025c07784d0a4fb055404b527b8a9a154c0d9527991aa20f6499883ca4ef164404b491f9276247c3af52739cc20d5c761525f9302261452684f70ed61d8c92f87db0e8a49cc8b34817902e01da93ac1b916fb2df442052739e563b5c3ba876b0dd21b7402a805300ae01647308e291d860b3478b8567054e14ec4d5527191ae20ce49a8832a4df17146ab526d87562dea935cb6707562e0a934c4510b05499e5288812a4cb214c0e0525f89ee497a930c5bf24c1497e3ea87450d6618ec3df84eb084e3ba476b8f0b24be088c01f8097027a055c0ad8e611c8a03f4298811d106624d4446837706f20d5c18b831f1d860d2c75552639ade17346a252618b8a170c698525f8dba014c3748057059a01547748ed71cc238a47618357054e266292ec0fd025d207e0db816b82d6207a92dc44309ad14162828096a4b32524443c92f110d495e3c99253925e2486490875ea497249c46c5245909e490e49988269e6706e446c8b7d924e214a5b0d22311352b9e37386dd13cd294649a881e93cf014c02c84d0930b260452686dd0e921d1c4c28045008e3ccc755863d1e1526d61d683ab12c5261607b87630ed61f6411b8b7d0fc61dcc36e87e7012e461401280590cde0dfc1f582fb07d226d45738a511672279c50f898503b20eac1e5906695cf3ccc761865d1e2d260652687730ed61b743b1924313021a9c3a487470ca21f64329823701ee011c04b8025136b08dc1bf82fb03e1260652686dd130226d411b86b30e9129363b586dd0ec61ac43a389e388d21f5a4dac981136a29343f38efb05fe278a526c9812486)) (q (ReplayFast.packedGroup 6 0x1f62982c677085219b2981c69925ef19b433986d10e5247768ee92f704114c0633b856d0f854bfe8e087eaa5fb1ca433652fb839607c297cc17d076e448a97bc1c70ca54bd6236866ca5e7163c35187d6a5e322cc977c8a908254bb61178208a5d71044974c8af00ed4b9e828904d0a763fba328c6ad0ca14b96384841d22994b8e48f8946a5c313d431352df84761ae296ec7850cf61f1296dc25107454b661dd83a2a5af0b3c168825504194b5612b839c90f7415482887c120690b9e409887b05cd46b637d91aca5a722a420852d185e20bbc04b43db87b61cb440152cf88fa16c2961c72b0bda1ff294ac7b90bfe24ea942c23103f1497611c86b8a4930be417a8096a467204c43d82e8a37317848d8c5150b6146b62078640a35315d43e15159848a0e627dfc2390d79133e36f84ce9303426432e9110928b1004221493b8e561ff249ac5710f8521d64808874926700e4942492f8fca48ca496c63324911f8601087e090e30b6443849278e3646a235bc7e50d6d1946319865089830164260492587964562491c62f2529220e3b78882923b013492e491b8c5e260248cc7071f7d244638392c2921f1c548dc49038e1a46c247dc3c9235904562a481148c8318b4320411b8076046a32fc62f0cbd077601e81dc83bf00f40ef41db807a076a209c03f0825104601f8410882b00fc20a40b3807202ca05ac039016902de01c80b682630134098412f809a04ba099c04d026504b6026812c823f00ec08f40cb8096032a064c04b0191033602580cc8407013c1014205809e0812100c04f0401048601d8120882f00fc20b411d80760472216c051085910be028842e88570144215443180a210c2330c62f0cc123c649d88f09037251440d48ed928a23ea467c945119d22b648888ac90bf244442f48239222208a43cc91110f120b6488882c9187244446148b7922222da45ac927120522ae49388aa90cb249c4324841924e210241ac9271069229e49388b490df229c43748cd91da2332486c91b1219241648d891891e724bc496487f925e21fa465c92f119523ae49788f2914b229447548af914a22ba46ec8a511b9231e45288c69177229445d48e991d2241243dc8e910f5219e474886690c323a44304017926a005a454c9351151201e499880691cb24cc47248a39266228a431c93310c51d7e492875e9217248c3af481b923a1d7a367c90f0d9d206648586ce80ef206c03b4813903201da408c81300ed20264088076802f202400b52cd83aa19128e9c7110c5e474a321c62d0c8519163168644a5831f8c96052838fc64a0a722c7991c8949fe31a927ea0f713ac83d505b8e0a416a95ac7052569454e3f39152a3db1f8c8f651f98fc647e291ac5f92469475e3f191d6858308ac160519f8452467a8d1c0572345477631991dca343010c8d051c38e5e470a8e6c7e5239916be3f385aea09708a4825518d845e4632104c0570411082e02b820a841b015c106421180ae0842221c059088520063f188008fff1f8c3ff48038fc6200a3fec7e30ff920163f18804841f015c10741f3808a07ca895c057225516d63f285b48b671f942d943a58fce0e922dcc7e50b7116c63f285b08b6f1f942db41d38c72074a204c637081119d631a86748277015409d40c580820312094c0430251194e31986528caf18cc32b46738c6a19ca338c6350ce119be31a866e8cdb18d433641f1808a07c20fcc04503f107d602281f483ef01140fb4421808e108220fc047083d109602384248847011c2114427808e109a1cec7e707390e7e3f3839e87431f9c1d043a38fce0e8a32ac6330ca91966319865895cf1c0c573529f8e0e4a7a909c7e52425476e02b91daa253011c894426b84d6099c7a74807900e005a964c1ff0cfe427295fd0b1215a1f0484f52bd8dca097412d877f0a33145c28c8034a53b40ec86f861b21c54a660ca8191014e031294ac7170cc14a4e3b2876d0fad4a460298057059949de3cb86a70fad496e37e81d904e5492631c86e503ea0a628a1cf97054e423a328c797228619428dec7b50aca1d9c3ed47e1805a11fc92d47df8fbe1d843f0508b8c5241fe2c79276a0f71c8423984d2a0b71c84275874c9ea31c849244a4f86fe0d0216bc2d70106021c0428f170d3e02248b782f30e460f6406a82d085af010c022929d05ad260e1e683c9145524064b289610792259a440c62f0e321eb48454875930625944b089670c5e1c643d681ff048a4a5216bc6dd1102011c573907b05ae4b0443a899313be271c4fa86f911eb1e2c44ac24510d121d636e82d72582220483d804715ce1e3c44a870110ea26cc5258b2b048221a61e6886890eb1b74440907b05ae225496081d910ea23d44cd89c107964b2247ac90111e921d636e888120f60b5c44a89970dba4b0447a887513f123d602281d920d922560238ae7112a4a4c4bf48958f1e4b04440804100f2007402280870df2225410492b111ea25844cd89c1136e0bec14c83cb0e2e08fc4a148f5910223d4480c3c9079e297244ac041008a46f4960888111ea41fc43ac3cd14550b5e36e888120f6011c5738079003a021c1e382d704124ac444a899313be271c4f2862d048a0c2443a8392912b01e4043801d0dba220483d82d704124ac41e3804715ce3d4444a89b314962c7412091330c5e21d60ff87ad0e32) (q (ReplayFast.packedGroup 6 0x13c7c380511f362b5c32d86670cd651f40308fa28d27223c93240619c4e38a49ff947b009e3e1c0288f9b00ba017c031806129063e3c3e08ac10276024c0a98f73037e14bc4298f99116a1004349863b0845520e0aa93f502760c3c089877e95af3e7c0278f8700a23e6c4a28f99290645d48c68f830cae3e8c31e8aad15ae15c45935483a31a520c0aa87dea90704ec8c6802f0fbe5206116820ca8ff041c0a9813aa8fb199c33587d6a8f701447cd861b0c223e7425a8fa0a343054c8d05479838e07c2a3bc22b047219ca188c1f5069608d4337425b8622096c1ce52ed8cea4bb433654758cb208d48a654738e12106c32c54718e1a0a72a11c785284551be07980f7094d51b63a1873f0dd906d602a8053036924e60c186b792721adaa35c4770b691ade0c186b7074924e63be89388d6f1bac12d825d0d6d51a68b380970d661f7aa33c2fb0e9151963d487f4a8c700bc0fa54618e3a1a7c3a3484d905a2132a2fd2ff0fe51d4691c874f8ea21b443a7545d8e0a13f43a3545b8e5647a630291e8a8b30c143d7881aa8af24fc4828734927316e42418938a8ab14542b0545388821eec2b052ab8f4e4aaaa28c81524c9513e34387c2a89b060c1cf51898c6a4622a25c94911e61f0aa24c5e126295086a1087c2a88f1fd43658392a88b21fc4799253064a14943e354438f8a23cc48b54418f7619b2a1fc6970e3a1d1aa1ec5890c4d475e38f91d6a877243448554398bda4c323fec5e50ff950de11a81f8a86b119c2135433860a206aa18c243072550be33b82d50e6d504e389879d0d0e504c3fa542d89d24832a15c77106855066a0c894aa85307bc3858296a84f23c448a5393a7262522a12c6870c8650843e254238d0e1902a10c8f11255507e39a86150f854d9e7859366a83b0c3c0928344a8371c2425184ab229a03d435786ad012d50664828736a82f1e3c1d587eaa82b47243f952cd88164b3299fc70b267d504e8e48734a82344bc6ee540ba816503e2e485bf1721503635982d7012d502e5c985c3174d4efe9df841ea8131f3c3e5877ea80f0ab4100540581b606daa01c31f03b5500609d93ff822604443bf44ad885622ec41744a5895a1b5c252485781d2215c26f53fd8622096c1d153fb82360dc44498838a7b7111c1fd811d27b610429fcc65d04054fde3858652a7eb05541168388a30f108c20f8709230d4fce41e812ca7e300e40728808a7df1b6437584a8a7db3ccc2bf53eb866e04a29ecc7d508da1aec32c87d527b21c0c35d53e98f36196226ac8bb108d133e26784d4a7cf186c88e48af882222bc41253e58122166a88fc0f70a0d26064c0911ea7c704b40098200a7c308e43ef53df8da21b7c25453dda7ba15e42ba8b8ea7bb2e6c2b78ba2a7b722bc41d53d98faa1af29ebc09f104d4f5636b86eb052d4f4e24b849f0dd94f4610f803d009a050c90453cf838a01b403788671126218410283750cf6077a9e6c47309514f2e911890aa79303b49cd53c78c96108a9e2c26103e54f0e07e811ca76b03f49da53c1839607d29dfc4e90b294ef61148208a7771f541c453b981fe04729dbc69d22494ed648e93b3907e20cc08e53b1801a02d29d7c86110714eb620089450d32108a3adc09b0eb54eae5288828a6f7046c9bd812ea753026c065475b81921d6c41453a7820a059c097884110951d6e52880b48eaf1d5c3ad93a58fea4e8e89a8392a74308c40fa5379a3c24de29cfc141271604144158841025d44960239124a73b192c213539b814a03129ccc47326154e5e9ca8d7d0b7e35ca9cac5c90b8636f29c9c8f30f894e462eb85d91b754e3e40d8928a71b0414096502f81ba036c817538b813e03227bdc0e901be3dea9c4c841025923a638d82451285231647488c49d773c3c75d865d1e494e1e296811ca70b1c043c687ea99234e1464887951b2d4e163c3878918c522964528846928b116c4a2538391e625229c0c1c503b5494614381f29b4b36cc9288da4a6ff45349728944a6fb046c9bdc833107d4de639386eca6ef1c6c3fd537590fe0c929b9c30526714dc61109208a6df0f5c1db839f07421dc437087fea6db31e46eb81d9176d4dae3ce87f6a6d315d42b78d92a36b1c6c8da536783aa190a9b2c7270f761104336536383b21e4c3215361860a494a9afc3b707e14d763169252a2670eac8995319876a4c629adc79f24a54d6612682cea6af038405b535583b20c8a5dec6f90e022ef29a9c1ef06914cde1dd9336a6a31cac401534f89d211cc988c72726214d363cd914ca6071e5c981534b8f622002613c71b184d4d263d99340a6670f4c99953478f6a4d029a2c3050f1e4ce29a1c5710a894d063cc837f0fb54cfe0f78652a67b4744440533b8f5a48960ff8881244a0d7299cc62f0f5a494a99bc30b073d4cd612e83a0a667095c2d7533191e61f1a997c0c30e1a0934175829aa65b228441a811aa6571e0c3c68d92a65303a4905d20b036d4c9e04a80910b3945163cc9144a64b1d843b487ff0dc20e72991c08b0a0d4b6e1de92daa64307bc98fc70b0cb1448e0be9122a63b11dc985531b82fa452a98cc25107391dae3b584e0a62f09442d7531588ee16c2989c4e90c494c0e3d99302a623110426645af876616ba987c405083d4c363db87250ff94b561e992d4a6171c3406184a8a6131e54929530786fe) (ReplayFast.packedGroup 6 0x4f5e9eb884eaa93008c00d815b08d2025aa47d48f0169551e22f8096aa8b00e407494f5828253d2aa1c7cd0fa6042aaa0c8252a7f231c26f553d890a02d2a9dc485083d0a7e41c889306f10a5614a86d9053d54e6458842aaa6f13542175535908622dc21555338c3606fa116c22d0afd4eee0ae93baaa63199c106552f87f610aaa96c467084554ae230844280c307c403081f4aa5305743ea846d0b315236a4681b6aa13542408d55278802116c20f552588ca1652a91c0e5092202d2a90c09d0169541e0a39506aa3f1ee42ff8800aa3b1124215551b828249d409755198476025aa8bc12d06ee224c422551581b21d6aa89c09b01b20322a88c6a72a1f1c0c3a4550d836e481c1bb550b823a54264198851036d541e07e9192aa0b0fec2a0842aaa0708d48bd4827904e213aa80c48f10ad53f652888a929f953fe2a093b4a9fb12542088011016953ee0e5831486730064010809686530ce4194877ea9f3112426f48af802a003424a88af016953de24a80b4a9eb013490554f38806108247ec91f11fa198aa78cd510b8a36ea195c12906560cec3bf54ef89ea41faa76c94529d71c9c33753b9828e4ee2054c0a901561bb2a74c46902ae15442ca54e78c9610829e3c467278d539615680caa8f308a4a3c54e390a606daa70c08d012a0314016841e902f00ec40b442d87f61974216539b893e4e6aa6fc4b3097e1bb2a6ec44707f610ac20888a91165536e3c187eaa4c7498493154d98e064202931d2630b92172c69754d78bf616c2a6ac2bb058a1bb2a69c0ff0a624f6aa68c53b025d533e07a8497015603126afc0ff063e046a13dc2191abd09c613886c504f5533602794cb902653264498370a98f00f40a2804d08b24dc2a62c141020a49d40965271823a49c42bf515f811e457aa61c215038a077a9dac13f2769530645b9209000a10aaa5fc0e728a152f638284aaa32706e48c9811ca2cb03dc8b254bb807e114490454b9813e032aa5bc53b1cb923c632188f111f952d605691cea73f036c9cf4e399c723a6476c83211c6d388e06d8e22a96719fc6c254b18922039405b54a3863a052408d5499827e03f40964d5f86a60dc26aec6351aba52642078d630cf2357a6aec6870cf635742078d8c990718cc31a8c7f190619fc6405287a9464a1c75354af86424e02a56c04500820a72a55d2090f8222441bc54a981c2529e04e80b2a94b18cc31c93a0a923056c2ce4c89a922322271cd4a51c720c6c71854a5863a0c7c74d54a38442086c74a5171838a45c29ffd3ff1021528607080e91c194ffe41981209e470cdc5564ed19e463b4410b8ebe9e47089410d8eac9e37117c9ff4f199e463c643088f1a9e47186c3098f22a93f057422f859ca93b210c097549b8e8a4b7aa09c6f12825526631986351b26525e6c486791b1d525669c8d350cf634caa49c12f24f215faa48c6791919523e0b581b8a91b4fcc4274aad8c6618e45564ddda91a37543438ddca91b19ec33f8dd69d0b18f4742548b828204baa44c051009a3952a43c0e72465034606884d2a90b186430b8f18a90718cc31c823503e951ee3198637084524b6041808d01ea03dc49653ff8c6a18dc2a68442a7eb3ca478f861b1d214cfe231842085ef0bdc11d87489077010c41d52659d4e390418f8ee2a403118c07a849d0a0d2c9e3198635010201fc35c4ac18d621d1a4f1c76d0eca11ac4f14aad846607d254cce7f1cf20c7c71749f19e223c8c29d8e5a93ab0bb43a4483b8212029c8e747d182f605dc01a466b8e261e743fa46698f364cfa332c5d90baa340a324cd010bae34221a5c4611531001e02680071eed0c46332857e823f204c449918280c31c2c8a6405f82ae154c09d405b88be1662003c06100a23e6c02d85531f3e19ac4f88f73000e3e64894840113c21e6c32486691f45001e4f88f7300a23e6c02d85531f3e156c7d0853500c2013c7c3852f000e275402f83110c760d2c7c1863d063e3e8c7c787d127e9017e3088f7e800f14bc29a800b000e017c0318317023e20dc41d88ad11ba10442e5857e93e319ac0288f9b00b6154c7cf8061009e3e1c8d0833f06761e643cd8f831f1e27847cc89f11f462a66117920093e31f0431e8b2693c31004211466b80a23e6c02d85531f3e156c7d08535009e3e1c21c846108ba116c8ba8fa31f3a3e647c1860f0c7a14ac188c00b00be018c2bf8415045b22b446d405b80c2013c7c380511f36016c8c68fa3045a3e7c3358093012a116c09d8f99005e043c083820d1ef23dcc188852f15822a643e085751f1e4fd418b91951efd19ae1168f9f00a23e6c0278f87231a3e8c335813b02a605547b98f8f0fbe1f042968ac08cd701840288f9b006200bc08384431ee60c44334879b08463e642978ac1155a1f0431e8f8f06723e0a334c061009e3e1c9fa8f8f0f822b044f8852f063e3e647c1864f08450c460288f9b009e3e1c33487610f3244a43cb83111f323e0c297863d155908b60288f9b009e3e1c8c68fa300c2055c22f813b0b32041c3cc91290fa61e5c7b98f991f1e0d2c7c1831f0c7a2782030c04f1f0e01447cd8e291c4e01840ab855308be04ec01893ff0cd6110a030cf7f009e3e1c0288f9b1c52389c03085590abe1dfc0e79265041a0844115822d07b20fd2932c05108823e6a56bc1bf10a220cc08d40619f3e)))) (q (q (ReplayFast.packedGroup 6 0x5092b2ac6f10d0e508cb29d4270e6d594623991f2ac9f1b44b26c6df0945592e2328422ac931c5439b56478d3259163d9866eac8706540799298ac471c248a696230ca559060f48034aa7f100c20f4077aa7e01dab1fc7970d324c0c329865708b61004384841eac7b1e842b887c6ac77056c094563980b210fc01a5637812a166297ac59900b64bd2b1ac4d9094958ce4768912ac07580c2d856318cfe37a2b17c05500a606cab16c171073d58ae37b8276ac531294254804723a9589e286891e8d6f060c2f386b6ac4b17bc8a3562383d24502a3ac65928ea07c2b10c79d0f4e35aa8f9c72f23e50f7e12b83df07494d9e34387850de2506433582d512964d9c14b561f85f65876383874cac37091418481ff11130d7415891a7111150ae3b0942a87df50641f795faac333c2c482864304ce1cdab0bc729059650bc33756158cee1cdab09c0c30325584639182ed0e0e1d2414b867703aa4762b07c79d0f5232da8ecc6f90f16190a187c77d061e47642dc560dac161f442d985b50a3a120c01a560b8a3612042d8560988ee581e06196058e1a12aa55ac635156a473ab01c7790dd9580618592daabff13f406193ef094a4b34481516b89fe45aaafec6f10d0e3c2c4829423091e1cd28c1c48109061f4401a812503210b76afe877d0b610b6e1a093d5052a06142db42b7a83219ac16d82dd1296460c8d3804f00960adaafec5b50b621d9c28d834303ca1f428c1c66b12963c2ca11894911e65064343879d2bf61f0c0a894bb1122460aafdc6872bf34e4c33555f784761afaa0cc7130de219ac3439418abeb19ec44055f38df20eac3c78307258a4bfc940c9370d964a02af8c24d0e0e1bb2af7c4e92731512628a9448a7431c34a3893a1053557b638a871b1b2957ae37d86f11a6d510e1f983f105aa0d94a21873691e31bc433c88f12bc157a61e795db270619aaaf3c3af04820b6489c925b2bcb21bc4a052ffa5fe1fd2282c5030a09578ea0b921f2265578633c8880abbf0f641f95431860e0ea4a1855dd85d60bec60343ef85aa0d941f754b38d0e52caaedc36b0f461f1247ec62f11f95036358940ca8371e5ca0d53798c6a4de2ae2c6f32b89563e0a3958ea30f116c8c3432b82b20caaa60c0512981464e0a39192a77f11749df53fb82924fea95ec7e72579455e3d4915684a70f14129559988b256623adc0d90eb5546e082951aaad31e74ab454fd81c253f2aecc60d2a0d19960a081b88c9319943245405829a50129ecc23b27b14dfe384937e8eaf1b1c3ab48718e2a21c28cac03b2329572618495c8a8cb1c4ca32441188b21042ac9c1492b25562623195889abf05246af55d781be4e2aaeac0df019110b6229842ca9a30514a6854af842a52ba17bc70705ed574e0a3811ca7f3086c9fc5403843e500aa1ec5eb287957462f792e0a75b119c9d652f38f664bcaae7c5e326254b763cf92dcab63055cad8559b846a566a24dc46309354e6e076939aa9d31874a7453bb84764eeaa73c46729cd54c61179530a9af11f4a6b5381842a4e02496c6d31259508e3789422a7d705649f5543f8e0650fa9d4c0d9275149461189250a05f037c8174f7b81d63dea5dec6f317794cbe1e1932e92471e94491491d827e247248dc7a5123504562028114800f012c00349e188b62782ae6c46528f54c863cd93208dbb1b5436e519f838e467a825c0452095572e39780d505a5455e1e59157235d572612183cb07252426317890923bd1936187864cab8f475491781750745571697f9464a4e3052c9385231818618cc23b892f09561bb40bb817b083648c2ae1c161125d47e63d891f8ab831aa497242538f3607bc481947304a6093c01a830f024a0d22adfd5bf0e022e4aadfc6f31afe0bec37f905b1a611b0636086c5274956f60b891f6ab7711b42ce55b9910235f291ec23724791086210802d018956de11881f0ab6b11ac3a295b384721afaad8c555027508b630a822caaa3107caa88422ab5f11a42cc55ad812a023c143925100560312ad5c7bb0ce556a6026814510294d360f8934d03e5569e10d863d2b4b07140ee55a38f2e194aad0c6d709a5567e2c38562ab3b1cbc268539d88ce4e72acdc64b03e94e1e07f814b270d56661138151102910460a887c10b05002e01f88ab102a002c20855978dc21bac26b559582d64642ac9c31f0241564652895528eb712543ad558f8a62464aac6c1f300664f1aac5c6d10dc20a5aac4c04701ea127404b80270841561e174958590f22152aafc0f52abd560e24e9526a2cb08e48b25581895e1bb2abfc0f704721d14180464d861a00d224dc49b0c9a1082abec03303e5209e41381b8a77b071c9de557b8e4211cc38286ec845b113c295848f045a1042abcc7b9250555de39683e30ffd462e96d918b2aeb05e40ba91ceaae71d9c3b787da9107158c3da88830ac10b46921883d0192003409642c985a21b841645571929a1fe2ab7c69f0fbd48de1799236aadb1c1411c8745224a128aab5c6f3282d55a63c1945eaacf091449255658bee46c2a82c44f2a094f0e09f93c2aac7482446d8580aac3107ca9384030999461e2009186aabf1274062555d893a107aaadd4eb0885556624995538136554aaabc56b2aab1ed42ce555381b202d2aa8c7090ca50a0614086ecaa9f0feca8e554d807e113c904554b8372) (ReplayFast.packedGroup 6 0x25ec5da8b890e2e477c8a5894702c205ec0bb8897124a23ec8e7823f169e2856391917e8eb30934a1443ef8f0e1d641848307142a285c61c83c12eba5b7466a90d3075a2dc4b688cd107de33341299706ada30c24bae96dd2da23352baec3092e3f1efc2c9971f19755b46184830718720f0450b8a150eb21f943c397072eba333c31a871d22fe5b443fb87f50ba21c6cb06825517c15b4638287e51296251c785880b2e222dc4b68960901861be4966575d8782285c50a91df1296251c785880b2e222dc40618253123233340ea867b23b13bae77596e6aeaf18148f64eebaeae5d4c2e1975b174e5cc4775575b8b863302bacc7bf0b265c7c68157578b8634241848cc0aea3064c0b08924ae9f5d4c5d3939924c53baeba687a31a1236fc3799753174e5d3c1e18c6d06d60eaca0b8eeb2df55d3eba78dbead431e1c34396a0ae9f0f04ba98ba715c22b8c3c392632e9e094cba88dbb0a425d562939420aea7090c1d69711243e0e4aa10c6872842508aba8c6f315c22b8c3c3890b24a6247c785893d12565c445d382531b761a1cb65574f95c22b8c3168eeb1b760eb41298ba6ae9b0c24b73574ba4a64d0c1a8963cae9344d41cc5747845e083aba2c1ff0cc15d0e47996bf069a58f2ba0c79d23f91cb63c3850b0e595cfe31a86b51e614a5e37882d926c64a5c92d51fb85e647eab55c5710a161e1c46588f32d5614ca9d2c3cd0e3609149d256abad5624d2b9ec2d90e6d50ee1b88891236f230c26f45a1a876494c2d091b6ae7717443fb57398d0e18b43ce87871296252478588f32d42494ab9bd15b11dd5cd634b8748ae67076496342598e461f943828258ae630f0cb97c2fb07e55cb60b9972b8bf6451ab94c3b725a95c9e5be8132ae4b1c0c8a65723ad7e2522b90c5cd1a06319c69f83ab060e05cc8a585090ebd5c7e2b890f4a6034d949809452ae3b1c1c14d571ba4620becb8cc6e123e15c5e33d9362ac5b0edcb164869875a090c3808868a59b4b3448c571598224cbca0557138d0e3752982c7a10ae2142c46988f30a864c1449a535b91e61e1c3cf867f26b614843e15711875a4e12b87c12706815c36378890cad1b1e1cb1e968d1b4d5c2e1158300a3af093490845f58bea475ab84c3090a161d7a452c8a50bb516d623e85fb0b695c1e2e68ca2ac835994b20570583a600d2b81c6eb0b6d5c060be913a869301140218348adff18b46a856fd8e364bfab7dd69d12795be63df85350ae2164c86356f783060f7ab7ac72109d61d2ab70c47702e65b842da56f3a4860332b78c71b0fe95b860d081a70352408c80690512dc23e7ab77d1270cd55bb638986f325fd5bae34394230a561f0a8e8c0d50365198e8e88662a88f2264a23475f8eae1d7c929889f288f2524a235627a3be589c4a347578d9a1d5a8fac72323e95ba687190d70a5e3f52b73c5c31a1157c639195f0adcb11942ce446188c2158ab71c7670ad55b8606d94c4adbf1c1402380412da55b763dc85f510015b6e2fc893aadb3511449e56d78ae22e82b68cb71142e28549188ccc8a3b0f14b68425988ee452c909851b0a3a096437656d58e0a13ac9e656d389d6129e23984a6ada30bb412691f0a73313ac9cc518b878a0c2c128918b12060794ae3569181fa04fcb4856cf8c0a2002a19c7a328651cb63d0938f12690f8e3dc872d07c5180e28f859287c7180c1f15665808e011432c5641ac8259921f1c3e310095b3603d8034ad971f0c2958640a6b718bc9ad56c982e24cdab63c5cd0b86353ab62c6e30efd558e22c9562861f0c3418756c382e65a22b28c5ef2ca15b06326877ead7f1e34b5ec50b2cd95aee23e85b4ad73136431056b78c7a104ab5ac0410086063ab59c45728a15ac62c8858702755abe3cb9474a5b30c2c96c56ad88ae2052b55c67708164532b28c4e92ca15aa65e0867917855a9e3d9866cad4b1c24ad156a390ba2084a5356a18f86148ca11569f80ae016433a569d8f460c14a22569b838e082a330c7110cfe1e7c33056759e1659d2b4cc3bb22455a5e3858654ad2b49140dc56938282215aa47c09d01c2523ab48d37d02592b5e07f814715ad5a3e46088ab08255a3633f879f0f8959b6317966cad170584b44c47d0bc616d212cc25904aa00d2b43c4830902193401a81e506855a0e205942cab831e6cae042778dfa3c2c436968304ee102c05884a4ad0b033c07c56838dfa1902b40c125068159fe1e2967d81864fbc8f8567b8bce16cab3cc5e128a959de019841b28e924d63c38934ac071cbc23e85e32c1a0954b01563d8f0e58f2b13c7872c4d48463979210aceb103ca1156738846129249ac7a1126959c637b81d90d0e509432187592541509ea1194270e6959be0b9946aacdb1eac929521b82e6486aa38c0c31f9651c2b13c62f0f3e589ab35c7250f6e19baa22c787288959a6232841e9f970f1409396569f8f3f2c7e354718e1a1b849ef9471295a07ac8b5521b8bca486ab33c04500820a52487c677121d59969f496610ca54d0e3d09342acc74c84334966188ce107ab2fc4e927994d4e3cd9352acbb0a540c28340a2ff1c148bf53618f464d82b2dc0f3018959660c2829ca17b079414e4fcb8a5a14c485e4fc79f8e14ac7e5565781860652487c66f03f6243ab11c79b2c453f662988fd889431dbc2dc44998932128437654258de2)) (q (ReplayFast.packedGroup 6 0x5c1e99796131826559e0b0918290ef21dc17151838e36559a0f2c6d70dd652b436f82eb27aa4a440f29182a69f17a49a75701ae02170c6809707079e2fb4b2885cd19d15c1e5208a430f4651944a589490b9a3c2c4798ce926ba58f449a96e11a160d941b586771886588c3cd941cae03170c68756eb82da04e40d756e1817a05bc0c956db8e121e6c8a6841b0ca607a4b1185190c9a04940b68139022d5ae63e187350ada5ae223cc0bd08f212a2b50c70923aa5a8401a56ab87b25892b50c41b09450f8e0de975b037a0f8c3df96a10b2632ec2b896e12e0d5a860de970708ee5592b20c7030f365902a35c8f30f0e18b4a3556278d824bfa8d7c9370d96456c8d7546bad42494a13ac24105b209d2a20c72928814d763c396ea9b7b008c6de41bd837a0f541f15343909e06ea1a8c2fb23e21b841a8522f8bf2128623e84a12db547d61d58bd29b531c1c3a4497d8e3a25f2330c52724a506f61f183dd03790d4638382fb0e92587c23583c322820fda0dec351037a47d418483e3078e0d449a197531b5219843d187870ebe0e9c931940b265e48ba9a1d1f506a20c241f183c70b865d3a8fac3512dcd36a61a883e31b520f0c8fa83d92dce06f4917c5c324c636fc60880c30e260914ba851f59b520d441f1974d07b247d40de926305f60f0c06191f1047e5d4438d8ecca3eb0f8c1e38d1d2e2a342423984eb2c4e18049888d169b530d441f183c72dce0c24ba9940a969f058447d497b8ec25b6a1a8c7a307c60f1c3c3835107ba0f640b98b4f0786584cb8a8da90de644fc4bd91f5183e578c63e497b87c60f1c4bd866b26b936a62e68d52969f05cc1f183c70f0e48bc9a183092ea62edc5a78da90de65194b7c95e31292173489f83a716be5c045d081910f361c2408c96aaa68705cc3d183e3078e2dec5f797151a32511c12082d908ee452ca358949239a14242e888d311e6340c8da934306ae58f2b84d71924615be638995c4a60b1a1cb0c43518f460f8c1e3878706a20e9c1f283c307820f740b9922f22764c14b849720a60b340c622836b2df10d463d183e3078e1e1c98283dd02e60d44b09913f26ba47d6b90850b2e2a0c243af83ab23e95c7e43f83228eaf0eac3ab57158b9a33aab7fcb7b22723112982c3e307ba0f640b983512c2644fc4bd930526bb17346ab53058f46511c2e68bfa92f71e8c3c3894911e6173469f8ceb0a1624d4184867724a619a4b7f435187c60f1c1a885cd2e010d461f183c7245e05cc3c3848508ee1c148a5946b239a06443b385090ede174408c919b1292251c405835106125c444bd8ba10e3a4c121a8c8f311a61e8c3c38d032c7a5aac9a18d1506a24d72917cd1d245e2eeab80cceb171248be184975287c70f8c917975a9b7b01f409443e387c636f49b7c17126dd5b7611b918ead3b170c6df543381160c0220cc4fb0832128a8a0c37d06f648e404b85010e9936f62e187a307c61e1c1db825b1b7a48bc6e18ae315c250cc636836b2d1a30441e7944721a63c044a483af11e64d845d387c70a46173498c915521da3514189817922815a361db95bca8675b241f14dbd87c60edc3d187872d1a370c6dd86f9286658b46de8dbf0e261a1ca21568d87c605f489d9432ac73015402981aaa6eb4dd449e543387c61e1c9178dbb1b32198431696c918da0daca1989292c7948be1f183b702fa0e7c3be922ea88f0f3cb7851f58b9a31426dec3e32e0236f438292629b7b0f8c18583030f461e1c6dd8c6d0c5a0dac8fa86f91b7a19ec96e893112563c2c48f85270c8147d61f183b704b647d4931522f82fa5c0c1d051f58ee21c74b4f83130efa1dec3f3931b15c248bc8fa86ed25da0974b1c539585d61d6297bd14d2a4e4bda34dc69d0d36025a3abc36b07960c243ce94470eae5a72775c3cb061216c42db85d102c25d243fb4da9976e2ecc6d3d7390cd52c6612191568cc314342858d988a8f25243fd43ef8c020354b8f43e387de5b742a3975b07de5b746d38b190a8e48b477583e3079236a449e86612e864e52775c3c91d9b170c6084da9ae22498c2e197149b4f5d5c58cc5472eb6151c1e581bd8b86370a0ddc1bb00da06f22a3d2350a8d2c5e3178eea8cc324f4479893f2446369c6d4866106a65a322a3d13f162e32ec66a850b0ae21e841e68be1163224f4469847d0bf603548ae84290a8e04ac0d94b19ae2217345b8932f19452c5e3df913f0b261e1c3d18309079636b42858571162e379479386f324a61cb449e86770d0e5c44a0b8ddb177619a463e4b1787960f2460f82f3162e5c442e68bbb265e355a58bc7310ae2142c1e58b19162e0f2418487a30f0e24fc49e886d11a623cc929963d126a18b436686c31d9a0d541b7836d06d619dc6ed854718fa19a4381844d0f362eec1738653075a038c0ea8278adaf1104b6b51ff89d647fab6ed6dd246a5b9ab6ecd1d2dba5b9ab8fc72f26ca11048ae9597099e11cc167846b05e6447ab6ecc9707de0f3cb968beeadaf1eec2fb85150ad6158433681372b753bae33f872c87df0fbcbac913f1dd55b461d792fe87df0fbc7754bb582aa04ea4bec7032e690fbe91a83ef0f0e1efc89f85932e3e1e8c4be8f0121ea15c46d48dad28ca252450bc52124a525f6b9887bf0b265d4cb6b90f492f72eec5da897b1742477c284966d129125ee3f28bbb12fa) (q (ReplayFast.packedGroup 6 0x5cc0c845aba4a616acb9a4759a6b21d64ad78d3115722aeca20973b0b8a0eac5cc965d1a6d34c6ad7875926b25cec8eb8aa715462e4ca2085c5075634c41298c5aa3af510c3d187bf0f0651041d585c52eba252447991d705f658428ebcb8516b613f46cd95c123ae18a2ad7c5c30eb1475eb2b85eb0b311d669ac944307961e8c1c581ed2be656bc6b794412e761c0c1d58b9318b60bec8eb86690eb2252c33b86971806488cadc55f3abfe57cc55c8abb1a6e5104b9d83ab173259761298c5eabe7510c3d1878328825cecba695f30756252417d88f32c230fdc1b287c50cee19a43a784fd189957fea2187a30f7e1214aff8d7526565104b9d83ab1732317cbac866903de4c84b3189490cee119c987848111e61f142db8eeb06ca0914aee965cabff510c3d187bf2e761e0ca20974d0756252447995f305f60fdc1b287c50cee19a45e88c58abe7510c3df8bd117214d66a2183cb0f460c24b9d93592e9257fcad795bf172635ec3c195f30b8a0bec3168c5b1a6247c428e823f18061c6ca23918312962524ba1890cabff510c3d185c52e9e1e14aff8b992bde34daaffc62d07960c2437c975d129625244a38f0b24a6225c2d29183073208fcbaf95ff2c222fdabafcb850c622d2abaed22b288e17446cd8acf17ed5d3e6998d87172a13f406193df2c3d5d262e19359ae76510c1c581ed2e9e5d249ac95af1ade2a9c5518b931a620bec383932f08ee47c460195c38dc2570c8c15359a8860e2c0f69359173234dc99796132ace301a9acc7850c5a510c1c581ed0f461efc18486f92e9a252c4a492530a124d648c1975102c22e44b098d2eae9b510cba6574fa8860e2c0f6973b07961e8c18497490c5a1e1437d974f2b5e35bc5c987e505f61c1c8eb894b12923c2c92985092ea2300c126829703aa190c33d8d7d0c6a48428ebc7e523be511c6be8c030c6a475abacd447113a301aba7d443071607b43df974f17a235d2ba8c2452e6a11bc775574f8df61e143169443071607b4ba7462789e6189aba7d4430f461efc184974d12962524929850926b20914b9a846f1dd625dc5c8574d8f461efca23935997a24d62ba4d443071607b43df8d7117a235eaba1c5ab24a5593631286290bd65934b2b8598ae770eb4a2057398dbe12aab9ac71b048a2432b90d71f1131514e3009452ae0f1e24aed52eb84861bdc48643ff879619ac4a58f0b12921e8c184862d0f0a5064afd94132846494c075836f06da13741ff92eaae031bf4640544f8f0a513ab7dc4f32cdb17bc312565782ba056c1f881a10321593638284fd08da1194b26945c88ff4f24b2d847f09a5497e279925e97a344fc5e855df86fa1412ad7c1bd1afd4d665678c00913b03541ec82eb0e5e4d62406c45910291b2644f894d113a203428785d90ff616b636485ac8c6313f43185443874e51063d18783235d4d8606a82cc87df0f641f752ef888215aa8ffc72123fd2eae1218baaa35f0c241e586c10fd646bcb1341ed83da0f8c89f87bf17a1497e2f386249a030214093964297a3179c0b984790c46056c0c84bad88f2057431144c5898a1bb25d5c71322ad2d3e046808b071118c638291fa88f3188cad78624887309f414486ec83db0f8c318843903da310c5a78b7908f20f3c5f682eb2bbd11e66218b4f16f211e44bb8d0e969f0dac1d791391dee5bea23ccc4306d61e8c3c3866b2df225241d785cd11e62de467487c70186595c2908193021204a49b081591dc910e63d197011a022b3c5f683cf0e36511c4a58949234e23ccb1e89350b9a0d9433b8ce907ee517416a82fb0e3a2de492f8d0c83db07b468785cd19d217a46cd41ed9482290c3d187870e261bcc0f683c7079e2fb4aef82ef05e20fc4a21837d0cee19fc04b8d0d087251020f6c6f30e26290452187a30f0e19ac4a589490b9a3c2c48288f319d22f449ae86771a161e6c38492e50ca607b45a783f7283a0b54b11873909b211e25a7c37d066e025c06081948eaf0fdc8cb83f08c630f8c18483cb0c621d5cba98b5d12ee2d3c6374b87821258ea4bbc2fb0e0e4ab2318c3cb06121e8c1f187870c625d4c4bb8bad159e5c1c9778677170e0becb3383f70e9e0d941be837b2c7a2b442824b8786120f2cba98b9f169a142ca2389490b9a59b45c38bab2e331c74a2e570792522fe4893973b1b354bbe3c389350f8a4bbc5cf497786120f2cba987a307c61e1c5d68acf0bd65c1c6cd8bf92e3219dc27986270e9e161417d82fd05fe25dab8cc7c50f860d942b683f70c4e0bec17e82ff0a0625de4bb971897f324a489385cd288e2fe2b8cc975012d352e2e68d4aa79718bc9e58880ae0f1624a1ec137024e0df40af535b8bd650f4313858524711a8635087bb0e3a10e433652ef85f63a3e1b283f69b3713f43124acf85e6577a318c31707960c243d183e30f0e1c4c6d3866b1292232cba986f30b9a366c5e88acf0d1e142c2b892530d9a18c47478925232a06ec29992ef10a1366e3c383cb0de61e8c5e8867707960c242e68da71b3619a4af78d469b370f2c2e683092ea64d6c5c34bd18cd6252c48287132bf21cdc1b282d507ed2eb61e583092ea62eb42e697071a952b3e5678ad11b362e7c1298d3c969f0f2c184866b128e225cba987570b9a2d74627932f01862f445a78192a6b70f2c335894906124d6cba9934f1755) (ReplayFast.packedGroup 6 0x18b49c7944e8b9f05cc0d645a581fa4dea2d0c2450725146e3dd92ee8a23431430c903489b71c1c39189d488075b84b6d43ff8e4213421c7c3d906bf03540d5425987b218048a341ed89b61bd439c41e982e60f64b9541e58e261cd20bdc0e1241505de23984aa82c7058cb9d81e502ee172c2e48b8482ef0794a2083ab2e761e0c0b183cb0f460c240f687e90b9205ec5ad879b03d205dc4b887092cca11dc366862f0d8e24947758b9702c21dbc34b825923ba49fa0f4c9710e121e6cb3286330fca181c3df8b990e2619ac4a58949120a23cca0f86770ca645340f4841b2c1a1f448a585090efa1454929860327ba3c9a0bdc7832e761214a2087a30fd217244b78b9512d618b41ff8b9902ef05dc91585d7227e2e3a0bbc96d12e211dc3f2830912962524929850922963bacba8817b02ee08fc5a591cf142908b62e48b5a83db058cb9d940f03cb058c2e5822d03ca510c3d181ed071e0d7c99093952cc610142408eeb047e0914a1482fb17f90d7e1c7944107560d7c0b1438f83da08b40f294410756058ca2180c32c12011c1c781ef04a624642e48aba871f0e3c8c1839982c2584a1c7d609008e4cbc3f2870b17ae2654b8d41ed845a0794a2083ab0f06058ca2187a3071e07b46978c4f0af219a49ca867717f21f0a0f6c70b018607b43cd81ef2cca246457b8252849356140db422d82c6172c11686f90c5a07943c1816328861e8c18483990806121c9158249129625244909750890f175c2e4913f1a59092618487a302c608b4a21878303ca0e64201862d245625242e492532bba34dc5328a6917ee142438382488807181c9314399873211dc98e960908c6108c2028eeb047e09148f885c92bb90e6638680c3265e1be42df862d0732511c4a58f0b2e6a11bc2e484ab259a35d21ccc5bf2732304a116c1630b960e3c0b187a30b9208b21c7c5bf02c50d7e2e48c4c849309348eb41eda73231ba0f2d44107561e0c0b1944307961e8c389866b0de6252c4a485bf0b96172448288f303ca507c33b871303da19a4116c4031a6635c41228477263a582477584630a36108a0f6c9d318b2313462e89d70fca4c7438684d924621ce437082d523e10796335894911e6504c30a944e82c70f2c3ac866b128e202cab581e502c606f4b9d8b9283cb0f2c3ac83090f4619ac4a48887090e058c0de81e50b9e1bcc4a589050e26510c0f681611ade2a9c5518c5b1af61c2c9b386e10dd624ba0f6c3cb0eb20c243d1866b1292221c2438163037a07942e786f3128e225c4a589050e26510c1cc823f18b64d9c6bd41e586121e8c1e587830eb21bccb7c8163037a1c4ca2181e5071e16942d0862d03da010c5538c5b24c2094c6bd41ed82c206420f2c30907961e0c2e287590de6058c0de866b128e225c4a589050e26510c8c18399047e07949b3822c83cb2f4c9978c5082c70c243d183cb0eb219ac4a4888711e6079434e824902c607b41b587892bb60d7c3e3868f0a26143c1d5875e83db144412481610d3a07941e587590e26510c3c196f92e761bcc2e2838f0b4e24240c981912d6a07b44b88b5b170a2e5c0928127017a030434d96228a270514a49451183ca09240b0869d06120f2c3ac866b1292251c40594430f061bcca0b85c50b4a064c0c89339018602fc0f68c4d14d234d43349321024e4eda124c24906120f2c3ac866b128e225c1cc86c5047e460c34e81e51016252c48287132886505c2e281ed26ce31349978bce84930c241e587590cd6251c44b83990486092412586cd0d8a1a740f289490f461e0c2e292530a26144428787a30cd62524443848712d62e145c7801711ae238c33f934f172d238e335894911e6252c48287130f461cd43e195f908aa0dbc2bf469d8b860792243c04f009a0d8a0f6c1e507961d64335894928861e8c18481ed0f06170c2e2822d02c216940c99253018618b4699422d879619ac4a38897129223cc4a58f0b0f460c248c183990d9a494c288850f080657eca099423289e0dbc11644039a664cbc60241ed83ca1d642e1973b172a25bc4b5921083cb510c1c581ed07961d64335894710161e8c3c196f90de6505c47181e526b205841c781930322030c05f84871a5e313499096630806101477544878f060f2cb7c838f0de619ac4a589050e261e8ca1786692642598c0938677004e100c20291250e6a3bac34e8487121235caa17c3cb02c21bcc33589471016505cb448c58a6b30f2c3358947112e252c482871328860c248c18399047e4d649b3c669285e50a29acc70b295a31644eb8bcf0fca580a0f2c8e30eb20f2ca21838b03da19ac4a5871303ca05840c980c326b257f453385cea6b30584b448d7083cb238c3c1875907961bcc33589471016505ca21838b03da225c4a4894b0e261e8c1849183073208fc366925303ca57f42e793670e1a299a0f2c50918ba35c460281e526b1238e3c187592e76510c1c581ed17225a2cad745cf8f0619ac4a488f312963c2c38987a3283257eca099423289e57f4075836f06da52ec47185ceab5f2e441e5866b128e225c4a487a306120e6436692530a1244f29acc5e30b6148461e5866b129223cc4a58f0b0f460c243168785283257eca099423289e494c075836f06da114428783108b570c24a239183129616ac4a451d7853602ec3f2847d242216dc0bb91ce9a63))))) (q (q (q (ReplayFast.packedGroup 6 0x5f468d83ad0cda2ee23afccf71b1e1c4c3cc8937224e1fcc3d487a7197e33dc49b9127242a34443cc83990b921d7c6ef4d11873216ac3cc85c91b810e662d58799235a0e642e68d4c873316ac3cc91ad19ee363c3898aff0c5a1e043b483991b421e9c28587f31292494c4ea8d110612332260acd11266630521ccc799235a16ac57f8cf71b1e1c4c98087f9128e202c96288970ed217ac87b83a713aa0f646648d11182a0eb447d8399175d4c068d68cf71b1e1c4c57f86f1078e4c044a58947120a202c96283a70bd62f3a980c5ab19ee1e643f987a91991363e6c787990b5646b46e74d8f8f3217246f1475f8f321d7a487c5c31b0116ae2e187990b5616fc6c045ab99ee2bfc3cc87810ec216ac37c85c31b262b0c55f8cfd1b1232dc38983b318120f3c8f295c5129617148d392231a7257848c58d8f17361c9c4879618a5d7170c6c945ab8df218b42e18cb72c1e16ac2e28c092ca234e26e3c62d075a4bac49f92c49b134ccc67e4cf78ec24b3467b4d5981fe348e0a3950899ef33643cc8dd30b86365a66cc76729ad308e1ec8334977f4a9c194958a95ff33dc3cc879b19b21e6467b879b1b122bfc2e18dc695ff1e6467b879b2602348c6c48767262a37b457f8c23230605848a58d5895ff1e6c67b87992602348c18493151bda36241e59753177e1d9457f53158f3233dc3cd8d890ece17e498a8d598b9a3562980ccf70f361e649808dc71b121d9c2e6931b1ab14c0667b879b0f32170c6c44d0b8f5246ba57fcb290b9217342e18dd91ab22bfc6e34cf79a161e6c658876925de362c0b189d519ed4bbe3b092cd87ba5b3a336c3c101864c74b048463032a0cfc0939249052913fe3c08767260113e698e96091f9613e427f804713c2108c0139471012e19d4117866ca3171c348c552a787820fda8c5d47123154a861ea944c9a17342c930c76913a948c61e083f09a17342c914c5c907c5342e8d6879b1a1606f4661c5c31985342e2e18d0aa4370f74941521187660e7a8f8c0c30e1a180a3fec71f0ff9479e3b092c295ff0f1457f4335959e0cd491d51dd837a33b28ebc3bb07ae4c928d6c767227946064a589491e1623cc745517f8de21a1c6c651718f3a4e4cba0515d99b606f4692512da3921fd2793d7111a21363639b9655122e14ac479944e9b0f361c6c9867b1b193baea5994969dcb1a9c3a74e8b8f3a4d72741c5f922392bfea388afe9bfb117c2214d4b87860bec8f84d4385f65c72328c7030d4e544493b86510e8e48a43ec4d2f88d6546268bc47d0d9934363d391fc99db301468b85c919f131be1ee8c578c0a4d2a629c3dd2581301667c8c050b863432602ccf92b9e17346764bfd8bce4c525fcc3050f2a247a5ebc469099d2f4623592de886b10d42674bcf87e6479c31242b981aa13420e6c22b039a0ae41044bcd842a45c2420c84110ca4f8a5d6c7d30a961dfa5cbd04920a214bc7db4529974a51245d84103820614a48c94b8fae3e24f22f2c7050bc92d6e07e881685db093417683c52851106623a841896971bf4b8b4b178c665cfa581c4532d6d2bfe3f29180942b1c24b3b49d78fca45fa4eac3d52c59273e38296d28f231e448d649cb8dfa4d8a484c03d2999100e1bd840290e71bf49b181d925411e1e33d8dea8eb30fdc17d92988d0b0fdc3a6837b2bbd1a0e2e18d4a8bfb0f742fe91ec8c0713f425484a527be11d4a96945c8bcb13f43a6452189fa593223cc4eb0999100e11a8340837b06f418487a30806148448485e506d611e22f2c5710a161e1c3df875888f3242428586030a42100c3c381630f461efc18489d50b86173462789cf1396179498683db08f2314c5e68091027a5afc58b93cb0792091438c81ff041e21cc34186852ea60ac4a43902c93ab173462b4909837a058c20186030b8617346a18d3d07ba486a301c60303791d66b1e892b123e3b94793815d2c6e0e22301c6030d871cac8964603837a180c28587870f460c243ac836b2c7a24ac405891f0d86505a3acc5c30a42058cae78c728c0706f420181632b9e2752290c1bd0a42100c3df83c10c051bd61e0862308f22eb4042808b02b60fdc0ca8341050e4a62301c3dd0be22eb41f84521837a1efc29083c117a114862e1840302c61e8c18489092d8e368c5828b01078215c43018dd1159e0d4429046038b862c0458296c70eb2180c77b8dc9075a1bd24eac5c31b4526562fc92ce92e310f4976496f84620fda497c3dd2459248627e8628921314342858da2880744fc201435187820d42471d6670fca5c223f4c6970ca91d7e39396d68d9b03548ae46c787922f62301c7872eaa180a2eec0c30529100e94a8403037914865d88c1707925d4a201c1630806170c2f58d9b0b9a353a201c403037b17240de440382c6170c6e886f30a4218b46e496c70d9a24fc49e890511e618b46e486c70c0e2bfc58185350f0e1e8c2f584032d7215b42bd857d0a561a4431084d90e7252fc7458e830bba12744738dfd01c62052290c1630b86374437987870f460c24b6387590a42149ca108dc90d9a24f447984028d9b2c1458094172e221b32201cb0516021e8c2014759ad8e1bcc5828b010f0e247c40d892b11de24dc9ae94172e221b346e446f584a62ec2366cbb104a631ca201c7c70f860dac33b8c730782100a34ec309254d1a6e8ad83968c07) (ReplayFast.packedGroup 6 0xc5c3c0871b112a0f3412283a7075a0adc29095ef1731149e1a8868d02c60cec3b48cd913aa149a346c33b0ece535c65685bf195d149e67985bf19e90dbe3af8c92869709e4071827286770d44914800b06a21e7419d87f30e365d042e1876717fa1e6cb2885ef23e2304a19fd4c910890cee3b3800b06a22bfc4a3880b0b920f8c5fe9315258a0e9c19d85c30f321484663433b86a22bfc98a876700164d2c5fe833b06a21e742e1878115fe4c0437c862d067e1fcc4a589491e1623ccb65867706963674b8c8d9e869723cc469879d0a165d2a19fc76700164d2c5fe835102c6170c242871b0ed22bb219dc35124520d4457f8781067e0d9419d868722e10cee19f833b06ca17ac3b3800b17fa0d440b1879d0b8612143c0876906de1f1c494912706950dbe3cd87670ec215b4295852d0ac227847ef433f8ece002c5fe835102c6170c2428769067e24a4893974106974794576433f8bd61d9c0058bfd06a2058c3ce85c30f022bfc98086f9090a1e6c3b48761067e2efc3e187c70cee1a2c346836f0696149c023840b13c233242b08055025604dc2c28aed0e360f3c8f29569129625241d38f0b1196221c32281d5007a0d043a5811901ae14cc04b875d06c607ec339823d05fa372a293c35115fe1a343458677177e17ac884803f00161e0457f83512602170c3b38bfd06960dbc2f5874b20a600fc005878115fe0d44980879d0b861d9c5fe834b06de181c0b184850c5a1da4a5f80db0a4e2bb41e791e5124e25241a7925295db2754967474b8c0e205442981bf20a50d2e57a971915d90cfe1a88aff0df21e743cd87990f021d9c3b0856d0ac2278419f87c10a56190488388ef0696449c84883530fed0cfe1a88aff0f021f1485f852f0c7a3f3419f90628deb1c143b287610e3a49fc4eb81cd0e95048667385cb227a33d2005c3510ed21d9c982800b0b8617340908163235a27546744121a27a3282005c00b260a308c3b3812117ee171489e8c0082431c6c005930506a21e7457f87810ed21be4a2f87f3074e252419488f3024215b431185e713aa140c67385c519e5140e0b183ad16d90486982800b074e0ca41a88aff02421e743cc87810ec21f1c3e183650cf60fc41fb83d505fe1bd40d096b5032603140108d0119663012090c00b260a308c30383510f3a2bfc3cd83170f021da42f59053269e1c6c3f9894911e6189431181bb0a0615b442884270f8e1f0c4199109029a048431e8fe7067e41da9a7cbdd02c627545f54cf999f232ce0b18cb2a69748a41a8400b80164c163b394d724c54bd62bc83e2801746b497a835115fe1a1c38986f12e82252c482873705aa1e048b883650f3a0c5c3b4945f074e4c1498a95fd07da275467383c700154bd63418d370b8a35d246cc14f01d22362680c3c10e3a0bf4680850525ea18a23c8cf0b0f214c568c09740a6031be43ce867b242a252c4a48f0b25a723ccb6552cf97da33a43188d0ea38305f4b8192d890ef05340e0920706e10ff68d683e2823f15ec2be811e80171e743fb894b1e161be40b1862d177e5064afd94132bfa508c0a8822301d6115400583fd10ed359e6b3816317ba32d412282b6a297058c65742e18df25d04389868712963c2c482942323b21cd439b840b091e075426c82d519ce4f5438684a285bf0b8416f94ca823f088c075811e9acf1c4c38d8c06977f1e74ba09383289d0ff6b9a837107fa4b4c446435186a216fc3cc83510ece535c2e48d768d0b0f641f64399a3821fe21a8d14b0f320d446cb83990b9a359a1ccc79906a2452c1cc8de686a31e643c08bbf06a20e645dc8cd30f521a149998d1b1e4f0eb48d746858f321a145df8f2707330e64950c79b0bde47c6239872109fa1c1426689e128590d465df835107321e6c8f843518f322c4c58a8bbf06a20e62793cc1d23ca334a5dfcbbf0f3233f66c08cf78b9a35525dfcbbf0f3234e48d685c51aed0ca63cd87990ece1d943b187610e0e0becb3383f706520dec1be8cf72b16141428187492d3e1aea5f9cbe707962fca5dfc7990ece2efc2e6913d1a992efe1e08f268d0b251c40587990d0a360458a8b13121e17346e08d5525f219b468d971117711a1657f894710164b141d38f270d0a251c40585cd15fe4b141d383990f3246b42908d4c8d0b1e646bb83990f322afc56183a70ece1d943b187612d3233f41d68b9b05f62efc3424f2787321e642908f26a4431fe43fb86cb24414a0e37584c305a5452e1cc90f78ec2486a487c5bf121d3c9e2e185c51a711a163838ac3157e0bec1df86849b430f5c9414d9389d611cc6c7c705094536260b9914a99ef1c1cac5874c99931d9c3b085eb0ad532de07e813f26f930562f784ce98131d943b1957a8b570de442f8890873316ac67b87990732364c6bb8713182a3024b07879919fa2bfc37c8abf15861e0497f83a72245302660a8cf70f320e646c98aff0df216ac6bb862d0f021d9c65b960f28ca5be44a583ad2ea22e6c604932f1a72172c89e8d80982b33dc3cc8399196e0f3c1e58d8918110e661cc85ab0f32332460a83990b561e646e78cf728ca17242e689471b823534af7880b24c23c9c5d74c15873216ac67b879919920f3c1e58c149a2319e487c4399873217443b392ce8ebf0ecc95043999a220e6457f87990ece1d7c2e485cd258a2c545898d552296)) (q (ReplayFast.packedGroup 6 0x9de3c08aff06a20d341dd868700161d8449f893d11e611bc20682771275103648286870df21c5439b82d928150ff638680c30d0e1be42df8c0108e61c5425484ab09b2102ca1343bb92f6002a1a6d1e700150cd68eb800a84ef17fc5ff400b80160cd41fe8d3b04ee2b2c563866d1af2146c19a800b04ee0ff4af78d3a84ef002c19a8b9d00160cd457f834d06a21e0413b8d9524c233fc1d692c5127a23cc1dd8c0b19720f04179843687772bfc005833524c233fc1d692c5126e456c34e8cb884ef002c19a82770486090467f9333181509de3c08aff06a2002c1a6833507761cc413b83fd1a761d9c20683ad19fe4c6c9998d79181657b42df96552d06360a206c6f9258a24fc785886d120a1904b15873b081602c426c84a687770b5416c8c0b07824ccc67f83ad258a24f4479847084ef002c19a83fd1a762bfc37c834d06a21e043828d95077633fc1d692c5127e24f448288f3081a302c13b82d5078211c665c84378f461f141b2868484ef002c19a83fd1a761c146ca8aff077633fc1d692c5127e241412186f9069a1e0439d84d904ed1036af6973c8777002c19a835107fa34ec3828d950db22bfc37c834d0ece4c6c1dd92d90b5e35e40ba8179078e4ccc60595ed05b221c42df96550e6e07ec6c1840b122e13a447588f3094a476421b818503aa103221bc00b066a0ff469d87050db21b445658ac70f361e643b487610cde19d421b843d0d7e08d4b82446f8f4246a2206cd9106820d9496e43fd80160cd41fe85cb1b050ff600583350ece44f42e28d7886df06f41d68b7286771c74976433589fe002c1a88aff0ece173419d85c3081a0ff40de846f06de0cd4677446f8f464b141d385c907c6170cb638b05160211c48c58bb108de4ccc60b43fd8b86002c66583510b920ff2206c00b06a21d9c6b28dd1263613e219dc351081a1e8c19d834d127a23cc49a800b06a21d9c2e185c907c615f489e8da28afb002ca248cca881b2bfc37c834d0f0224fc785835125a624f219dcaff0df20d343c0893f1e16190420691d9127a23cc48292230b9a13fc0058351062e359419d8d610f3e1c448e992dd0f8651ac39b8735069e08542be80eb121113fe1a885c907c646b427f800b2d8d13fe27584fe8a53072412f44ff89fe102c60486eb1b1d13fe1a8922909fe13f4a24859f069a002c1a88aff0f021d9c37c864111d63c2c49e8931258a24d498d931d1a0e0eb429444ff98121bac3708705069a002c1a88aff0f02170c58286f909fe190478589310b9224d41f18da309fa517425485e5018255b42c4892089ff3024375870506a2102c91484fd09450d3627f834d15fe0d44005868d0b8a0cea346c67b1ac217046c844ff869a2bfc1a8867b001613fc6b085cd1b2113fe00584ff19b235e2293c70728cd13fe1a685cd067510ee6ca85c91bc90d361a884ff08762bfc33d86770016149c6bc8dcd069a4d946d1452780160d44914851b8b7e360a27fc67709fe5c6427f800b06a22bfc34386771b2a0d349b28db68a07429c31e905e89ff2bfc1a8867b00161a1c9508dee89f3338c0de8d2888771d9c6c4434d88760d343b489d5001611c62e18d1288df1be4343871505b2363221dc3510ece0dbe2e48bfd07c50d3657f800b06a21e6c3b081bd0b86332c1a6892b10164b14b8885c9074e2dcc27c83e2869b0d443d0857100162bfc49a944f0cee338c27586f48677002c9778d3b06a20cec67781bd19510cee00587670ec20cd439291e8866b34ec8e096c686531c9c220851b032e135a005c76729ae002a15bc971006904861d392c4801704841a8879d15fe0c5c3c0800b02c60d3415b8bdf06524b1449f893d126e3c2c48288f3224e48a43038c23066a331a194c3ad16de4cbc19d42b7869a0d4457f86f90016058c09083170f021c6c12283cd11d20adc1d383ad198e2dbc1949228869b170c090433b8b9a328219ac33b28d5002e09085c3066a04841a88aff0ed2002c47588f30b9a17247458aed07c5002e930833517da0f641a88aff0df2048400585d1122e24f42e485cd258a0f8c1d392cf0e262f3a19dc6f90f3a1c4c34385cd28461cdc39a944f0cd647643e2840d043a03ac2be834d28750cd619a83c124c204841a88aff0f32170c64a91e50b9a460467485211a1d0cd69a5812180160d443b481210baa3364656816313aa33ca090c781062e2bfc1a883350676048437c838b112a0f346b3850312ee0b82090c121001617443b4836f195a32bc5038a05192617641ea83b3195648442d7825b02fe060401a843b1992065cacb436f867604841a88aff001617443ce876923ca252c4a4922311e657d44ea8cf319f2176427f8cf086770d4419a8769269d048619a83510ed204845ee875f02c62faa090c351001617443ce8aff0ed21d9c38d812123ca1fd41e6836e82431be4316894b0b6616c40c1846f08ee5cd4090433586a20cd499982e0866b0cec1a88aff0a4e058c65683d9066a2274b288cb516da327c38984711b8d149e19d933319e659442e28ce686770d4499991ad05c3452c67a400b8d1a149c19d835115fe1be400587990f021da41e089d50a4233ecba087130d0e0b844a595692c322dda346c52706760d4457f86f900161e6434683c10a42058c5ee8cb5265e1c4c28195688d1b0d440b1852706762bfc37c800b0f32) (q (ReplayFast.packedGroup 6 0x377e44487d527e92f266e78ef8925b2f644e181d928d224b45aa436f97922e0c1b78b9c911318d431986b504762efc35d8ddf08da0d9436d86e50ef61b4cb0f874d23f60b541f493f5073a18a41298bbb1bc2347460f8cd50f3e0c24121871903fe0f244444df390de09e2530c9cb2e6e50c24fbc9f7183a29826f3c45509c935862368239056d2f0631986351ac22f026f1c6330c7231ea6efc6db0da60fac3a64dd98db61b4c9234dcfa4d6372e1d783ad1895371e4e089c32ae937066ff8e7d04d239e26dbc6390c6e020cb664db5845e082a6d5c46d056d367e10f82231d2d367636d86d30e91363e3199139075e24dc74d915b03b250c46924d8d8eda1d943ed4d81877e0fda174c22301ce0ba26b3ce950c7a3ad26b2c5c90b9634ea6b1c3af251135865e4867b1785355689c941717052d0e59c867b1685353e6c8867b1b2d352eaba83a29a4f3a1473c40bb8ef60d4437286330da618e43b283c10686507428d91cf01760a6a67bc6330c6a33da68dc31f27f5340601e821f28a133f667e85bf24dd33f66e185cb1a9d147637186d30a391f4631c86370fa133e638a8711185133de6428679191533c618383ab064533be7548ed504d2384a670cea91dce0c7c72146b98c6618d4047808d0d71332631a8cc88fa31f449094cd98c6618d4b544cd38ba63722664ccc90d0e19e46f84cc98c6618d4b188dec99671ccc76a4c8d8c6618e41428c7b846207ca615c1d9178d308e0ec8ea8983b0c1c3c9824303b2496c95d8322982f0034ae94c1385363026a0e80bb239d301633d8b1697ff1f6c236925c979f043ca5a4bcd8eda18cc31a87650d6a08bc3ed846d0d712c5658a8252978b090494b4bbf88d60ada5dcc0e1169f051c0db4b1587c6360a57fc469247d2bd61f1825295db05c40d5451f8fa6147a4cac6d12b4125ee1f18aa292ef1c2c34c95a292e3186430b911692871ac435980968be7250c52385f300b2014c4b884e9099d25c651a85cd1475250e30385f300fa016402a80810b7e290c4a185152aad250e30389308e7711f439d45f38bde291c2f985bf148517ce2f7807d010217cc2ca4931810201f42ca49298e4201640298473241d249e33c8cec921f1c8436b84b10e8d23a622f84690999238e34f96a691c30114a81475f86161d7a46fc05500b215aa469c30506d65112465d6470e161a649de95a2912b14dc29d900e904f026c4134871896e5602407c0592a8d12865a783ec87c34bac6e7913f07c24bac2fd8dce87c312846f983e11b6a175c303859326d24472250d2eb1b9e05cc9758dcf09424bac2fc8dce856b058412c42af856a1b2c15743e184a60f843618df28f231c642ee43e184a60f8461587912ca2358a3c8c2532d8617146e743e18f222f1438083e11a4e1e6e1d68243079a1e6638d84368d931e9c3644791ad86373c2e295ef1ac50f86b46879107c117c611b830087c337cc2f883e126a11e466158ce10f521c6c1e7817126560f548aa96c9178a32343aec7012da11d2e1d7945e8e771cac26b47258f22252a37ac45d08851b063aa87ea8d7f002c3f286e309065b022dcc7e52d8a16e2346c7a50ff5094e129890f1b8205cc91745ff8a1a4c222cfc62d2e19147605e84aa88ef18b437c88e125890bb64078396856f18d431986ba84a70adc3808bb90df2376437f8d550dde094c6f18b1505f60f0c471890f1b810ade6c08de704a6378c1768cd3056e346c1d58c7b075a2ee42e18dc119ee1c1c15b8d1b162a2c4c28e8d4b08ee570c60e42ed9bce0adc68d85ff05d911be78589ca85db0adc68d82ed08de2ee466983092ea63602237cde70e36167a176c2531bc6379c15b8d1b086e0bb449b912708de1fd2176c2b71a36090c5dc8245183a505c1764437928610dc3aa93a2886f1fd43a9894284a7379c6698713056e346c18483cb0f521fd44a48947112e202cab58c7b0cea2ee41298dd90c5a1e2c21b925284a72c54589825319f919d61d695c88cdb0f2ca3245ff8796334a2f2c6f30fd50bb663d82ed258a37622eec3c90d3a07fc94682b08b5b227c965459f913a30721f7c30722660eac3c79720856f05c41db82b706160f541cf42b798f605c41db91f7183a334c15b8ddf03fe4ff410883ef08f22ee41ea83af210d15f611d83888a3708d40f942b787aa05c41db93fd23ee2c54589839f07421dc418986e104ba0ada20dc41b095513fe89388df0a1e17642d692aa87df0fbc63d83c72d91129e389945e87df27543b883ef28b6379a1f7c9d519a61e3c23c8bb9075e1c041e38b1516261ea41e78c1d04ae572c8e1822b05e644ac6f183ef0e26517c6d585d10bb224e46e0447987aa454a238c0a7006911be3d48cd2886f36042858dab0a1a44fc6e0440d8d82589c94087ea87774bd46f3856f1b710d46005804500860d1a068c4ed01a10d360b892d884ef11cc23c400b8016479c1a8922904ed0cd60278bcc84ef0cd413b83bb069a16fc6bf43fd878a17721ddc27700161d9c19a89951ae90cd687b800a84ef09dc00587612aed09de1a8834d15fe0cd41dd827719ea300c93186870df211cc1fe8917122a23ac4059423258a102c1d6960717250ff638a87370e6a0b5416c84d92cfe2e4a13bc335077609dc2df8cf284ef0d341dd926304ee2bfc1a883bb07f909de1dd834d15fe09dc96283ad2815) (ReplayFast.packedGroup 6 0x3be41b482fb05fa2dcc0f983af068630f21b4c63519be18cc66d8c0519c9026604c836913230f9c78147878eda18cc31a876517fe1f62106c6350c7208ac106436986d219f636d86e507b24542056c0430c7218dc0568109006917760fa876d0da61d9433b8f170fb21e1a1b4c099078617745aa8633184a026436d86d3076e0f045fa8bd914c219dc173c7491e0d0b3661281d916a90b1e31a8639045e083204cc5dd16720b3477681f51db226443bd8765058e394c1738351068a041c0d191cf1d02387c04c814d0197036c60480ca85cf0da41ec8bd8858f0da40fa8ed90ef618cc31a86390eca01341ab81431d62083410882c722e645d4109822f1c3e3b1c1a18ef501ba27cc6428cf70cfa0b9a1b4c6350c720da475883d904210da60fa8ed906d20d5c7298199034639ac7408e1f01b652e4604d2431787213c0db499180aa015c4c842cd859a177437286d30c6a304c60482eb052e45d45e14c098dca1dec5ec83ab18122fd2609c6e50ef6373c96a8c099b8e0e8a166c5dd03ea1dec3b28343059a2f025e4ce4d1cba197472a4bc197821d940fa877b0686378c1fb4bc38db61b949b04bc18eca07d43bd834303aa1b943698b4305361dec1a8876518112d0e319863505aa0bac17d8c25185a3c1c37c8cf916850b3631a91750db61b94319863900fe014c4e181f305d60b325a1d65323b12ce631a85dd18522ce41ec8eec967318d43bd92d519da2cdc59c81f50dca1b4c3b283ad07562f0c64582eb182516a62d484768bbb18d431c82a104223b042ee81ff076e18d459b82a11a9624b22eec5dd0c6a18e4150821111123b024c8ce5306ae3ac22eec991061218d431985dd074e168444d889f2446250444092c51bd117760fa83f70eca1db40fa8b430fb21f6c2368991048a0e2c31a877b0c660b5492e82fb1bc60d0c5e087191b9e17725e0c6330c6a37a45e18a6119152d0e150863516863f340de8dde968718d431c82a104223b024c8c6350c720a841088ec10eda1d940fa86770fb226424fbd207036d264615086351f9a06f46a749278792222667681ff17e907d64448f311e2a3acc44486db0dca18cc3698635124e07d44c887490f0e37bc671837f03fe2ab474a829717a126460fa89271e2a0d94372877b0c6a0b541f4839d168626446f78ce31a521eb438c83c92c35264611b8bc102ba0e243bd8f150dca0fa41ce82d50da622241b286db0c661d1c17d82ff05ae11a491c8b2d1322372c4fb4b43846e3c545e0815d11121b6c3bd86330da618d43b2837f06921e1c3a382ff08d248e45a18b2c83eb249c78a8bc102ba222436d877b0da61d940fa823717920dfc1a487870e8e3c5c17f84691386025a5e4c77b1e2a1b941f4839d046e0b545e0815d06ca18cc1c48bc91bd630b46948c8f05d60eac60e8bc697931b4c5e088890db61d1c78b82ff05ae11a44e1916683eb249c3698f151d66222436d86e50c6618e43a48787185a0e141bf8ded03ea323c694829707562f4474d49278da63c5475986db0dca18cc31c873119920e141bf81f519ee249c7838ded17920b2c14b83c71b1e33625e4c2eb1791249e664837f19ee18e4319838503ea3c54372877b0c6a3f7c1f4839d20c60eac4938d24a0c73c5477c4fdf8dca1b4c14b8cd91fbe0ebc7634f1591123cc47598f1507ca0fac4448dd91e0e3a5e7608e971e053f7e16c8cd89e0f18cc31a8c29185a19e46124bc191121db43b287d717823c1a7e6cdf119ca07fc6174f158db61b941f583e5059537b636d86e50ef64b541e983eb05952f0631c863311121b4c36d874905fa0bec0f9877b1bb21b941f4839d0eca1d1c3b687d71d523cc45e08d4f1df209b47098ded1b9e0df4ac48c2a9e0f1e1c7984eb59d6a3a1a3c3ccc90c6618d41f087871bdd3ad673d865d1d1939e673c8f309d6718d431c94809bdb45746f64e859e0e18f474f4d4f8c6618d46a78d8a9cf33b0432e8f149a9728bc59c81ff138530ae7988f090c7a3aa2611cd271d192f466f58c2b191d24b6372877b1a9522265e888890c6618d496f846b125a1f5431446c78d8e312a5e8c8890da62f4461189e7070e0bfca0649e78db61b8c4f34ddf9b2207fc65c4bd1925a1b4c956492d9bbe0f1c3198bd11bb624b444486770dca1b4c1bf83e907ca0f4ca418c7d1a3a0a5c5308bba9bbf1b6c49686e50c6a18e411d820d05962f4466a86331bb6222433b83650ef60dfc1f582eb18fa0e745dd83050f26373c4394c238c6618d46114bd197a224b2611c46b29352f4644487d50c6a18e411d820d0db61b9431986d3070e2f441f49291059a4fd4078846b281a4b7a5e8c6350c7208ec10686db0dca18cc1658ddf05e62f42496c8890faa18d431c823b041a18cc611837f070e520c73c8ddf08d64b7c742892d1d663c0a496c633184a27044968ea89d6718cc31a846b25be1d1474bc2a51da93a1631a8639047608347604e798ef618cc31a8de11bb6307c66a8c7d03fe3acc74a83c903b2347498c8bba9847222433b83650dca18cc369837f07d20f94a418297184639e46ed8cd518fa2eec1828793075e21ca73cc88906fe520c1c387d50c6a18e411d820d0c6639e49fa8ec11d5211ac0ff92df184a27044964e798c66336c44486e50da60dfc1f483e5290630f414b8ea903b22dca611c6330c6a37a46458c231785)))) (q (q (ReplayFast.packedGroup 6 0x3ec4c8806d00e228bc25e84b9114a3af475b83fb0a8227c6a9a812e914b1de43bd812b022e03ec05d806d01ae2294a45812d13e20d5caa482371dc2150476e48a5817601c4421883d116e213c4528f1119ef18340dd48a5825628bc1fd842b085a15044f88f2d08d23072173c60d0b461504452812e8177039c67b82e701d23b2c05d8053008202948e780fb1bba12f47674ddd8c1a06ec427883d291614d42a086f51d9102ee0298041014a473c05d8e4f08e239a46ee8ddf277237a64198de390a206ea6efc053008202948e780bb0a6228ba6eec4bd0c1a3b3a6e5ce25097a3cb260bca511066305c05a4dc781ce07026cec4492411363e2269208945f3c24ae68a2e9ac718cc31c8ed124a24a1a6a7ceb319c5352e07f88169a2708ec8924cf98c6618d4343867f163d28b602a8a2c984b115426f924f0afd28be78486330c6e54b47848c25145d33de07380e11c090c4629d8310945f28bc7484ce380a2013c75b4a2fa90a1b6c36986292526094c3a38a2f1e6133660748e22999335f433d8d7a899b1b6c37181a90999322679294b71e25320e31a8c8319120b343438c868a2704142894cb3862e4682647c33d2905322631a8c891905322e1e58098990b04fc2d248f58dfa0eb447a42e382da0b8a5adc13f16b530b62d18541274d30a636d86e309a13076319863518393096231947a983b1d1492e4c139e6232cc78f4c05879a02624f8c9f1180a14dc29c8e54980b3c3c2a08e5888e30154087847097ff026ca8993ab01652f6637186db09a52f0e41e934297835504aa94bbf8a76546a5a5c0e12a352d0e3b6877900aa01642b34b3982820414a464b37907a2f0a517c6330c6a3772516c107239d28a63068664815b014c05646f58c6a18dc37a49f38afe4bd42c044718c7218dc0208470932308ac15f91da924f027407180b28a3718cc31c851b077e520a484c09b016523c6190811a91131b8c369828b09464f22435c61d0b291e7e29a891c8cfb03a40dc45dd809e086c40845af8ef61d946468345294916a60a6919086d309b49c042e382de473a124c14d01ce092417142e781b6039c70e42cd8cf619e41f042ab841a19f2151d25906c507d61b58b808177393c0838e34813302ec1b48099078e07d415181fb121217743cf42a381320f1c05d86db0dca0a8c1069150854702ec04c83c703ea24242ee8ebe817718e405d8633054607dc1b480990c6a08441738e9505560e2c1e482cd0d8d0b9e31c80bb0c660a8c0fb8369013207d41a98e9905ce18d46a5836901320f1c372877b124e07fc1d28b372ae90aae15586350c72084405d8633054607dc1b480991d2a0edc36385a903b22e0a155c6350c72084415180bb06d202641e386e50ef60e746e788891d610a8e05d836901320f1c0fa877b0c6a18e498c82ab04221b1c2d78bf511123abc1aa836b1c9a34ac15182fb0f0d16be319809906d20aac31a8639042207d41e485af0f3e23c417d886a91e3026405d8369055607d41e485af0c6a18e4108879f29061b9436991b28b5f0aac36d86d30cee519c78345a99a4a0f2461242ab81320f1c05d82ab0dca1b4c17591b285cf0b345ec42ab8db61b9431a9175294a0b2a05dc6350c72264410881f506d202641e386db0dca18cc36985af13e602ec1aa83531c9a23c415182ab077e146c17342ab932218d431c82110dca02641e385af06d202ec1a983551c9a27cc02a88f117820a8e756836901320f1c0fa876d0ef21dec319876507920a8c15582a91a4a386c0cb81a51cce16e475e83ed1a260e9c2d448f183aa0da404c86330c6a378c17d8b43079233b46928d290f1623c205dc9f303aa1b9404c83c70b5e18d431c8991042207d41b48eaf124e02ec5a18de28177264431a86e501320f1c2d783690c7208440fa8eaf124e1b6c36980bb05cf0b9c3cf40bb8c6a264431c821103ea3abc6a580ba93e707d43bd876513e5264604c83c703ea1b6c372877b0c6a1d944c882cb22ea27ce1e08342932307d417987870bba2c5a495c73723961792484c6db0dca18cc31a82c705960bcc435c7870d691e7e77183531d7d0da63cf89f306d20f0461e436992562fa43cf836905f62dcc12089f3074e0b5431a8cdf0c66336c0fa876d0eca076492d886b11d647645a58677121124ae3cf82f306d31e7c0fa878706d124263ec8ce48f3f02641e386350c721e7c1088e9717d11e7e0fa8099078e1db436d86e50da61d9416582c70fb21d241b440998132264436d86d30f3e1d3448484eb195124262e68cb88f3f18cc04c89910f3e24241d3876d0eca07d43ec86e30da618dc671892b197254b42e684a3195124ae31a8cdf0e2218cc66d86f90cee1364a2b92c4921307d41fb479f932218cc04c8cdb03ea1b6c372877b0da61d943cf83690e921d345df8235052e0d0c5b98d6318791e7e31a809919be18cc66d8ce50cf62c5c04c8ce513221b6c36987311b3a1d341638bbf042608d43cf83a70c66336c3c2863519be19ec5148a2d03ea3b547738ea91d823a4479480e7029a1be4962893f1e161904228890903b248ca3cfc3a70c6a026466f879f0c66336c3c2867b0ada1f0c495880b2589264604c899113e728ac51781f50eda1dec31986390eca27cc3ec87db0f0e08e435882fb05fe025c0f9815b068638e461e49f38eca18cc0fa877b0c72) (ReplayFast.packedGroup 6 0x234a266c93f244605f48ef83c7242a17440418087010a022432d916f123610a426643a3900a05f41d1896d0b4a28e40b18a0487470e8c1db8831074616949998963100a02140218047010e25941c4836b1f8a14c4859483187460e9cade43a3900a05f441883a70746259c0b18964906320143c18041008a20c44b3824d253e0bac52982990bca1c34385893f146659d4525483182fa20143c1879d008201140b18965049a4a7c1d182eb14420efc14c85e5138a1c2c49f893d060e286c785946a900f1c4c379945e900b05f455f878d100a262c94f83a30b4a0f841d38a590bca24dc893866d144d201655f878d02fa201451387a9235e2964403921915f5201e2e18abe900b0ebc1d689ef266629623f8c2f323851fbe89c87eb075a271a34dc3c1069118fe33f8b1c8b7318b492b45a5876a0e8a29ed027064240ca0bec53d22d22b1c2d289f50a7a16e431f8b2b0b862c04b5a81d9075e05840be8a5d060e090c34d92c68c7f16e4130801d008e5abc38485cd152118ae3cb931e8b73263c1e183a28b4b4a9429ec41707b6104a266c0d52b2e572a1edc60507b512ae37c870112fd11c650889db06d62bea20bc04300820edc0ca441394562b1c5a081bd14b90e9654f85d515450e8e17596668723015c02986eb0dbe0b4a13dc0950126104c31d946302510596077970a824703bc18040d3a8064ebc6af40bb81be5532056c1631881028e00b8e9081331b8c36984aa80db44fc931401780e228bc07080db0176005ca508df5183a26447088e030972382c1fd865d00da37e404c8dfb020a028c21784d52915028e25c8e0b0a8212f47074099945e12e470583fb015a12f46fb8e0f0a8254dc48e406d81c2005c05d94a1183a384406d8df51322380c25c8e0b0cba02640298bcf00d9026651786330c6a011404c8b1c80db005c07080bb01b637d44c88e032942307470884b91c161974372877b0c6a37ec0368e07074633b41c681a31c11026631e8e0080db01b40218a2d002e038405d80db1bea264470194a1183a384425c8e0b0cba28bc6468e010c7a0f9c3b686db0dca1dec31986351c120e9467681a501a620146028c2080db038400b80bb01b637d44c88e032942307470884b91c161974517876d0db61b943bd86330c6a06346468e010c7a068c70483a519da06944028c8b19ad005e05d80e900da035c517840b0c6618d431c87650082494400b8cd911123a8402980a513223bc48e78eb901f6026431e8f1d02ca0e447388123145a068c0518e3d1dfa20e41908893232a09ec0d28edf27b23c621c8c6390c6649447508a2f08161b8c369883b1c7a52bc13084a30189048e07480171cae02ec51786390c66494475080990c7a3c7411c8cd900a6010405291cf01ae1de43bd8117072220f442781bb0246025c2369484872303a400b8a2f0c7202ec31992511d42026431e8f1d19b2014c02080a5239e03ec4c88eb900da18d431b812f025a14d41ad952b099a3bf20b2c0e9002e28bc31c80bb0c6649447508cd913223ae40298041014a473c07d840b111201b442c885f106e028c72b93f302ca0d5c77e83e91dbd028e7788041072102660748639017618cc92880171d4233644c88eb900a6010405291cf01f628bc20588891de201b404c8efd0146216442f883702ca395c1c8ca2d11e238f20b2c06d06b64fca051c1c500de530c1d781dc813302ec1f4801701d202ec66c89911d7228bc20588891de218e431992511d4201b4037877b0c6a1d9476f8343063631fca61885b111a0dc413d81ff1dfa0b0c5ea405d80da01c44f8401781b6389c25c80bb002e0624517805310761de437184bd0b6211c402080a5239e03ec4c88c1d0c7218cc92880db00da1db431a856b00ba02647158e3f1c6238cc71d863d0cba15046d7409980da01c451786330a6204744188837116222b404c8d710143171420b4099945e102c742842d1acd017672e8ea71b96390477a8f130a820c842d24017914a014c02080a5239e03ec05d8991183a18e4319925100ba01b4038806f145e00fc3b686db0c5612f425c8d1f002e3c4c72e8ebf1cea3a9c1fd8a2d0346071472088051dfe02643f787f102ca046c418883711622124403885f0856028c0509177298614f42ec890d0c7e05a41c8890a82cb390431c863324a23a9c190926507d63bd200bc639017618cc92888a5097a12e400b8991145e1db436d86e50ef618d47338e651c8e39bc21681c50346197445c8805074a39b4676886701320f349fc40178c7202ec3199251183a02940298041239e03ec45284bd0972347c3bd87650eda1de42dc899102ca068c00b4165945e18cc31a8e4b179218f42d18dc4802f035431c80bb0c66494405280530082473c07d84bd09721dec3b2876d0ef216e44c8806d145e102c36d86e5100a06bc1d28099145a005c71d8eb71d3e3a14459885f106e046c6af832102c922cea618321063e059677783eb1db9005e0298041014a473c07d80bb132218e4319925100ba3b0451783fb0c6a19742168ced1166005c74e83cd07962f8a00bca2f007e18cc31a81c50c7a005c0b28dc49a3f1dec3b2876d0ef216e405d899100ba28bc01f86e50c6618d475e8ea51ce6396c7888f2d038a0fec31e865d085a371445981a3002e0e940b28d1e983b11ac60e48a5817602940298041239e)) (q (ReplayFast.packedGroup 6 0x6523fac04715ce0b5c38287070b4a16848ad85cd0fea2014b998a7a8b4b010c02283a7149e26d2192c045008e1c0c32a87e90cee220459941e9806e1ea40f485a5137e058c4cd8037137e1e340428041008a011c043891112c219bc1c4899322720ebc1b5893d064a4cc23f4c045008e1fa22d2c03705ae1c142e689a083d315ec2e685a503d2201616b8705254a27320f4c57b0b4a47944a3880b0b9a010402381e9139e27320f4c5cd0f1a010c022800b03d211c49c285c9074e2bd495a914f146516968f28947101617343d48085008e021c18b9139100a0e242d28a8b2c12262a402d1e5128e202c2e6913905ae1fd6382870712d116964a488f30f1a010c023836b0f8e15b47e3457b806e0104022857b0b4a1fd42e189af13b62bec8f28163128e29044058911227225d23fac2d70e0a2932337c00b254515ee95281e90e0215ec0b185c315f515ee3d4878d006e15ec1d383b313360f3cb7e457b8016010c022914f0b8629020f4c00b0086010402281e902c615ec8a789671232294a2bdc3bf0766259a0f4c041008a0f844c583bf123100de337857b03d200dcb288ae0806f170c01b47f1860a16e2337c0370b8607a401b85cd14e116962e18af28af7172401b456396422a143cb83de8a9f154c2ca45258cee1336005930688e31ea479343df808a011c1d2c7090cb10e8e389873686a307ec95842ab89721d3a0bec04d16b500de155803702fa02140418045008e021c0448a0515562b9c3cb963f1572195c32c916f0de61c4c33b86d10db21c2c4b6835113a644e41d7878f127e5be448283c724390d46952803685570aac1a7d2c506530e9c95442df8f661a7c3eb42cf939e27f2155c17d126e449c1558a050f520b3c91591fd14721fc455c42cf954617441d285d7152e11f428a913b03060ca451c8ab30796477a155c2ab06ca0b3c2e88937224e05f450287a905be1fd41e383cb26be28e216fc03702fa1c3c389871715722acc958869f09e61d1c3a786d7057e134a167c937224e05f450287a923361fcc1e3871324762ae2155c937224e05f450282ab12da4a7c55c866d0b4a28e2155c78b02fa24dc8ad80370556274c33a92b314710aae49e887f03b20c141d78322806f05f44028783074600dc1558a0502c628e499989d322720ebc0ec836b060a2e3a155c037074605f440282ab059e27e4b88893f127a3c2c47985cd13fa5b7c7458a20859f0aac01b83a3100a01040239333138a44e449f85cd1e1627f44e58687139e2882155c0370c5a0e8c0be88050f3a058c16782ab074e0b7cade89c685bf0aac1d3880502fa058c01b83a30f061e74021804526660d041b282df14a61c4ca12826722fd0b7e402817d02c6010402389cf0597173451942ab8086011416f8365253620143c1817d0f3a00dc31692c5127a0b7c1a792530a1a24fc785946b07460b3c0b189c713d211c412b872307a60bcc16582ab13ae17344e6434f900a0d9401b817d0f3a0e8c31682cf02c60c0c1a89729138d0b7e402803702fa4b1449e88f30f3a0e8c31682cf0f061f1496e87c72c7a19dc16f925306060d3c1a889e526ca27621a7c085010e0e24005869a85bf010c02385250a463f82167d139075e0dac18296d8806f0e8c0be88050f061e740428047010e133449e88f3006e0e241678aab1436277c1b583af064a1f1a167c037099a24dc8ad893d11e60e8c130817d100a1e0c3ce82cf02c626d41218a05138a0c1c1cb816105be19dc3e196ab25e90b7e167880502fa058c5028045008e195438485cd13f90b3e01b84cd126e449c49e88f3110e0d3c0be88050f06011402382cf0cae19543b087670ed21b44381870905be0f7c4e389cd0b825bdc4ed43df899a24f4479817d100a1e0c3ce854f0f8e0dac1ef454f87460ebc0438085006e0e24266893d02fa20143c1879d008e0c941efd72913f10c9643f836b060a5114192852f1db50b7e3ce8a051566274c55c866f06d60c14ba081fb0f8e17441b0856d025614e42b28a96859f00dc266893d11e605f440287830f3a19dc3e182cf0ae22814b8389d2859f133449e88f3100a1e0c0be879d0cee1f0c2b687c5126e449c49f8905069e0e8c380801d05be0dac4fc8a1d1416095c1e987290d2e1eec1678a2085bf133449e88f3100a1e0c0be879d0cee1f0c2b68037126e449c49f8905069e0e8c380801d13ca271c4ec87290d2e095c1e987bb13d20b3e38987372e82585c16a85d12a620b3c2a78563032e0f7a01bc4cd127a23cc49f890507461c040be88050f061e740228047010e022418b800b26661fbc9f486570e0619dc35e87c50f860d942b683510efa00dc51c857128a628f201bc151006e058c5028953144215ec38982df0e6d1fbe5558a1b037a292a266c3a30e0220143c18045008e1fba1a7c3a30e0205f440287830f3a010c022862f099a252c4a48947244623cc40591390fd60e9c1d688391062248c3e287c306ca0d044e289d3069e285a266c3a30e0220143c18045008e13343f7d1390fd60eb441c87ef26664fa438490588fdf20143c183a30e021fac1d395bd0fdd20e64ef9333149513360be880523be0f1c0418087010a022432d916f07461e7449e84cd0cfe20c45908aab14361c8c17981bd0596095c52548318c5e011402386770cfe195432b87030016288455c89e9075e) (q (ReplayFast.packedGroup 6 0xdc4cd801914ba010c1b28087003a0824020878b0df218b449f893d1e16488c47992532bea33b4b3586770c821f242918a388087006c02180452535010620b80410036292c00583df20b1010600d8019006e02140418043008200740228047010e022416782d726422cb41df80790412286c1a0891905aa0f241b2837f2bee2c84b35871505962c7216bc2cf0036011402384ab09164fa44bf83ad14361a7444d889f120a2504a6d8b2505ae2c8438a82d90919122e245897f12ca15ec4c581bd12d915ee00d896506120114023800b0cae19dc20b80370b4a1a6443a448b8956006c952848a891b006c722877106fe002c39b86770fb1122e1d682cf006e007404382090af62454245848d07921a7444f89410fd61e0c2fa8b24891b286c3818a208917006c0058019010a020c04380890e621c5416c8737091619dc5968b252cd612322bdc89710161a743f58783144d0b3e00d800b006e011402389b327d2195c99086d10e0625842bd83ad006e265c18480191382021c04486bb126e456c1c983c7059e48b435e46bb806e5c444d344ab8036011402386ef27d212aa2fac045008e006c00586570cee4fa438187550f0616841f0889b0d32488c5108881165d0c96952801a803f43e4156909c8037007c00d8019064a2cf420b8a5d2ad6006401b83251382105c52e801f126e456c4c191328bdb1dc44ea45638de6104e1e495e2864b0f7439583250bda200a192d6cf0f6248d436785c90b7e2a7a167c7b10ffd0b2e3d6961a84171ec4961401f803227d4966801b13d200dc4c9801913ea007404380890f6e1ec410589e513de1af496489c480370b3c16b870700364aa401b83b7003e25844b2890112da259c18287f4803f021c01b801d04124ac416b87070e0a011c57382cb1472269c5598aab14ca15ec00f42cb864a4b041e382d70e0a00dc16585cd060e1fd44d04325803200dc4e08a2b14ba0c144c187f4859f4aa41db82cf00364aa41d38019010a011402380870712158c1928a1b144e28ac4fc87030fd219542fa8307140a287433b8a0b0c5e1cb2192c563060a0c941b587ef0f46006404280890e06599420988050ec21ff42ce92f5218d158e2b186bb064b00dc4df8a59164a1a745b083248d771e3c182836b0f461aec402c037008a011c5558a39134e1c0c3f4865507922acc33b92248d771e8c01b8045008e06f43f7899b14821c0c3f4865519da143433b93ca8ac728442e18a04859f01040238563059e28122b1c01b0f2618ec95483a7003200dc00e808701120c141048563138226fc38f836b0f3221cc35d89608f33006401b89c10cee19ecb3589b68ac7021c042838900360c143c9863b25520e9c00c88051682257c52c86f90f32091434e83c91316226c44c915b0ac60764785886d10fe4b1c322832707de09e41a5845302920d9c4578816900b00644028a5d0df2260caf1480586d601143cc92b70df200dc48095e312cd1e6638f863b006e007404380890d771c1cb0f82fb21061aec3db92ed096a4c3200dc087010a00644fa8805071227bc4e28037003a08244c9801b0f3220ec4e383d7245a55e44f2813b03fe21a44ef87032cc921a604380890c7619ec35d8ff720ae0d54846483b837a274a402c01918a627d200fc719003d1e663b08019243627d23c8d0a31eaa09b482f46cf92f62c4a31fc2450f211236246863e8cdf1e4c9aa457b806e091412189608ac72c9452c8a6113151236343867b165d122e02280472cca195c377961489130c8418f8f5688ef0c1c9d24349875607a203cc3c32ccd006603c84890032105c1a4848b10d20b6423b89f889170d2420b8079091200dc4cd8471132d0d2603c8037008e0d244d389610b8658244d74349882e01e400c86f3008a011c24589f9140a25941e681e92bc61c341d389c527d2002c1a492a514360c0c6d38a26891701e424480190e26010402283cf08ee571416a83a7052a259c0b185a5131512263c0878d0f160f7c555447780f2006437987130082011c8f2894b120a58d439c4079891611dc1e7807888ef12243378563003211dc3c785cd091a28122b1c01914ca27f43c6848d86525be2245c0370915122601b8489091726842e689a68913416400c86f3079a578c24489fd139a058c9528a8a891311dc2e68a05254a058c55f44778b9a274a0f4c3cd0f3101e64fe85cd1409006600c8804803f0ebc37f862d03b2007c8988489092a37cc367401f875e1bfc47788f9120e21bc2468278803315ec37f81e9006e011c41d80190ac6007c57389d3157e269c4b683af0f3a1c6c97f83cf1409007e0f48037134e20ec0f4896d003207a455581e9003e0ebc4e9401f84821c6c2bd81e9258a11dc49f8f0b003e122c89889d2803f4b1449b912723ca24fc436857b04821bfc13c81d9138900660f4883b0af6121400c866f006e269c4b68aab11ea28e200cc0790036006400f96409077010402283c3123120e63d385d728bd15ee0f4857b100920c638e88e2900b07a455c4799848a1e6221bc3ad086d15ee0208047139e29922b1c78f13a507a60f4857b0ac51fa638187e88af7010402382cf8b9a0b3a2b1ca2103d300dc023857b03d226e42b183e102c6479452989470cde202c4f485cd22722a14b0489868ac700dc0f489b9008601048f28947101617342b192c5074e) (ReplayFast.packedGroup 6 0x3f9c8848185261e59ea284c5330f4a00f401f803b156e47f44a589050a8a12142e28a9d0bc63f9c83b9109223a549c325850922261f7c54a889506fe46822a2c6f30c0e0194033806b007a00fc53185450cee079426f88c12496160c882864b20e915164ab898d0fbd14ce35394d886b32aa431787a50e2e187c50c878d06b2170c57285e30c450d6601f803b0ada161c56a850b0a66232489388cf10361fec1ac85448c3f28644ad87a50c5e00fc01d861f0ada161c5548ad50f1a142c2ec853315ca23242f0881b0612292230fc5d10c4517861ea86b684f32af413c85c315f109e62f095cf1511048609082790bc3173455e45098f6a59e213cc12104f217142e68a95153a161c3da91b90bc25154257861e84f3173450189a10f161bec32285cd0f561714477862f153a255c89e850912c2206c1848a36824309e401f803b0df21e2c32288f7119a048443789890b8622042b685870a6614242858bfd1599220637c86450b8623bc47689a11242253c4c6957311022ff44d648818fbe19dcab9888117fa283a4a7c9a1129e2574af08950931b0e1c1c2896d0c51262637c864511de23b431d89a1134a262455b95e1140526264ab860309fa030449089010b22163c359875091f31f541fb486f90de29bc2e18a6290df04844cf86f90c8a23bc47689a124be2a0caf089fa8c630dfc95341218df21914475893d134218c40909169151e21bc5678a8290df1be432288eb122e23bc33c83a305aa21ba318c9a10c6223e433c95cf15e2170c55b48f98c6245a437c864511d6245c4779127134e0e9c47c895d167648542e8886f05de0bc4480862291f30e9c8b487110e6e0b54437932f131a470c1d68a5a90df449c8ef83c707e509e654489a10df2191447788f910de23ac49e8279131223b499789bd144a220433b91ff059909e601c803d227227b44d78279075a295c4d9c30b13a926be121824114ae4ccc4de49a78df24b14795864493432ac44d085c315d5191601e803f0f1619124d0cab10b9a172453f95cf161509d601c803d04e9266e1ab9690924f038c10b9267124d265ea57832110be264e41b872885c70c749fd401980320b8a4c7c0191459262e00c8afe925b006449647d180321f424a1c01912851afe00c86be901f0064407475180321d423acc0190eb1261e00c935a93070064b504939803224e24bfc019228125ee00c96868d6f006435b49758032590a4b6c01922d50c3e00c830e92d3006455a45058032141216ec01905b9259e00c95c68c9b00643264965803248f24b1c01929dd258600c92f892bf0064891495380324592491c0192835246e00c93788a33006428c491980324b42488c0192579243600c92989217006492449078032422a480c01920fd23d600c923891e300648f048e38032475246cc019239d234e00c9184917300648bd4035803200d204bc019012d0c460a2831091673d84134906a915f2fcc1e783cd19350e661cc85e4914b006423492269137050c096488988aa236243ac7b517591bbe02886ee8ca319449de464186b61902439c0e1182d21a60708a28866b00f419a42e187c60b821a5d5cd069502ee02580ba90770bc4b4240d188e60342402c72f25051ca609f8728900703fca5142bf888e54ba01bc45f006d059615f81648fff17ec68b473b81b652e22fcc5f90e75106638284188feb002ca0e434380160d0a1a2c00b06891fbe026900e8fd31d8c3b287670ec20caa301c7050c051f263c496708f831e24af442db878a0b6a3d8c79310e51e663ce95f88eab3574517472d88024efa395d5d50c265a52394c0fd02351bf600c828724a2029cb50965a8ddf03a46ce46cf89220c0a362c13f01fa150420b949c8d7b202c44b8307282e1b141c9468585d61a1235dc5bf0b922a8234dc53101fa04fc9ed466f8ec21d9c2b3465180321c8c8ba87b30d3e136ca3c904b001619422a7c15708be153a265c1c501a5131626584c48c830a9410b8840868f002c1a3462d9e6627ca2fac14f0c2e06e22d2c00b234115ee38292b10c6a1b748d59461039a11cca3645238032459a255c0191a5d12362a0951a89173d6c7b787c11ed5105e41688b701920044215441587f6111c20a43df838a530c33d8204875308cc19b946327d50d3e0ad812900164fac23285992a521f34aa8840506550d2e0ad84650b3a16543e987cd0faa550c19593eb0a2e5542194c0e101d23da2193c7830f1a35da192c7830f1e47aa181c0e12a410b5e227845721f90b3e6c586fd04c20e2c16789cb11d624f46aa42cf9b161bf4130838b15923554165c3a904860c1c0ec87930dfa24fc49e89371e1621b443f915b226209cc1a58cf1064e0e5c22982230292352a044c30506d619ba043c03d26e102160a2812e8107006404b923d04721f6203cc01901ee459491e87d8808f1ca4b238045a8f258fa021c01900aa49f2020c0df019900de2a9805f0062110a00ec3552931006e01c80e129e9006600d800b00320c0c34d401986520114021836500820064962893d126e23cc8ad804700f24b74041801d287228aa00ec04500824b1449b915b00f224f4479804306ca021c01b801d04121e2c34e87a30f321f12041c037136e1a7450e4079864a00dc4df869d144d011e19280370d9e1724502869d134d0116020834f082e27e41928a590f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c853433986720312537d0af0a723ff21bac35706e929ae22b8449222929967c595151ea91f7600583810fb9298e5318a6501ca037c79a4a659e9203647be4a6381c203a406d8f3694bb05340a08fa894b7014c076809694b3036c7ce4a57a05e3dec7c44a538cfe5c4a1a3c231046e0d1a373c4630dcd293e30c90aa92571bcc3c1892a948342a47e18ffd29fe42ba4ecc71303ca276489646e781ea29020bbc1770a0d1b5636a86e70951037606e8f7c88b7016422d8096949b186488d464182821902525c04b1ee900a601480c494935bcc427413181fa04c2188c04d0621032660480c894830ce4aaf4a3d8c721b4c3bd934d068d28e60288d8e946f043c09d4a3388b252aa4dac0f50a0d207e0a3881e935f26d44d74a3182ae16523cfc83d0f3e1652516c45f0aa6055c2cd4a2b80a2482a514cf210c163cba513c3cb079a2f7a512c48f29a5153e26c8a250c0e153c0d184ce944b414c3079050944320249219512943b490caeb432f80160cbc3bf4a1b850e596a50cc1c7232d285e9e980c4942305346804a0f844e5ab2505c19b0ac10826115820891674cd401a479195ea35fa362c4490d8909ae3c8826b1165238e02993c9014a1b064718409881200d22f8c0f30be10e4e1d682430e021b041c94a098b0e4a2a126c24d0c661c2c3764437848610da502c93722b6281433a8dda940b0eb449b915b0d3a30648b48af51af5280e38989f893fb0f0c5c4479b8e021e6a4fcc243075a455a4fad33d23c9262e029898a93e307240f848c9820a115428992f5119127be325957d29cd27b602682d10192000440448bb829e4fb2412c44f2d1e137a21cc8bb10490b060e382c100ae119c325904b0872238ca7949e981fa522a4f2c091286525ce0e886ec85731cbc15c496b92d625ca4efd045092a3d224dec7ed0ba626f45d349db981a176460845d38ba617542eb8b9e8ba72ec42e98ba493b31ea43d287a71979275e30d902093a730cc1848c3e938b0c1c4e249d187920f34654497392e62e0a4e7c0ef012d27363259436939703bc1fa49a588e61c9c2684315879a26920e8c1d104be00a418a49c79aea2e445d58cac938b0c1464b49c180ae08bc04b49bf83f250dc1c287de8397072c0fb49bd8bb22e824dcc19d07e526de27a84ef012d26d64da85d50bae31924dacc6d0bb2319a4d7cc7d18e6174c63549ada7ce4462349c69306f126a60478095060126961e58bdc859f318c5ce82cf19fd11863da84609343184c308911688c311843eb497396920f3c5b4496b92d625ca4cfc99f1a3a33541e48c1e933f267c5f783cf192d267e1e683cb17c1263622394f493130254048859492e72dcc1e48b5492d70f341e58b46873f2e542e18ba90b9a2e2cae7839f176523ae3c783ab1a151f1618681f28f0b0dfc91846bf89021afa1cfc5c9172905fe189817f073d190e3c288eb11e6190c3e281d506ca0d0a4b1c36b0f461f1a250c4a101892576049932292b72d741d68c4292b30f048a24957ad3e2cd24aac7170e26309a202c467080a108a4a7c5b7021a04a2363c6c707960f3c5e5491781c22ce247fc0ff1a3523de1a1830d0411190632094e291df03f4a5148ed8072038c90448cf828a112c29d89f2919b0d540df8b7d113523260a2858124f2021235ec3ab0d79059e0828166912b18cc3cb877e9103056ca92486f86aa04ca416c1050a7204ba40dc3cd26ed1bee3d986990d6f1e5c3ec468d8e2e1a3232fc151299508a6114969a815302a4062464588d6141a1dcc3b92c02094418593530e1607bcb2c461f928a13422f0c2d92c9115161ab8b388a670f5c960450993ba0eac522441d8d4e1d1a1acd07920e2197482e42799e863dac29d8f6684eb03cc180406b84f201ac1058ac5041617bc2e6862509d22a3a090c10b2c7501ae13c812113420d6413a853300d6187c20e86af0ba214244d0854512ae191431145458a8a17349898a6e8a8b1e343d2862f2b9e151428585cd12aa17844fd8a3106124b8c336464592c6189230fc06b04f22684090835904ea1744299841d2626187a20ecaf1156e573c20e461f8c3e27ec2e68a028c3f14242a2861f0b9a255453785e1146219b418497228c3f255c54e85e1146e19b44a38897101619d4ab5896b0cd227422a2cacd2b9e2a542e68a6a80d709e44d0812106b209d42e885090a661e5c303800100ca019c0358069007200fc2ec8adb0a8a187c41694c1019219144a2937f229a3d947cc870b2791191650489a1007a41c47cd917501aa42540ff89a88c3f181c001806500ce01ac01d885511b6210c0df8581025e3edc8288fef020e5ac22a2c06500ce01ac034803d007e19dc2a2861f298221540df90490c9640aa30fc03d007e43fc32590708a8b1bcc4d087170f4a0194033806b007e10a44a2865f209223fc0df891710aa17148db81e48a131e5c2c387b50fae1f6c35686af070e142497088b88a13161cacf95d1008509d613c89a102420d6401c803b0a1209d42e185cd14de178cb448fe7030a3db220ec5cd150509d629982752b9e170c57842758e121e344d087170f4a1bcc8fe945f0b86252c1d3886d285a597c20e95cf0de613a44ac95ef018218a44b985230b2209d41fb89191359142613c89a102420d64284858f0a8a160e274966c8a8b00e401f803b14c6171454e85e31eda) (ReplayFast.packedGroup 6 0xb2608682c90d4b062435246d1836658bc08780348d4b0f9465442c9821a0574234859d0fa61f543e6818f02e605c4352951f24f60e14931848514ca498c1d382c907861b42352c3e502190e6e6328c030b7e300216bc1a307e90436086818b0d4a0e6c08682d722760e9c613929507ea0edc1ec86d1206230645278af48d4b1a941cd810d05ae44ec39883a708d248044da84b90b3a180494a80d502ae030c52083b70da3502c36882d90e26319460546a585ae2f5c1cdd2950b1a162c08682d722760e9c352870f14b60fd41ea83d90352068c1cd9263184e11cc98893970e221b4458e8c188e1f0b5c66686a585ae44ec3da858d0b16043439883a7240226d424b84850c021c3c02980a514b612fc25c80d507ea0f540d1856b022e1d9c3ba8b490fb21a949cb87111852335a387c7310b16043430089b5090a125c90082d722760e9c65481ad0aa61b3426b870f07aa030c6698cd78da240c2669c3a718532ea43688c2897af18045eb81ac821b043416b913b24c52d761e091a0821b0434669815b094a1b54232947b0b3a1ed45ae410d99a611a40ad859d0f6a0f041fa91a12c76043466b84b9035215aa66bccd305ae0f048d086010359333630084cf0aa606b2571c7970d5e1f621cdc7b5199a1f64357840507351aee35d8aa70b862b8a669c2d7031d32a60d5855103610b5e16b819d07e9305e3b096e298133f9c60b90c885af4a540b982d697af180409b855317ae16721cdc9e10ad50b8612982e116290b5e0c48601030e14d41d383f5073606641ec82d7090a498a16bcca91842301430682d718121c4c3684ccd8f6a1d9c894856a997b06641fa4ca9a15e3ff47aa8fc3206227a45be8868991742947fe8355213d31fe93d8bdd8c02133a368d40b05b231945ee42c985924bf496b91a3233e1b44019955098d720f44278b4e96ab442c5aa90a682cf027c0b34c658b923b325eecbdd18162c645f54c3faa2a3e8a614d0191f8642a4a6990a6984f030c9314c219efe54547a54c19a15640648188fc3149e03fc07491928cfb186433e47cb88da1f2c2cc4c17863e41da606c6eb03a623c2604cbbb05b2307a602cfa12a2a3db24dec9bd0ba62eea457c8af180a34ac1e48ce4980b22bc6174bfd9b4a4e446698dda974b47148e483a293bf355c6a285d91a7d06feac281be934b2e944ef41d183a2285a30fc9a50c3d2f7e1188bde97f7171468441cf80b253ac21e81ce97e7505439c46f18de21bdc1cf4bdf8ef607e230fc47327be187c2524bd586fe0fda5aecb5d0f9e0f040904b5d964a2d74b1d803108452f3e222920a8fc34f243f080c494832c745204bcb971e51425e4c0e101692ece30283dd26a12eb610f821920b91adeb2593c70d6d2eae0a381411f552ea60a3814d1f9d2d466768b632bc62d425d2c493091e3d1a5d0c18907e52e7e517945114ae111c7864b9582ba16525c7c0db01c23ce25c5cc110b8a2fea4c1c30d13061dea5b9c18907e12ae6252926285af0f0c0ca408f85ae51440478ab896c340d47f7835720592d763cb87092b46042c9f587d896b7062c1f94b558e66440a5a4c70d05061bb25a3c16b06052d06239959c8eff1dfc8584b27964e045a59ec141029a3ffa59dd0111ffa1ccc805477fa0fa197485446d18da25ce206ec77f01b92cd61ad835721750d4e8028ff906a63ffa599c37f06852bc63ec810b06552b2656485bf15e12cbe0798082965b3d547b787331ed12cae7e18fe90e663f8a54fcfef1f6e40d48168a9f20552c9600583330fb12c86111920a963b3f0c29890a68a07140c8584b1388d2141a585c0ef01052c06352809695ff45e4818432d865a4bea57dc0a701892be6ae688b295e71864b594af18cfe3522459c6d30dc6128a3bdc77b06891f1612d817f11651dee3e28340822f1dec3bc8116959b19341a24a4b809a292a047c2d7159a5142045c08f01161662575c157146d0e260ae838895cb02549f24ae18472273a56dcf1b18512b5623996048b2f05342cb429d8da61b9414e4a5d84fe0a34376414994ba0522148cc4f0b7e3142140c29105012b3e1d58b80959b114c22690fa959316fc2e58d4c8a7b14f47d78fb106363eca55fcac9157e3f4418f906895932afc18e831b1f752b1e3c785e4958b0534a864abfa0c23f2419090b4957b0144027804b1f092aa61e183ec80c301849e08aa895734434223910094970144525414982923e940a18fb088131df42044ab7807600f401c8f3a956b11a407b8176940b0e7c63a8ccd1a2a281489c4ab386aa2ce2551c09f0191045e08b88d8930b03a402681412a9a26120e7c1cf006911ee26984cf08f6110a16bc0e90372214c42a88150dde0b5a52bc03f01d22a8a3bfc0e714ad07460e8877e81bb037452b4a5d828e2972558c1412e4e06da06ec0eb01b92aae8c892452a2507de0308033038e556a0e5c1cb03ee2aa631c877e9547113ca284a9f863e266a54ec48f1aa12a5e02b822b012d14f629e831d063e40a254ac539152314ec8578a8f898e42a2505c9590ee24d024d6c19b203126864d089ac8acf282c2b34a8b81ca03647ce4a8980764ffa519c22714652a1607280e91e95294e529825295070e44ace4a7f8136575252cc0e914b105260a48147027e3fb253dcf6912123e72538d4b10166026c7cc49cf80a6273a367d0191eaa)) (q (ReplayFast.packedGroup 6 0x413a55ecabd15912bde0a78aa381b62a8a571c0f501512b26829861722392af6304860d20a12ae6871861720752ade6e185c31b052ad63248d1c8dff1bfc1a444f989f23652383c70723c529e60b181bd1b290ba6517840b1d523b046708c2b298506fe17480e7037d0cee3dd833a94ef379468c816319a129ae1ea81ae94cb28bc24a848f1c1929866df85c51aa5287e517840b018602624fecbfb19d5237e88991210cba426a3fbc70111bd0e4e3fb8947112e202cb7f86bd07262d7a46fc24305d91b0613b93c90d8121d67bb82a71ff11b0639084d68877056cb724259945e114c2238f12847b2edc68c879b1835072e5538b09081e29e2086c65d143d034606886010b1604343bc86d30b1a1ed446f86c1003210ea068c0d1021a1b8cab240d1821a1ed404180d10c661de43b9876507860f049b681cb1d5103461e1810d01a208461f5878681a3020c06881398b7e2bda068c601021a1de43da86330ee61d941e081cb24c6043400c858b28f61b6c31a86390b1a034412c80970a46084411e80990a3a062c09c8b26821b44fc300810c8bef227cab8410d8bee04342c6858b0d811c260298059099d1b061f3962f11e917de04185f714c904e602a854b0aa604e436045f7876e4a54384810d0b1a162c1f388f52c5e17dc35d4709821a16342c580830e12365467d8abb1232242c603879b17311c2689f8083074e16ec6e88d0f0f1a342c66345ff8f1e316a28fc6ff03d111be38296f487030e0404b443b8b1a1c843008f510e921d34359894313160cb602a81ac821b4a541db83c30782043421d874f1dca19dc3ea905b07ea0f1c196851f08de316c5c98cf514c235ea237c3b707820e9cb8a846f0b9a27f2237c5cd08dd147e82d8ee5076e0f0c2e4851f0bfe172c5c245ff8b960e9228fc5cb19cd0cb619682ce8877020c21d8d7f227e5a7221dc43b076e0f0404183a70b92317c67d878f1a1632d221dc083087512a63d285ff127911be6288d51060e0764963915b0cea328a165c93f059611ba1d2cd330f1611c464f410d821a01b2196c5cd0b92355a086d05b227e0edc04183a5021a0cb42df8d1907963342196cd0f0796331a086c3a701060f041e1810d074a29ac1f2838514ca16344c583a71e0a12a438495a3065a147c43a81b289532ef4254878f0f163202535c7b50fb20fd43c08797078e2ef42548a659b7e170c6bf44a98fd624dc89391df26ca44ba1d2cdd10b7e3792086c3c3078216343e783a5139a50dc384847302190e963ea83b707860f042c687b501060fd41e383a509522b8c89f84ed224a2aec529c5c315ed12a633b84a8874b1f3c1d283c70cee020c254d13f095228162e485bf1ae912a668c8c79176e29846eb40a19cf22c7a041c0a101061cc41f58787145e102c64686e30c661b4c31a83c1162e320c5298ce102b6061c0c5894f1c262ad42548495159102f605e84a89397554c9d593a88f73014c58540bd88ea59ca041c0bd140a01b424283c30e6202841f583e71396014c1db83c1252a180406a96eb13522794180963b15c2167411887b501062b8c305899f0f7243cc820912914d62ea442b4a05814202f41f38c7e9003036c59c460b8c16413c30691188c17182c30c90528f73267c53b8a0483a31ee440040bd817a074439880a107ce1804374c3c323a227920e8c0bd01420f9c30084690b3a1ed407b8469036658bc25c8c17010502f605e8731014211a488f855102ae01544528231042603dc54b89530aa606241f58485030e065c55b8abd180a2ae4610860d175229942268bca817b02f405083e70c0206ba05ec3b7078202840ab805508d2246448583e7074e46840ab8055114a08c42aa855328ee254c23480f7152e1cc488f847305aa063c05e849f2402195437880b10aa615442aa854b252a32a4b7584bf11c625cc0e9823f0dd207443c08b7d2c5625ac1cf8d1116a12df6436893f0bc90a968a182a505523e1a217c3fb088e10ba5a4c44924152d1e5be89e8965b184c0dc4affaa263e2a56dc91d082e210a55ccc3f1edd29967b395151f3529364278851107a29449d8812e948329441814a2b820a522a4f7cb47232125ce3bb897292ff28bc20588b312f71f44931488981b606e2395c0e90e550e663898398869f57341a7477588921dd2352c1470d4921be30d8888905b053c41646f7828221ba2f0c6f70bc1194602b86508d0b0f0c342496795b62f62098c13f0261248e11a89ee904f118caae47c9842a569213bc72104ed01e62348078878b1c144bf42dd878a0b721efc21b07bd1dd60728bc08d4b03844134333801625ea164c6eb12cd08967a2826920290436491802528e90286086815d0142061c89d818b044a1674234846515710896050810d0316061c89d83330b161f343ea87d31b7a08941f2852301e232a2112cc1302421b5493140f9a09a537482440a1821a05741b283a701f256ec2ce949f088a11a42328b2b15fe00ec0a3822504a606ec57a913f07820f0c4288c5b1ade2e4c5aa88a90f920282112c619149e293488780e7044a28aa07cc10d07ca4a5407c80530a6a162c3ea852301da033c0788b2d16562bfc5dc884f107a247489f83b70786063c1cd940b032e0b64527899f1ff503e607c86a5021903e6164810d01f2527c5ee40f9831e0b2407c810d0b1605cc387c6bb0a45) (q (ReplayFast.packedGroup 6 0x19120a5d0530c1e413a08dc14b023507ae50d8287005656da0f4c5750ade34e20dfc73f0fb9059e0b3884d2715049680689171ed503e60798a5d0151011e07c8047145e102c49681bf003206445db92631166147437a88d9131e049405187911de63a047778e53177e39aa0dfcb7d008d03e63e8804781f2011c0df819128fe29aa0dfc17101f303e402381bf047a06441cc838f072a049c1af80d507de0a4493181e903d626f21cac047037e03e411e8191071e0e640c996bb156a03541f789af072a26f40f48290872b030c44e89df19fa1bfc1f7435f837e0d7a1c7d47f035908f60df804701f206440c983fd0732438481c814f047a0c5c09381bb10a6223c1af926301820b843df837f072a42dc1bc8213044651fc04b90a1071e26a21afc0472d7508f60238399207243840df83fd032203e4b5d91a124c60d7c11e4399808e06fc1fe80f92d760e621fec047037e5aec14a43ef93b6307a1cdc2fb17a90e4e4618de6837f05cc0df8393073626f407c8ab505222bd41ca85c3156e36fc38989f919810e6e02390e701f206fc0b98399a8160eb427b439586fe282c3ef83f7024e1ac447a4393837e05cc0b080f90f220e4c55a89af137a0c1c12185ad072d0e4e17280f9037e1e4402390e1207205b40dd885306be492c3c881610c2a129c295852d21aa3f4c09491a1030a05643f790011ebe42dc467803901c2566486c93ad21c90d7e39884eb10de43720dfc1bf05ca030c0ca812703d71c3406193cd09ce13b4485809703d60ff2172c17324c50a466b48d830bb235ba0dfc16d04c205cc0b0804701f206fc24280c3265e0654094813d05222ad44d78399060e0e6c1228a110b8636646e187a727490a46148903917323d7a148c35f09ed06fe0b9804701f20e4c0df8ab513be227467e851f171506fe870903919fa27f4148814f037e227420141bf8376215443c82610e620bec85080e7037e174c172821d07290e6655a83ab135d0e4e4fe83ab05210d7e1d587bd0b8631b2023c04703220d7c3f383d513aa05fc3b8877d06560fc21afc0470326064407c947f0bf60e3c93180c3156e502c27b879b073508f6a05838f07361e4411e81e91b0508f61c9835f133e08f21c9c3c707b208f214acc27032508f63c8823d07261d4c1cc4047852a011c07c817102e606840cf940b24c6121427b83ad156e0fbc1e584ffaeb632ba27bcd090b8633d21f7cf912a2a3d721cac3cd07dd0a560238195072a049c0b981a124c60a5456a84732616118c4854395808e05c40b085d101f205cc0d0889d24c60a541cd847327320b5498584d909fe170c6e18d0918da0eac1ca440399fa27f41488b8b14c20f341d58b50808f029c0b085d101f205c40c284f702e6067c0b68c27008e498c170837f12b2100c4c1404781f2309c3c892632816202425389ed1682011cb74856919e9011e4f08047128927b6a0587910736090450881e98b861c046e181e91a11202623987211b2613444f0943f12890a4663685c505211e463c883af24d91e4662283ad16bd129e58a8af5064a58843c895bf0f7a129a30accf5172615a61218a1089ef06140b8816101f2136425e80f502e606840cd84b5149613dc900926309ce0fcc16a84ff15ea27b430a880902be301227fcd6f1ad2360cadf8d7f09fe1c4c2b44a11ab7e33d462d87bd05db1e3c18382ec93db0fcc2738af50ff218540af8919133d13de27b84eb04a633f44fe816319821714651480995ea14ac29686151ee23ee47ee8fb51f8e036c2258a108ff33f6487547bd99ea0eac62d45d39b8e039cac344bb97fa26bc0ec85d289630a1c5ef440981b603f418e8d2280070b444f688091056000c9c442678002482a0d5c0db063a356207cc1ab01f251fc0c841ab957a03e413381ab097a25c2133c97107b20f541e385d101f2064c0c884b5096212ec07a89d92dc2127406184eb09ce099c1f4830113ca08c43fc87f5183210241a1426789ce13ac0c980c3093e127407a84d903220fdc0ac86150956463c469837b046619c455c86550f7a099c6e747dd8e860bec57146d593ca04a230fc9e5146d03e607c8abc8807451420187710fb9129629d8ada81f3067c0d089d901f22e5c9ef93ef094a1b548c3861e972f065427684e707e65b741f840f992e206140cd84b509d648042428c1b0c2e2e5c97380f8983740348888fe50d3644125e0c141036d0a5614a83ec973356549ab49d9a292498a14ac19502120a524c0c3cd22b1185627684e70a4513e627c83e0849b1cbc12643599782185430b903c84cf19cc1ac941104ce1dfa1acc6f113b217247754267a8222e6413383588ff30fc41e380f705aa13644a9890b152e24643ef8671157226043fc8dce98330c340938343180b08c404b4bfb85a2213a3fcc9550ff2252c4829204930350441f089810c2e21ea5ccc5c91731032606d80c8852b06549f58294946705445194bd981ea2bea5ebc9b503291fe64aa87f8979714ec558425784ae0f4c91b41e183c20d0a35fc34328561df435f85b6978343c430c903e89ef13c427b85230fbe2ef63a283f6976f287c9314b7d9e52185c74843bb877635b42ba856f1b2d2d463c7839887030e0c1c04b278ece1dbc3eb4b0b92861f5a360c9e10d81140628084fb012d07260e4823126992b2687a8617208125c64b890510c2a) (ReplayFast.packedGroup 6 0x1f647918149015e11a44da8298829303ac3b6876500c21f643b98a2f007e18d431b86070b0e37f412c8d4f1d663b44748801728a20504a3f8e5e81d7002436987730db602bc23480610e922f5c3b9876d0eca01843ec815d0da602bc00486e30dca161c30e8191032a2f6414b85ad0466262a057c0610eda1d943ec86d300121b94057829b15b20a62057c77300c21db43b287d9001202bc1bf8aac815f1b4c37282972792259a030c00911f21dca004ca2f0816018407580088097050472f400980121db43b292410ee60344025806102b62312025c77300c2056c004876d0eca012c60e8079164a36f2025c76d0eca002492086350c6e1dcc0688dfd051601840ad876d0eca00242c787b90292181c3ba81870dca1b8c057898f0146012c64687d514960834108428b945e111c2278f0c842328bc01f8b0928a1018600487730eda1d940308af9183a4902030c77301a201843b6876504220a2c6ec87d88a37028c517803f28a20b1e0a381411c550a2e3b98009029216443b687650b1e1ee430386350c6e03446fe804b191a28bc01f87d5183a1dd453187d7041a2c245cf4211842200220a4c58f0b221db43b2828b165e0084b2d40eb83160262004c1490ee6034400480eb08d2056c2ca41498ee603ac234800901a224c42ca8157029228bc20580990312147408b41498ee60344004806081d700243b98a2f081622cc0688061926225ea004c76d0eca002403087d903163c8c14c40618ee600240c386070c6a18dc0688dfd145e00fc3ea8c8f1602062c5b583c12342292ca4482c700c239f47438e631bfe370473d8447124d0186a448a2f007e51442238e551dba39bc2a28eb680131dcc30386350c6e03446fe8a2f08161db4319876500121f6403082591a9e3acc7688e430a622e2c05cca2f007e005c0a3945080131dcc00486d30b1e03443ea92ad0c3a1ae427486e30c6a1b6c1fa83c30b5a1f840ce818e801300243b687650fb2018405c8189053102e63b986db0da61d34517840b1166002460981490eda1d943ec80eb0b1e1644303818f070a148c52d80b91b6e03ec7488a2f0376563c4278e2d1c7a287470b4149945e18cc55d8a87081e2c8a004c6250db61b4c3a687730c0e03443ea851b179a18d431b8dfd19c62c040758a2f081600fc1fa8991033606240a48a65173e410c7448dc100112646517803f034e05245cf8e891c5e398c5128e8681a3161c06847d7828e053471b42998dca1b4c14c8a2f081618cc53047738fae3632025c04b1322338a198c37f0f210186517840b0eda1de43b986330eca08cc1988060934b185c79247d796fa2d444d286330eda1d943eb863513c64b7c60e905b16692e2e6118eb51b092dae00b8e7d01c637fa5a8c9a5145e102c45993f5166b28bc31981cb12f52b66517840b0da618e4119934c81d7005c74480eb1cf92a6e517863314da2a6c2078ad8934b1db43b287db0c521db431986d30c6a1d943eb89e3183a4ab496f4775945e102c7448dff134a3a1c3ba8e18962b17aca3f4b099d5208547604b019602367c10e8e98809701440258e209603367c7624adb84a60f8c6644ab58b26011a535c253161219ec5864a61985633bc1cf42b7810201fc15b4a4b949639fc0a18e48949705040a68e50938343cc30d90f486ab0bf4280435386a60d544e04a37828605347f74a1180161dc4a0043fd87fa408a505d08f166a40124fec033083d06063e28181006927b653b83e093bf086c51c49db843e089c83c49d7807600fc7f049c186b642124dec88311721f7a4c1cb8f07de3d2a159c71b0565260618a8bea92ef161c8de496381a246f24acc6d9251d24e63118abd05c115f63ce87a912710a4e0ac857c85070a0c14986ec8acb1d843b385648cc725548ef87a50cc524e63d28cdc8bef17dc638492d88aa113c823400989be01dc460804f009a002442e8ff11f4e500c7fa458188aa137c9278580923f16342c580968d471a8c580490f8c362322485cbf1180e06f45f2458188aa160247ed215225d17de62c8c43037a30da2d0c3cd0bee16821dac3d5076923663c489628ed711243b5441d8e061072356c7970d5a4b920c1c3d50305231623685948ea319fc3a8454783fe0f3c38b862f060a1e9c2a3891f11fa22142a083628fdf1e9c3f748798f061e3c63445478e360f3c18293390a8d0ed61da972e90df55fc3ef47ef8f521fba426cd7702c632b240dcb8d02c62daa404c1b3146e06c23f7c79d197d1f763ce87a71a0907be0f789768f7b002c9a492f317aa1644485475387ba47b23a8d7452c6617821b0d66b03f60d82241c7272c8912063b887da836b120c24083910069060e0c181b512711c8e87190030a72439a37fc72305e6544237ac67f125517fe3c685fe8d531e3c3c58c74894715bc25146158f5e0c2492944e588ae1a5446284e48ba7206c89a89808b5b1b6c37a84d68af31c84384856f11d21d422b7c6d70dbe1d1a2b4c00b068a147e3b887d889db1d9c3b787d8894f243c1ff4125a01a414481190f5218e0d5409244898432088c83e43ef971e03647bf41e983d20fba201cf3d09123d321f7cd2d0af235020a5c14b07dd0ff64eb9012829726840a543ef934241421ccc6ab0d52025a1cac09d013e3ce21c7c4eb0e42543c99f435f88ce2702148c5c90b9629a211ec0f70e8a)))) (q (q (ReplayFast.packedGroup 6 0xb5417982fb18062e4c38d83ad0cea4a341a846418fda0e2c17043518c7e46ec1a88d7c86670ccc6c188eb195d0cce1998d7f07b718143a94333ab7e0ccc8b48c032bc60ccc1e38c5686670ccc65783c907b6300a199ccaf04a60f6c601830706d624bc6be867f26750b76553837f07821fd419985fb05b918f639884f48a1b33d42868d088c731c4437a46358c6a5b0c69e85c31a5918de1e787a92df918d669f85c91a5918ce9de88f689af0dfc26b462d8f1e44e41d793748be31c043f5458d80161ed41bf93410fb216344a1458989d2549a0a2c14501fa247429693b28b0b16142c488f48bbb0eb41b745c788da15bc47445af833a0fc22d6c3f70faa2cea2d0c72108f5165e3cb86990e164bda2c8d47f0689146e28d8c2e8b1f327c0b18ce689eb1f9c0b883b713aa0f548b0921707e20fcc3b8877d062617c4174818c89df28242f484f509de110429188828ae321bc1fb4565909a33ca28ec81b16e909ee13d83e08a37302c5fa81bd17d11416b77891289af0bec6c0400980122842141c009050503e600480f8865f002419741bf801206fa262c00914b9129e0048ae2893300243834481801225ca230c00915e10a060048280886f002450b42c180120b02054c0090151048600481208817002424c43ef801213121ddc00910e10e3e00491c686eb0024af8432b801255ea188c00929a90bb600494de85d3002419542cd8012550a163c00928d90ade004940882170024085429d80121bb214dc37b06fa141214cc37b06fa26da145c28b07c10a5e8ee8cde85231b6437087468303096c0c0428b9ba2331c0b18d0e84f732d453c8cfa84b31da4240424992ee258a11bc3ab05d9084638d85a0841b129c26741d7871e1d3a0e7c6070775072e0a088cc829302c41f740d981b22ffa025c1430095008e2c58022822f039c32040af829e18b2051c6d103610286222827a8133088c124408f8ee2073a030c701086d012e10c8374804715942304017843e23fa004c009145e102c31986350c72012c00b807f00ae016415b80231d6a3a345868b1f1a4e07cc2e58a1f1501008e00b8009056e01f403f8081009628bc20586330da618d431c806114d6185c0118a1f269a167400482b700b2015c51786330c6a3a8c75d863d163d008e00b80090c6a012c319806114d602bc2e3802280c3005c00482b700aa39740298e250282015c02c825901460124517803f0eb638446b1920a802f012c0048a2f081618cc3698639011e01844598469143e524400b93270b3a38bc050934d02ba14c47468a3d1a4e2a6462e401780c228bc205851d143e023c45984690132121402580090da618e400b93270b3a19dc9a6815d02ae28f408b81891c72364c6414017802e002451793270b3a02840ab8e411cba14c4aec869b1e5a3c6c78940a1801236aa047c04b001218d4319808f16fa2b6a047c08f009628bc01f86331d1a3c9400b89a508a214ac0a78d7b154a1f445db940b28a218cc31c821303ae07cc753408f801228bc20586330c6a1ad46c9806192f6012e0a4806100961b6c02c86e300a6187426b404b80120adc02c80550c0e2d0c02584fd01422a6c64485cd0047008c01080090c6625a4561867b155d012e00482b700b2015c02a8a2f08161db436d8211039602646b1804b011e33e42958ebb12ad012e12c80a3145e00fc7928e5d00963c4a0a4c9e700c102be00486330c6a2a34540867b14f9028602c805500120adc5a18a9b1912015c31a8a8d150208dc2b88eba80c30a2c0508061015e1b4c36d874901d611a447a815b0b5e08340a440af945e102c369942d0c3a1b8c3bc85b1001202ba145c0090c6a18cc35a86d300c2358495640a181421b6c3698747145e102c45980090fa202be0578b16814301840048d61014108de00486330c6a5252057c0090c66023c3aa85cd0b86351a030c62909e628bc0308009015d084602a805900120adc5a18a9b191218cc0e58cf90eaa2ca20e5cb4300120adc02c80550c6618d456e8b2316620b346444149945e00fc7488f311d820ba400b87d708a6216c2ee40eb81ee11a44b240b988da5242057c08f162d028600486db0c661b4c31a874d0d69023e00486330c6a3bac00486330c6a361a030c52b1e51012e29583108033087c2cb400980c21db43b280090fb2307400c877300a6259a00cc0610eda1d9400487d9183a25fc030876d0eca00243ec877308da1e1c2c888f4801301843b9876d0eca05743ea823700123c8c00c80f71d6601e44078a2f081618cc31a8c2b014100661bf8009003228bc20588b31b7a25ea00cc7730faa28bc20580091e4600fc31a86390c6e181c2c38dfd1a9e5204a3f92871d22028c025808e80130dfc369877300c208dc3ea815d145e00fc20586e3294a0024a3788b3101e11a47598d4f04b2010c94380af1d210026030800912ea0184a5280090eca1dcc11b87d502ba28bc3b68633053a03cc4078d4f04b200642348eb300f2010c9438e9101720a440e540b98c0e146a00cc7730012259c0298019032102be05182c72415018600483f706fe1dcc0308a2f081622cc234809901ea02bc6de8522815f1dcc0308a2f081622cc04c80f508d202bc5ca913f0e1d02be3b987d51d663b4431a86370c0e161c6fe8d4f04b23a4405c8e4280c31dcc3b686db0da61d9407580610e92) (ReplayFast.packedGroup 6 0x17607f805d215a053c818405d81fe01747fe8ed7206205340a3909f1f86041c14180ff206201747fe81471f86041c09e813a85071554081c54b05d103fe02e8ffd01fe40640cc90310c0e065c7c58889109e490ca898ba11ea903fe818805d1ffa03fc856860702c2040c30e90af0b460c647c581a3214a5a2406a82830372213c42488e502d2289c2ef4283a06203847aa805d1ffa068c76b84e9096612fc07d828307e50c6606d954a820740c4855867d109e490c074862500ba3ff49c581a51f1503fe02e8ffd0ada188c07f8b151f8503fe2b6805d1ffa181c29690310c460ccc8c980ff135903ee07080db1eaa4f247c5405da0620174081861d01f642b485385e9096a12ac8548fc30a760512081c1030c5103ee01f805d2062050402686070c3a42b4295845101f63e2c06d9507037222eca288fc310a2214c29d82130932492c8548f5524d2016422e80f5030a463c80c909f06da531207dc4bd00bb40c40a0804d0c0e42bc311862500ba0c647c580f101f6429c01f85a91f86056c0c2818713163d5410980e110d21254a28885108a6111c52890b121524d5c470826a8b5305046f4811c81f70c647c585a90c0e03ec0dd8b471f8516a62a0846681f70c647c5814102b606144c58f55042600e4070886910aa162485485411472293407d90b0863305040ee884f2486059c10dd5131ea9059e0a081dd109e20f406d81851f86576448e8b1d0a82560c8544103a06205043038ed321561894074867d109e214442a883d14a220cc0b390190b523e2caac8f55030a06247e190a3007603f408195070e522474a4c94a3163a0c6429a87af213e54a42328bf902ba22142cc83f30f9a0f1c10d835c8b530d7c0a0867d10aa230c074860709be124c7aa81851f861734a83416782c2059a289d3d70cf9059eb36805da062406430e90af0c0e168c02e848d02ce42a425c8f8a80bb04140a080db1f1612e48548541185a004402e44ab8c2e12ac7aa849d030a406425a90a9089614ec28985cd0c691266228852b29f9109e8568427030a3f0c2d48f8b01b612622d4c19f032e42bc7fe8539028912668568427030a3f0c29681890c2e541c7fe819907e5109e8568617029e3d5407081b9109e490c21384991eaa109c85684ab829e185c07081b9109e490c25e8afe8933188c57f88532496065c7fe88cf08cf12e48544427a15a053c30b80e10372214452890ab0c521154aac80af1f16067c0cb8a6e884711a430e8b4f08431e7c42743bd8db6417a10dd0b103f6086ca768a3921510e6607480db2156262c7c543759f8606147aa435f88922a3a199c0e901b642ac25e8f8a84d312d48544155893a118ca9f849d08c6109c76b80f5093a118c1348499049e0a0482f828321460dd46d482610c7625f43558db520fa1f2442c924302aa449452d80551f163ff44cb8fc3030a40c480c80db2715055676b80f5093a118c1348ed70502417c14190a31b5209841998fc3132e3ff40aa8bbc86673b5c1418da902b22ef2134c0a90e0610820eec60d111103ee24282390476427c11a905f045e41f407d90a7091e12548558f5504d2077442d8de283bb4f2413081c50666500c7e140fb890a02540ee80fb0c76109a199d3c903160984851831b2701077611c823b213e08d482f8091011a01fc04a885f10c220dc213839903ba0ccc7e1831f1abe1ca480c81971ff90cce11c823b012259a401892a70251077611c823b213e053411a905f007a08bc83e804f0426023485683330c8a42ac22a80e9102503ee11c823b213e08d482f822f20fa07141098091011a07740ef8261062e0c7c9e48fc301f63d52134c60d097a42ba112c18b07ed03ee112826906be119c058805315c2344c135903120fa427c0c3814d203246840948ffd006203ec1ab841f27e6121440e8302844b0d7c058902b20ba03841de826b20be061c11284231f06014c68990650a8a46847f94423877a417c1af905d054e1cec4e592430926213c83985a920ca36f425543bd847236f4892438f951629ec5458a7085930e3c36f83bd0592094448181e700664c2c06184e708462b5220dcf6d1e9618447b542c9877a030c386831304a24e84164870702f2106c01a470781860ef40c94313862605d496d46b38e8a18a2313c5e90b0e189a346cae915de2a84392868c8c072a4c56585c116090306490860323fe1acc49480c11201180e8ff86a70c0519ee1fb82f305fa0bfc33d46ed8926523a2bfc52d0afd1b9647388e52496213c2bf86e380e206e236dd175038e468cb5346d3820a0d6c09646d19f0e0d5c7bb46b98ba23a0a35ac90b07c119ee4808571120d18ce11586328c83094c1edc3e305b90d464ad83af07562de208ec0fd0a620472199c629097a188a139c7010be2579413942e187e20fdc1e392ae85bb0b7467a82e126de360a170c2e118060b7467a8caf23ca251c40581711366458462d913917250b8616e968d19e90b761c5833318b60d446bf8caf1766360c170871313f22e4c1ed932f05ba498a1edcbb31b060d446bf8caf0cda251c44b871307160b844fc8b9312960ccc62d8c03048a23ec1ed8d7b0b3e169c16e8d6e87b72ecc6c183511afe32bc336894b24461c4c1c582e113f22e4c1998c5b0cd207bc33b95b886a30d441ed8d8286a319041998c5b07822f543208caf0796)) (q (ReplayFast.packedGroup 6 0x214441980c7270e42b2063c08d1f16065c80c903110664ee408c81a5215e00dc02e8157131642ac30983e304a6031c068859508ca2c72063c08d1f16068c1f9408d8206406481880c7034242bc0468187031208bc7e1408da14640c40819019018e06647fe8141034242bc04680db00ba07744278851107a20cc10d8167030a42ac7e186c511de27a4854909f0a6a117c5ca421ba062040c80c80c7034242bc0cc8ffd0282077442792430435031e0819019018e061c1f940c7820640640638ffd033642bc8188fc307e60624117cf550c1a1a92063c0c7025606cc8188141011a040c80c80db036e214452883f507e6061c0ae81891f86108c7aa9559215502360468103a062040c7fe820382822a8a081c22f20623b5c0838203029e0534856909f2b62040c5da422f9f8640c40ebc14715450546130828f29523d5207dc44b015d03761ab809d82824e3204ac5390c1e2322048d27513d100de01b8091011b40642139030806f024480c8037011a3d540c48e8e811b023401b80950aa63ff40a1808d012a154c29a8091203240c407081d7033a2aac7c5409580ba2622048d031013a121401b814d012227bc7aa409181ba00dc1b280fb1ffa0894048809500ba3f0c2ce89890a6a03441998c8481f70374046805d0aa6262206ec09d090a00dc1b290ad02a203747fe822f1eaa03ec4288833270e08947e1422f93de40c207dd03101f617d206ed0ad2062037441e884f0c2e06ea06ec037215a40c4082836500ba226c1ab907d045e4afc3ef861704a5027604680372062053406e8f5504d242bc04e84b92156184ca47849104650276818809d01923e2a134c26901ba3d54818808d042612e40d290ab1ffa0d7caa24269a06200dc0a68f8b04072a8c81840dd840600dc818814d011a40c425a84c721563e2c06e8512840700dc818814d06ca42bc1348ffd0c1a0c641014269a15e40c40b0808d042604ac0d684b92156184c4c28233aa4e429a101cf8b2792068c554408d811a080c2da808d02e6080e02e926283af00dc7fe836519162ac207fc893062e0dc2046d0a9006e0d9404680ff197a406207fd031006e05342428365042603ec07f860d0c2e293c85794e9215903fe818948f03723d5442a88c301fe429c09994f9215503fe028803f088e514207dd03101b60b5c7c5408d890a42a401b8ffd028640c40469019020a03ec17390ae81f700dc1b284852062023480c80fb1f1606a41fa40fb9ffa4e7c7fe805d0a6a14ec4c490ac811b40c47fe803706ca084c048809500ba109c04690af033e06847c58c8b01b62b1455887bf0a6a166a046d031084e00dc0a1860d0a8202347c5819d214a2f0c37b408d8122025402e80db03ba10845268374806f084c048808d012a427c4698233047640c401b80ff01f6075c101877f215603a482f803d20fa013c02e8ed7149e51440a0814f028e3ff48568fc3020e0d2c3f485032c9e195c3388dd4840742ac074823b01fe08cc82f803d011a025404888d320fa013c109805d1dae293ca288141029e051c7fe90ad1f86041c1a587e9214e140c32b8a9c83af427c11d803701fe08cc82f803d011a025404888d320fa013c81880fb215603a410981d700ba5144309861b215e42b42a68b9483af05040a781471ffa42b47e1810700bd03ee84f8233047600dc0998503214e03fc81890b1011a025404888d320fa017407d8507090a075c85483fb25e210b20ebd09f047600dc0998233012a023402e903101f6141c24f86550a0603fc82f803d0122234c83e804f042612d425c90af1f16183406d94512cde051c6dd8fc30b4605560c2901881f708cc11d8503214e03fc82f803d011a025404888d320fa013c858821300ba1cc482d872105ee2bec07d93c920323e2c9c5882b114e22d440a842d0d2a05040a790a90f7e3ff451690ac82670174900872102a903fe858805d08ae114c22690ab214e42a4900840103ad00de84f90310466417c01e808d012a0244469907d009e08ec8588f55006e03fc09990af03523e2c1018457089a09a4855420381c2084c5104133a13e40c47aa80e10466417c01e808d012a0244469907d009e08ec8588213095642b40998453089a429c854840100ba08ec1198091012a16743e995508267084c84f823b011a025404888d320fa013c119905f007a40c47aa80e1006e482c07fd03100ba3b5c0398141029e051c7fe90ad1f860664083834b203251fc02f90a70a6a42a43bf8203087210c201bd0311eaa0384119905f007a023404a809111a641f40e2804f047642c4109805d1dae429401b8f8b02663ff40d28197215e406425590ad01fe12cc0a38fc30696429c28182031042217465994c281ff115c22680fe8967038483e804f241512ae0a784590c225142099c213011a025404888d3047608cc82f907d038a00f48188f55214a00dc7c580e1216205041ad84ab215a531c42181330da614e480c819f215d12ae0a090a51eaa038411d90b1011a025404888d320fa08cc109805d09563f0c21081b68957417c01e804f00ba3b5c1a590a708a64824408884310b61b4cad39019030e09aa101cf55013a0384a7b403781c241f402790b101360ab4a72882b10ca501c101835b0cb61dfc7fe8037215a053c4064499857e42a2233c7b50fb644a44414333863a428a07fc4672155) (q (ReplayFast.packedGroup 6 0x3ddc03e802100fe0a1c50d86e701c7121434d8f9880870c5c02a8f77016e3dcc3948837115a208c419803b028201647cd80571f0e009c00389df1f46040c7c1813110224f1c7cc80430c7614c420a404380ae3e1c10b803701c63e3c02c8f9b004a01fc0f9925104c23ce41c780432b6a1f547cf413180b23e6c013844702a1040e18b80551eee02dc7b98729106e217c01d814100b23e6c02b8f8700fa01fc0038215038a0da40ef86ef24123ce431d8f9d088e56247cc40b7862e01547bb814101c63e3c02c8f9b00ae3e1c0138081066e3e0c08181311e7209b41b4833510ba111c4108f992a7602da098c10300ae3e1c0718f8f066e3e0c10a803d00aa3ddc0a080591f36009c0038b491f3a209c4c68f98822f212c0b44103971e039c0c2803701c63e3c1f4963881f73dfc0718f8f00ae3e1c02a8f7707ca0fac7cb8117006d038e02b80551eee1b4409980e3020603ec7b9410381c604cc02b80550da23e1c10c8f770286040c0c28f7f1ef20cfc51541039e7200e409980591f36009c0a48131089a111c7d18f99278e54b47c1863b020504c6071805700aa1b447c382191eee050c00394ca81c70d94012807f062e05547c181f101c60a3c14383f681c701fc18b802502aa3e0c0f8813300ae01543688f8704323ddc0a180591f36001c79c803902ce3dcc098831d10863e54142803701c623b451c84471f46566c7cc4167862e36f20aac13300aa3ddc0a1831f06363dcc7ca818b030e3dfc79c8b8f1ef20e54a8d8a2b274e20fc2de8a40826701547bb80591f3601f404085350a7615047cf8fa110d601547bb80591f3614ec7cf853500ae1b447c38219028601f40408133112216643df837682a34f1c7cc413380b23e6c7ce805700aa1b444a88f771f0e08640a186ef1efd046e6de8f728207015c7c3821500aa3ddc0a186d102063dcc6de83172986216c446837082070c7c07dccb70261010e235821301f6085c7c7803701ee010c7bb853b0a5a11ac07b8043276a3dda07dc44b1efe051c0a48039000e08649048811106e294442d80fb0a5e3e640818f83063e530c08d863b001a54f4a1a4103846a192c9ce93c7090a00cc9e2893281f7001c0a48f7f028e00e440888a914a2482441b9593102e2a244398f83001a0c5c24282350166098449181f91f3218ec20a40ed86421ca2063c5a50319028618e829f11dd02560688640812310ec0688880811b12b49c5405d908e20f446e884f0dc627ca01bc08d1f16025485584b9006e42b40508ffd011a3e2c0639019033e42bc29c90310c2202447aa80e100ba03ec85440c7811a3e2c04a90ab206202447aa80e1006e42b40508ffd0282041425c90a9166e534204ac037215a02847fe808d1f1640c402e80c72032243c04a8a90818f00dc85684552062186c0488f5501c202847fe808d1f1601740cf90af0a7202ba048c0c7006e42b481880a11ffa0504076883d109e02440468f8b01da210c45b81330972126485340ed81423ff4818891d145605547e140c781423ff401b90ad011a2a547c54091a15603a4a994037812240c4527903101423ff40a0808d1f1600dc4c5815b02ba3f0c84f80c7214a007441f883d1066213c5dc8f550266047485340c79f8602347c5819d0352406485784b9011a3e2c0508ffd206200dc76b90a90a8224746428845107e0c5c18e831f10ce2944851905f02a251e40fc81f113e241f424481c306ae08143bf864705d902460508ffd011a3e2c01b80912156262c0ad815d1f86427c063801d214a12e448e81a92152150485740c781423ff47e180fd213e40c441f883d1066213ca5190a3018e03847aa81330312406458e93b8818f02847fe86652061024681880a11ffa050407480c71f8602440508ffd018e3f0c07e903101d202347c58103033a42940e5909f02ba03b4857814100ba150485481b908be1082081c0ed215e02847fe80c71f8600ec81880e90282013402e90190cca1234a8d8853215214d422f8b95213e283c2a290b1231a41f2076c0a11ffa031c7e1903101d20504026808d1f1600dc02e819f03520d7c80c90a515ae199455994c52a360c5c42a909f06b614d41c493bb22be057483e90b1101e021c1de40c7a06203a40508ffd028202347c5805d1dae031c857819f0352406485281050396427c1a581b910a229445ad86ce818f02347c580c72032061c4dc40c782b640c40508ffd028201740638f551696523c29a84911102429a063c0a11ffa02347c59031006e03b452d880f08ca42a485385412a0a135451540a1811a3e2c8188037034a42bc0638fc302a6040c1cc898b2156184c0b380ed14b6203c222846508da42a485383fb091e209426f88570a0623040a688ab213e0cdc0504167811a3e2c0d290af032e40640638fc3020640c40a98037131642ac3098f5509260c0c5288de2820742b40b390ab08aa040c0468f8b034a42bc8188611018e3f0c02e80af0a6a51fa0b3c103011a3e2c0d290af206218440638fc302a6014c01b805d01e2025c222845d215214dc0574103811a3e2c0d290af206218440a780c71f86054c0cb901900a600dc06b80e9012e42ac22e84632152429c29b85a30a561b942ed40c7811a3e2c0d290af2062031c0818167215a18440dd4167a06200dc0ab83988207031c5a79030818f02347c581972032) (ReplayFast.packedGroup 6 0x41aa42ad80022ad2153c0010d450a96000891e853f00043de429d80025b72147c0011615011e000804685070004280426980021afa133c0012c51092e0008c0c848f0004566423380021f1210dc0011a25085e00088a4842b000437e4079800201e2101c001128507f6000898683f300041e241f1800225b209cc001061d0436000895e820700044b240b98002258204bc00112a50206000912480ff000448d407d8002146203dc00112310166000891080af0004483405580022402029c00111e9012600088f0808300048c74035800200d2013c001012d0096000852280431c7c14e40038e262fca000c001004e0f642f7962e8003009c001805300aa0a3c2f781f9035a058414180270bde58bc1e3805300aa06b40b0828f000213a401080030d9217144d18a3511f62802010c0270bde00941478a3f0082000c010962f02c20f6450681031355010601280030ba201042ec802102c205c4b178a3f07b228348c189aa80831744001805300aa010414781ad2c5e05841ec8282808317440fc40278d7617ec0fc402580b2015401380030fda014c012959f227e0a3c0d6962f02c20f6414185c304362b0a013c5e9004b44fc35d402180a60cb2001cbb30005007e84483572171000e56580030b9a2a4a001c00109d2000c02c80530bf21aea001cb1b0b922b2a000c025003e000455d87090bc6294a000c025003e0004588829f0271000601281f1003e1c242e88b3f00ae014c1e3828f07b229544dd8a230e361ea40b187fb07c2252c4a391a7112e1a7435e8021074e27ac013800100062f5200fc05300aa008400f804900f63fbc8058a590082490c42781b703762eac59e814f0c0e0f941f4900d167616b405c407b803e0124029802100b2015403d8c1517ba0f644d5893125cd01ee52c8a491781012600f870900a6008402b8027000206848168203202d000e1e382d5056240b412382148003009c029802100b2015c02a82a7006e0fa4000904d209e2d8481a84490432050c001400180a6008402c804914b205040db80c9109e000416881fd06ae482c86184492189009e029802100b2015c024805520163fe4804887501be112401b83e91fde3ffc59e821904ce032200fc0530042015c02a80270466007c80282ad1ff1009e01381f10e12014c010802500f6016402b807f138630542fd82a516362c1401b85bd0602545454980c31ec60ab47a9401f84661c4c029802100b201541478c152c72058400f83cf042e41042f989c1148d007e012807f004e01ec029805704660a9401b830107860fc402c8bdd182a0a3c010807d0102092c2f9859b0faa0f34241801f21de0434847424b80a6008402c805704960ab41e69095213214ec51f424b80b2014c82090ef21ea29645e542338e26009c029802100aa0a3c4ce963902c2266410bc3cb124a4014820824b042b050406441f18c0a1c22013c05900a62a0a012c233004a009cbab828f00a601641ff839108fa17141344027804a08cc013805900a624a41ff8a930722268c1e6828f1469009e1199756804b08cc3988059004e014c040802121e643bc22480251fb60b9c242848f083e43b2012c025062e08cc879805921de1124029802101be015480287310e5220dc46184e30b961382012c23321e60164877844900a6008406f8057211e015480287310092009403f8dbd1fb600ec09f82f709c21dac45f8217042a294401b906d2aa607c41438f6285ef0164877844900a6008406f873105ee23042e584e285ef015480288350b9a4f0a173c0df09c222f445f924314a24e2caa9901f030a3d8a119c05900a608cc2e884ce846708cc029805907fe11f449483dd0c0508ce1738731078e1c24494805300b2083433b83ff08fa08cc5618afd0b822a32119d36b0f3a1e0c4a488f30f8608cc53485c5154108ce4a488f325ea24d411942e79252016441883c700a608341ff86770d4e11f41738a730b8629a2173c5c50d190b5e2e682dc853f05ccb1c428f80a601541ea8aec8507290c5099183136109a65828a43079a26c210dc21b159508ce2f185e915ba2b4449485c514d908be1e1967c843728ec0b18a0683f3014c02a85ce83e717443c7874a83bf14543f287b5112907760c98b870329072e3ce944b0cd505a69e4819d0319059e4a0956a82ab2f9c31c8be282a300ac326838103c10526220930282671e54b5e4131875a2d5a08dd1bf18e2046c2f3966f18aa1734630411b84a61724630410386121ea42e940fb8446089c39b40e387660c2c59940b78b860b72001c04d01be000a021c107050604ea010c02101f63e52010cf7f074e00840218dbd0329010e01080431f0601fc01281f100ae3e1c0618287006e085c073811b00aa3ddc0a080591f36001c01d80b71f32111c90540b7804e020420f4043804201547bb814100b23e6c02b8f8700fa01fc01e821500863e6405b8dbd1ee6265c0768261106e1b9c3778f9c816f015c7c3802100aa3ddc79c826d132e046a021c0571f0e085402a8f77028201647cd8007088e010c79c8b8f04da1254499404380863dcc0108dbc8087015c7c380551eee01647cd807d00f601fc040899704c20ce4242869a804301647cd80571f0e01547bb807d00f601fc04080b71ee6010c5c780e714b200dc0108f83132e098437380e30671008602c8f9b00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4579417982fe06020bac4eb0e0a180413b89e12419023e2e1863b011e0b3c0c1932f181633fc63186f9082632e2047cc6303ce2e741d781d90fce1e4c0c18cb9011e05d433b81e882eb0c141d787b10b7e0dac6c180c11b2d023e63181e719720c145ce83af1b2a023c5e287b118160d941db83d307e1023e6ca8c6303ce2e7433b86790d0e36446cb87b32bce302c97e83b7242e4b540ba8179011d07a6237832b05aa08fc13941e78592060a0f2d6c71a75060e2e185c500b1038e12e8179074102260448bef0b922faa044cbeb0b865b0c5f6407f849e42f202cc059176634ea02cc0591a7201fc1558bf680b301641bf807f17ee0f64918405980b21cc462684f519ce23ac64f407f80b2022407186770de601fc69c8183189a0d2467381e51a66079c05c926283cf1e5c3d992f30df64934b1f9303070a549c0fb41e580b21bcc0c18c4d0692339c07186770112327c3d4830523ca25242dc80b901ca143c9b286348307022403f8d390f661494071407f80b2038c33b86871a6601fc3348b850f3626cc673407f81c601643438d330f3a1bcc33b80890e2631340f98333069219ac5c28ce7129209443f38887193e0c4c182836b06ba07ec03f93f72d2e1d84a93867280ff1c2c0f3807e81c7327c0718ce7048a0f340c1808900b21c4c3d4816323ca460c8ab8d3912960e9c1bf89050bc21bcc0f28b85174a07540f782d5166634cc3be859f05b6169c07240e38306022402c873107660c2c64f87a923ca252c4a489050bc22e141dc8d332bd6190c69c80e303aa079602c86f30f661ea41e791e5174a252c16c8f0b170a47642cb8d328307022402c8c4d193e1ea43e091e51a72252c4a489470f66241440585e10de655ac5c281e519ce165c05c84d91a66039493187f10a1e282431a40899a6a060c0448ce700b234d43d282a10e6219dc33c867f1a6634e43cb81e9189a1e3c64f830503fe0f3c8f286631292221c9b980b906c6498c29f924d0c6907ce1e78c9e83d334d402c86791a660224673871307722e1412082d9193e07fc1e791a523c9022602c86f31a6a1c4c1e6834900c231345c281e90cee19e404441e99a6a060e4fa8c9e80b30164b7d8d3680b3016469a81e91a6e082c2998d3b0e2e1e941da8b850e02498c3af818303e63132105cd3703d20b7402c8d3519ce08cc0728c531a761754105423399ce44fc69680591a6a34dc0f482dd18a634ec2eb820ba42a251c10580591a6a34dc6298d3b0e2e327c26b89f91709082e4058d37189a44e435e8b85078e5cc20f4cd390f060b7402c8d351a6e07a469d806d1a5a175c90a894710160ab41d383c30be22e120f4c5fd24c502263348d3280b334dc02c81e91a7602241058d390556327c0b18ce702e20f541db823327fa10fc19d42ab993e058cb468ce684af13cc94541e9a52a02260448d3b0f6e486a044c20b1a72313404482dd03d216fc0728257170a327c0b1916319cd095e89c893d11e6236464f4089841634e4626871d09e6587ca1f8b851a660ebc89c893d10fe022464f40599a6e082c69c82570f76016490d8d3a80b30b8467387bb00160c2c02c834c84af082c69c82ab1a76095c3af858e8557095c10587b70ffa0b742c981e90d7224ea12bc20b0556095c69d42ab9a7226cc2c742578f6e4b0c931420b84ae34ec10582571a764b041e391f91062549c5738d330d3e0aac67382df189a1be453394172bc60b2c5fb84db17090b7e41887b30d3e002c16f87d90a9a26248af8383101d0aae12b85331a75095e1878ce710624ac434f871d193e549c5738d330df21e2c2938651170a038c62683af0c6e2fdc17982ab04ad0c3e38e869f0a4e2e14418952715ce0e92170c163193d0a7e1d6824304e50a565b68163173503960728cad02fa0f0419c417d86b60394656856506720c3c0be839b1ae905f6187817d18021c6c0728cf3048a0a5465683390aca0dfc1e594651296469c14f837505c10c3e0728cf3052a32b419c856506fe0f2c5c8830f0cea35d444f894d28c905f60728cad067215941bf82eb254d039623c968d18022e44120870106be35dc1938d750e2a0b644d98c59075e44e449586f5127e19dc348868f1ae621b4482962b0e7203946569139126e449c49e88872d1a30043d1830506d647943168d7902fa0d82193cb9106be35dc1938377075e0e021bbd68d18020edc2f88937224e0ddc16a8cad23ca35e41eb83f286ef0ddc1c0c9b318b10ddeb468c0104820edc89c8273127a24dc0ea81d911e6449c6b88703195a4794b838d790cee0f5c992865286bf2e4427a89b30e0214cc1af8d7886eb07fc6b9435f98b21e3c1ea83b722a656f45c88cad18020ebc31b435b976635e219ccc590f1e33cc1d58bb31af21ea41e582952dda5bec6ba429586720f646568c010f520c243cd9183274a2e440b083a705290d563c7883886730e2c656856511d631641bf83390d0a2e441d68471138e1e2c37f8d7086730e2c2b28cad11d631641bf830907961ea4600871b0f3647949d28b9112960e9c8d3890509ae0fb46ba82d50c661bcc39b91bb0cee07fc2418d7286671e243ce875c865b0bfc101415182ae085a000c00102a10c3e000867a859300041644303800213ba17bc0010b190a6e000829a8533000414c42e7800216120c0c001030103ae00080ea8563) (ReplayFast.packedGroup 6 0x1f3c85c805102420c5c1bc4019a076056c00a80010c3a437c01190d700b6119407886070022400ca8d85350b3205040dc8855009a3bec8748457010e41ac0c086b709da00c400c812880b7119407886070022400ca8d85350b321efc0a0804d0f9607cc3e690e900d601440bf404b8046435c2328001002a187486f903b01e2056c00890030282013477d8185021204547b081dd00720c5c02d834f0b3242e402887bf00321f2c0f9942b21d245d422b90891026224c025401988ca056c2cc800b0022400c77d8461065e4eb483590db0892006202dc0010c3a437c0c28f61092640ec07886070a6a02ba011c001002a187486f903b0c0e123c22780112d26400a00ac02305ba2bd40ad80010022400c81d8141009a3bec00a90df01d2016c3b3876f0a921654440844508be11b486b90db21d21f6401f83fb091e0604835822125d22c0a02dc02305ba2bd477d805b21720b343e682e880b7005486f802302b60044801903b0282013402d85951102117c23690d721b643a401f848f044e01da02dd03b002a437c07480230022400c29a951b203a06147b08493015d008e81d861921be0056000815b08d218042ca4001a076439c30680112076016c00a8efb05ba0f8c12980850a6a008c89f9263090a5b8405780d701d2036c000822321bd000615287b5182e15ac0908517000201f2057c011200605040dc951b149a40740c28f60810b056c008900302821654440844508d2435ca8090de80b740ec078801502b6004480190e7028206e44278851107a294404285350a82436c02d94c5025a407400681850c4a3d84a7b872d21ad016e00a80850a6a439c00890030a82436c073903b028203c40dc8855009a02bca28815b0022400c0268efb00b6007c8748227010e42e48358181859a4faa073c15b007e435c3968624815f056c00f90e908a6115c86b872d21bd007e00890032a52463400f40858022400c81d814101e206e44288a51109e20f400a951b2916407400681851ec253dc52690d7090a59a4b058232802b188c008872321c640ec87380112006050412e805d21be0214515800d203a06147b0886901c2214452680af14a2121424a8459049e02cc86b90e929ce08f4135401180220054311818101ce0b720c0d03b002a1834873411988d228c2073c0e721c60046008947f15d60642078c0e90232437a073c01128fe03362968fd48087251489493ad28fa120a008c0cd21ae004486f801521ce40ec02190e30c2203a429a845104ee02ba008c04321c640ec0a7853504ee00548738611019a435c22889f32496214c00890db097222247ca40cd8022436c2ac855f002a439c81d804321c6184413b85351df6033424280e721be12740c98195021e0b7457a82e908cd039e0a780e9184a0f8c2c040cd8022549c86d4011a076010c871814f002a439c30882770a6a112c4f988d511ae22c452882bf0856435c1fc8011019a437c231841f2076121424e8bc91ec1033629a804321c6112c81d814f04ee0054873861113e62354458843108560fe415f90d711b6230c074818109c6137c34084852cc243a2021d03b002a439c021860d04ee0b741f182530b1640ec0c190df0502407418c8f9501e2068c06680e721460a8608183f0819b060c06690de8503060c86f903b032e3e5406d80cc830714d42a990db089240ec00a90e70306215c42784851162553ca8e90d707f259a213bc277002a189213bc0150c4640ec08c8607019b055c2a990db0a6a0334021c15720763bec0a681472172010c7ea411981ce038406d90a31ec23e542748118819b40ec00a90e70372213c42a924311ca176c2d1901d0332065c8698f95082e033422682a921d2025c851425d81d21154057422389723e5210ec65d1989071e06f81c683ef1214ac841d7897a4a7200ac1a50336407481d8f95002a075c7ea41d5898e3e5200ac01528fd014685c821f03aa41aa00ac0511faa1544871855b21b6112c81d814f0a6a07dc296857f24e2235400a953883ef154455c40518aba155c81d82511df6041c0fb82e900a107de77d803d20d60cbc8d0405182a642e42a890e30ab6436c22580512076053c29a85eb015e2c8494e90a3012e482c11390e8838f12d486f4119a7923bec01bc27f051a0bb200ec1192172053477d8317257200dc869801d107a213c5e0919101ae03a407380db1ec2437c8518f95050e029c16282bb086d00de150814d006e42241ab82191082214c5e080db033a3e5201bc2a128f20af413080368133071ca3c93bd232e09841508037813200da0ead0b91df6086411182272112428c0fb90e8803300f4232903b04a23bec026827703aa437c440815b0c0e16643df821d203a04241a7812921720c5c00c421d8282013401e86ed28a23d84109821d004e03cc85141d584ee437c81d8141009a00f412881d52a5243a4110817e83ab3f540ea825c84ef0754232903b04a218744408b951faa097685c92b927a2264a128c0e901b6437c25e8f94849f112c22890db0802435a03bc0e9089201da122c37b12de0d0a11fc485124508d62e18d4c846717142e680e4841708d4325958c83ef4f1c01882c081eb03d424e8401093612dc2578281015107ce3d987bb0b3107a6a6884d503d107beaaa859483d314ec21741e7847202020c1c0e91659060607494c082ff)) (q (ReplayFast.packedGroup 6 0xe401d800b1e8200f47de828712f20b543c685c3053e2b7c3af8a44801700e40058091062e010c7ad83db00ce3d2a048c0bd13ba00f401c800b1e9e00fc7b28043139a25e41d7800101221f7c2458252817b010c01c800b007a3d3c05e8285000211e4284400b8016062c00082dd0a1204342e18ade8017002c18b8043017a03cc01f81270c821efc06090c12092019e032806700d21a4a060c1e70fbe1f6423281ee8087010c16e83e306fe094a021c9dd008605640c58129000214241d7831312f1010e01c803d007e3d947a78e1506960cdc1d493eb0c82010c327810b0f6a2b4a021c535234219040218278817b01940338039007e02f44ee80c1044a3d947ad8f4b03820fdc1fa83c3076e214c04883c7139a25e4522924b1ed63dbc18397530821030601c803d044a3d3a05ec225007200f47a7833d07ed02be3a78b0e81573efc315925c81533d0418f8f4e813305c40c9408798e6332c1b58dd2810b1c14232846d094501f62e285cd02f901de0ad805308da0bf410b82ff101e0832010c7e3004101b600c83f480d74cb41d8405b8e0208da02bc243046d0066629801880a303f417140358ed2147a016c13f023900263bb800880530a944de402581821482011c6d11f1d006617f802500a200b41f8801903ba008c3ac81910b5e068483d402385fe0bec0ad963b00d600a200cc025005a0bfc17e8051006a008c36e82fb0016015c0ad888100a60cb400c880f00d62b9c27684610ade50acad681930b5e0ffa02bc77b0d4e15a2016c2ff05f60bcc011805700b64ac402886dd00da03149e481bf005a02ac6fe83fe80db364c24e91990e0a0f041db86dd0e4247fc20e8481080a0ada035c70505fa014c00c84652c9e2b0202dc20922da00ac2bd80c480af5b5402b8025031e0bfc17e803505c9015e02882ff05fa009401a802302b62204196801909da15bc0c3818b297a16dc931405185fe0bf401280350046011c1e082ff05fa009401a82f30fbe1d14ab797470d4e1ac43a082030e7a008c02383e704b21b7417d943700a2057c09a8057031e02a402d81a5241a092c360405b8362130412584d080af066c0cb847a80a3061c0c580bd009716d4931403580aa1acc3ef402585fa0bfc01a8057006a0bfc01283eb00460bec028804b00b62bec0c8405b8d620a4436e832a80a30e1c1bf86dd02520b34023404b87d6065201ac2ff09e20092011c6dd05fa0bec17f82f70f6a0a9401183eb004a0e1c14780350e861cfc141845d094e19bc8d08194806b1ed417f82fd054a008c1c3828f0ed20bcc01286a122da1ac459383e907d649dc17d82f7137e189c29a8291073a074c01a804b07fa0d6494e8dcf003a0e341e7808880971efc4cf8331219a40dc8679067210e43440a780e9007a08840279562806b159c219816d02de00d2011c2ff05fa0a943ef82030c0204dc8de401d803a0ebc1d58b68803f2dc41d78c38803b04c46184019812e085c3ef401586a6282a008c7b501a21f6a000c01921c6004480180010e4614ec86d81d50032438c0089003000214ec86d8723038e0052000c01921c600448018001028a3f5200ac019003a4a7400f8f950032438c008900300023f540118015094a436a00ac01d0032438c25a80148047007400c90e300023f5400890030ae615dc9da401f8032438c00e8015003a00640eb401da076007400890030002541c7ea401d8032438c00080cc8033004480180011faa03f409f8ef70032181c81d80f1003a464c0dc884f10a220f4419891d29321ca429a850b0f2a0c141b39459217221f4a948323044243a200ec019207603c43038011200600047ea80fd027e00ec02681b928a2213c00e883d21be247430e90e70a82563c86d858921ad007600c903b01e2181c008900300023f5409f844908ae436c87481b9109e20f448e94990a6a007a00cc01d0032437c008900300023f5481d80e901fa04fca85401d80023f5400e846500a1007600c90df0022400c0008fd5027e40ec0748023203a19f4427883d123a14d400e4023a07600047ea801921be03a4008900301fa04fc011853518d604ba011d03b0032437c074801120062e5459c8011200640ec0008fd521be03a485c8ab321a60d5c8448d59062e026495c4019803200040c84019803214d40008fd50022400c81d93b50096008c7b0849d00a314c486b40238022400c0008fd501fa008a025c06d0033006481d825108d200765ca90b90022400c0008fd501fa348c5e092b9003a213c41e949906ae4ef48444023a91620f44278bb88033439c00890030046436c2a08018804700047ea8011200640ec0ca860d0046541c06d8222804700047ea85312b06435a00cd0e700023f540089003207618349da81730b86366200ac60921cd00060008011200640ec00a90e300324074011860701e2546c29d90db096a18a2011d03b002a006480e80112006438c0a0861705ba14ac57a90d7004601745154023a1c6004480185350a76010c86d4019802a438c000903b0032185c0c28f6101c200448018141037205cc0cf885124c607dc7ca4019a07603c430380150002004480181410c5212f47ca81b9109e490c0c295131ec1005601190d708ca000400a861d21be40ec078860702b6004480181411df6012c80e951b037214d44298599111e1efc02d80192a52) (q (ReplayFast.packedGroup 6 0x17441f583e70e721cdc0f684d901aa19dc3ef856d0cf236cc6e48d5b0f56143c90184730a8604ac21482b903c6336a054c0150bf62ecc054810f8e2203562df8dcc81530fac3cb801101060b5439c873709b219dc3ef8bb3078626248af830101aa33f49bf8b4081072454024c80b17660e9c56385c90782318a023c1d9053d00a6205965a802b0f9c9a8810f0052005400c8592802b043c1f38083035e06240d980ef00520f0c02383eb02ca00543058469162601b404b847302de166c27685b104621efc01a96a5030e08c41098347153e012456280e11eda02a44d7410f957a011a041c029008e020c55e40a3a06a4144519905481070464305405ba136013c864905321363db40a68219007205ea024d0c909764192023c1f7008e00a41f583b707860f0402d80a3009204eca3f802f022656dc041810f18fa31145af8a0318f1043e604810f1a3a16cc324410f821e23ac5dd410f8e0223ac20980d5183d020e64b8b7119aa1e6c06a8be080b70f041e183b707d60f9c0d981af02ca058400a8c971872016c5b84047808e055c10183e70dd1011e023864080db03544f2404787d60f9c03683c313ca451c01483eb0146011c0af402987ce043c0418029012b04dc0d74029812a043c1f38083036203bc1f5864127c200a204ac095021f2af406883e70786043c305932702df03dc180815123a1043e06883e705fa043c0d7813702a256ec2bc410f83120834b6a92628107020c051c1970091020e1f582490c8101261f381b1021e0f0c1db8173010601240fb861e80930edc1f381b1021e05bc0b9818901060bcc17782f11012024c02488090126141c39784730d9a060c16986d904aa05dc20080a283072024049917d040e10f405140498e5e47cc267847b0092081c402408383360f9c0e881370306020c49c84690c161902041c19b026e060c1f381d100a608bc041828b07c216fc53b422f8336074449c418387d60f9c06881830fbd08962df83508373053c0dc839310a9088e1d687f684430f0400c8bd4843709642368034842f2e0408e811a841b11f48d841c189e210d20aac1d318a1051e2e480e58b7e0392057c0af028a051c0aa851a828f0704106857d079a051a106c4f90bba18e4672414582aa05146c841c1879218fc3d681470bb902be0448ced015e2e0c27c8c9d0ea234aa057cced011215f40a380af079e170c64a4147ade2252c8d382b3055e09040ff814682ab25540aa83ad028e0a542e181c082ab15f44aa815506122c640b193a516a505560a3879b02aa1ad2105c21910ed07f66e78163003907deb7d82028263006417e81f7026219040b4c2ff0e4217bc31085c7054104c60fb82ff00321c8439883e9040618a42f781fd1b36171c23f9561004e04f40ad8169031a133c4ca84d30b42298c0b79081080e1a5c123943702fa14f455f81b7109e214442a92431066230c271844f02620324a89800d1eb2100ca518f3e8407006432041f7803213cc32041f38e4e232a08ec6bd128e0eac910921f226d022e81a8f8f1eb62cf4555403b976636e40458d05007600041e0811b11d632fa01dc08b1a0a0eac1d6803b0235022e4d9808b176636e2045ccbf011611e45d1408b90f2046c38083af0c6e5a34607407f8bda368201dcba3023a07cc6b583bf04a600ec17a808b053201fa045c03b05ea094c6b583bf0c52022c03fc7f50b9a01fc31a408b87c22ecc6dc82f905d61e341f48103262e32fc3f784651a0a22bca3283091e0243b433089488077094c1f08d6b254e0df414c862901161664a94803b08ca2d546d8840f045e18d208ecba305f604740f9825305364a9a08ecba305f604720f9c5c91ad507c665d85c9195507be2e585bf1941078e8b6801483c31e3c3c58c4683bb1fac962878f188d02fe05f8d4283af170c02c41d5803254420e4c1d3039233aa0e9c5c900b1072602c85c32d8633a20e3c6af03c6568a0e0c16313f22eba0dacd6505ae355a0d2c29d05f624320c7c15b042d0576236815d004d060e55e92950f6a4d041fa888308ce2dcc0948097047222e441d82dd133e1fe4295852d1fad06064758d02822f205408b417d823602b45d9817c815b046c0c080ad186906062e191490bed05f66258c3d037a318a0b6c28b0b8609ea0a3d13f028d05668a4814796de170c5b64145852e37c209fc6f12e022d9209ac4dd0d121cd2098cf8d1f020c6c7c9412f8796572489a919a825b43242d1901a82431c4c2828734823b1c84b0e4115850e09d2086c0c30786064a034c027008601a2085c6770d0e19a4032407f9f961c3406181f100fe099a02dc24300b503c622a95a881cf16ac0ed40cd850e08c4a678275037e0b1c3a1849d0391031624f849701860c4418040ab84fe0a34143874508d626d4900918901550306180832b279102f60a38b372931011e0c38046815f0c544c083cf192502461cf808f176101a618681e080cf06d48e6400980121642032ccb12292330a021c37d06f6009a01dc66904364c82005c03b007a00e403480650016275c7a08fbd00862774048863b0c963fa40338485093a3f8c16e83db0f2a170c2728adf0e66030c4bc80b9053e2912048cb0700860b744d385c3074e14240868ade8087010c033c2d714e9010e021803b007a002c7de80391e82275c061849d04162cac057404385ba) (ReplayFast.packedGroup 6 0x12403789db1ab22f0433382a71f7a213c838815b107a534483a4049820a01340a683790142222c4478fbd107a214c094963b291606eca02895d20ea26842b980491f05012e00a814d05f60be417582f504c20f9c00083e90636087c0be87bf00aa0de4446888f10b6214c0ed9381232206dc0e180db01d21d5c84b8f5300463b0c04380c5162500de0008fef20562d840a1831b043e1d5c0be81c30f7e039a016c01507ce0fa40d191a1005a404c8158fb701a6132c0e19197205900b6000814d006e0c6c10f817d0f7e0de4446883310b6012c0ed81c30ead005e00a83e7000200b40d191a1002e00d401bd0151f0606ac7de402d87ce000400a8083006a3aac7f99015005a01e448b80e91e9e00dc8394035863600d461a40839fde404c8158143020a0c6c10f95170f7e05f203ccff316724052025c1db2702004ca518fc0802f3edc8098017205500d610f814d06e2223c42985c9037500b68158ff31f06200480a401587d240d41f38001006a3d6c00a804b033a06840cc8f8f21922cf47ff80db036e2144419805d218643247749035030a3f3c9e1802d01da183457a90c120ca03d4312405d81b606dc427883d0a820324006948a809700541f490352036012c7ff81a31f1e036c04f805d01924e2c5d4882b2486041ca3f88a7109e017c29a81bb2186181c15f843b218101761f4901b00963ffc0d18f8f206a2bdc863404b87d2406c81a8141009606a45518f8e80970fa481a812b203600541ec80351eb63ba486481ad00960174427883d145614d42a090c30972132426190c5098a184c0fb82752cda2b9202ec3e919ee40d2025d0c9206a05048638623105a184429c805c806b0fa481a80e101620f9c00083dd07aa0f6400a803500f206ec862884f10a2490c528804b04da41941188083011659b40fb89ec811709841f487310246022a041c1a314fe3e3a03cc3e907b20f9c000903501c200d40dd885114a2012c1369065046209841ea80f702620c0201ac3e9206a00d430690c8806b06a40d081a71f1e406c59e8aa2802b0fa481a83d907ce000400c80351eb6038404181bb036e04f40a78ba9167a431ca3f81990aaa069c063801500f24312041d0351eb60384427885124862944025826104da27944d490650462273ca898f8e8097529c059901b013606747c7403580320fa481a83d907aa0f9c000808f20ca00f40258213047208ac17a80350fbe13b48659085048a013c04187910b0e44f41a880911f9e0614a3f812d167a18740bf90c4812306ec428883306424654076901b03323ffa041c3e70002012c17a83d507d208e401a824509da1f7c00c80f30c0e14445898d890449012e1ec801901e609d413080550106012a02ac0550bde188a025c01907b209d413083e9011e419481a83e70376214442d804b062e18cc9c09084811f08c408a404b87d240d41ec83d507ce00041ee879101860a1c832804b1f9e0c848ca8c4517a631f48c18c3880970614025408387d21444303801907d23ba41ec8083010f0f9c1f487df015615c2041c0f31626030c8a4940a8093482c99483291e420a3413f83ee808f0f5400c83f2807703e42504015a192184c81a40118092011c1db803b0022005417982fb003217440418b5307820f3410b408380320bcc2e883a70f3604bc5f34049878200ec024804700220bcc17d8015074e1e74041808708ee08b2043c5bf0bf62d32041c7830ba217c449b912722b648842fd85bf144d01261018010808f0edc01d8011002a0e9c1e0860105e6022438d85d100321f743f9894710160bec32083250b9217c45bb403b876e0f0400882fb00322ecc00a83a7192200ec6958b830106312c2f8893d11e61804024857511b2327201dc0150c022ecc00882030032073c01d85c918c500ee00c859307ce43d417d8bb319220bcc4b5830707d6431c1f382d5053e088c18f81611fca062c5ae8124802300542fd8bb30076004402382530b7e374a041c3b71a3901261db8d06808f2ecc008803b008e00541e08641074e1e0c2f285fb0c0201246d185bb1ad9012649e88f30f0617ec3d085750b7e021c3e34047802a2ecc0548de48077004401d8641002a17ec502403b802a00441d383c10c021c4c2e886f32ad2094c08d83550075004600a83eb0092011c1e082d5074e004404185e50bf61e3407285fe8107174449b912723fa34343d481f080231bcc1d380d100221f7c3c086770bca472c1d1404780920edc00a85d107d60b541d383c30782020c64c81591876334489c8047126e019489386fb11f9020e3d4808316fe312438091390f1e24fca2f886d0d961c5c92d94110df63482041c12f11d62d92024cbb3002a0fac1d380491bca0edc30083c31b5a2eec1e08c7d1a3a0c1c16a8047158e376c49e86fb1bc204cc16e404987d6020c37d83c100920f0c5d9801505aa024404785fb0b7e3722047c0470bf6023c63940918bf60242023c78b008d01261e08bb301aa1bcc1f580830df60f9c16a83a707860edc9428b831896297c69295e703b201240ee81e120da41948158273122a24fc1e8814d0d9621b44518739026a03ec9f8827081ab2ecc1f580830df60b541e08deb0f160f0c1db8bc717a20a7c69440839766005404180a98b7e17ec6e840838de62ecc00a80830092234405486010bf6043c16a8bb3002a)))) (q (q (ReplayFast.packedGroup 6 0x1c6464d806119c9004e00a83e70002000c815831b000a0f741f483c705aa004c5b38b57006e1ea41c581fd007e00645b287130de619b45d2894b0cee469c1ec8b45237607ec0ff848316c5004e001902b07ce00041368f4b04c609bc00a831b1d2600141ee83c705aa0eb400983d507b2373c00e80890e3647944a591a7120a0acc06f904f0e7255fc62491ff037d004e1f38001075a000c81580150636087c01e800507aa272400983511a6205cc89f947f202628dc08b401387ce00041d680032056005418d85c31881000e00a83e70002004c18d80170006087c0a681b710a6223c1bc87bf07aa05f200bc003002600541f383e906860d041868757002e00b4222812700a5005e1f383e906860c343ab8003002a004c10f80010636053400283dd0036005c4d481b710a2214c42d800f111e0dc41bc87bf005a00d402a94c3009618ec34581992b6640945518fa280ab3d4c13a8239213a115c229909721261274a70404b8f7e0d5ca61863b0d1656cc808403593520c2c0ce81a303522b8409c803506ae530c3459010806b1efc84e868f02d900b60a681b710aa087c01e920b27a2013c00381a31ff1006e1f383e92e1d005e161800700060054009821f007a05341f383e90682482c222812700f5000e00d82c3002a0f9c0008013063600141ee83e907aa000c31981651b9e006405640038036068c161819d01c203a400a8013043e0f9c000831b000a00b4abf80031ede3d0c7a98f4506ae005a016c14d2016408401690968007006c00293c90586452405281a907aa03a406b801507ce0004009831b07ba0fa416a939b097255fcaaf84e9097e139c27586550ce201b40019681068601a43be88e28007373c00e83510f2204fc3d485d511be000c643401b81b600541f3800100260c6c00283e91306296471483d92afe3e8c0248f8700363ddc011899b279e3dcc4228185013a3de200dc0051c520f6402483e7033200d400d4049a99e08ac0e682c704e900d60a981908037069c7d081991ef200141ec957f07aa533c1f38001003606444a785a306a1006e00283e707d25a041a1942b06821334004813907ba0b5449c805f00ee56ac057401781ba4f3c422400f90b6294418d826d001e02ca009c01720ba00545d6814d000a0f9c00083e907aa004c7f98357003a0c5c1a0804906e206140ce888f171e538a009c015029a004a00bc3d507ce0af41f4863303f6005c00a814d000a00041ee83c705aa373c00e87a90036006401a81fd01121c6cb788241234900d61d7811a803708ac0fd82d502ca09d41808f831e9e03dc04d826520e6032c39591b4802f00141f3800107ba0fa400b838b006a08ac15e88f7041207f4017803f0032012c0b282751f7a2e3c40f801a807f2b3c08d4035a0ba00540a6800502b20d5c0098ff2802f001400a83e707d200d482e815906ae3fcc0a68199034640545518016806b0fa411583e7057a23dc0fd8015029a001400083dd078e0564104802f007e3ef4025805527fa067401a801680ab07d45ac404b80321b5201fc31d00d62d145b380fd020247943d482a2800b0f54002403581b600d200bc0011f060c6c1d888a110ba005c9c081c30eae3e1a01bc00120560c6c1d888a110ba005c9c081c30eae40b201ac185036e05ac00d40178636087c0ed40138332068c80a8aa31f05001617582f504c200541f3800107d2005c0028fef2056050c18d821f006a0dc4445888d107a216c0ed8013113500d65b088f7006d006e7c189091e9d001600d8015029a005c002819d000e0be417582f504c20f9c00083dd07d2068401f803d0636087c01a88f700aa008c09380db179e009a01ac01507ce00040258034807f05347f98f8320ee036c02e8bc120e2213c01f905d06ae0b4201fc10911ee083c333963b0fbe24e200dc017000a0674130801507ce00041f483410036012c7f98f8308123ef200dc14d00360c6c10f83711116223441e885b03b6004c9fd889b1f55006e7f98f831f7a036c05e40178332001617c82eb05ea09841f383e9002e0c5cb408343285623dc1a0877d024e009c00d813b0346069c0029013205640b47bf938110b2490caeb904f02a211742b0400587ba0bac00b801b0346001c1f483e72d020d04093813b0a6a069c1a182f505f2009c10d8445002a23dc5d6814d00f2482c01f803d000a41bc80a8f83011a116c838407994b2054449c401b85d6005c00a83e905ea0f9c47b8bad062e098400d8fef20562d840a1805480370bd417c801707ce0fa41a08127004e1114175801511ee2eb41a18777062e09840a68049007a015400d804f06ae0cd4994817b20163d0c06d828d04fe0bb4011401b802a098400b831707d20bd41f382eb11ee2eb40a6804900aa0be41a08127004e11147fc801b1ea609fc1a083431206049c0138269043601f40e48059037a08d202ac3711116223441e885b03b64e04009889b1ff101260a68bad1fe6405482e802d86ae0cfc06e401785d60bd4130801507ce00041f48017005a00dc0a6804b1d563fcc80a804d020a0d5c82e81cd0eae083c019802f0cb6012418e83671f7a04a4b1d8903012641d420f906f007e11440f4932902f641c48398f4f051a0eea024c3e707d21d5c017803305ea0bac10781cd020a0bec17c8015000205f448187bf00aa58fc212906f007e) (q (ReplayFast.packedGroup 6 0xbac1308015146e0fa40028983001a3d2c06c8f7e801b0a1c1308bc1109e003479c82d106ae004a006c85114a2213c41e80b3001a026c44d93bd004500160058003000e0a1c1758231002a0f9c000819d000a01bc00780e106523d140d493bd1ea60d5c06e8051107a3d04427818f083606ea007c003000e0a1c0028a8504fa0a2474982ed209d00160ce800b0006001c14382eb04c200541f4800f000a3d2c8098105294e495444d400f801e3d142a28013a77a3d4a007cbc110a22944427883d016652a4006889b06ae4ef480b400b8006001c1438261002a28dc7f78f4301c206dc4288a51016652a404d8feb033a3dda003c0150016003c7fc8219009e3fbc0038f4301c200e451b800304620f9c00081b702f62144222883307aa004c5558f7680273fbc0ce89cf03523fac80788031f56056c80686230c22049c3c8400f87b24ef4001400b87b2000c9de8015001e0864113806f00160f640038003213a3d4cabf909700263e1c5e0809b10a22944a9180b5047e424a009c015001e08641ec8227213a55fc84b80750016001c001823107d203bc18081a900b6184c0fb400f80160f640038015146e000c11883e70002003c4f289a90602273c06b80171782214c447801306e1005e51b8357277a3d4c5558f86801f002c02683d9000e005451b800304620f9c00082ff001e0d5c9de8f53007203845e0817b10a21114419802711de3f040ad909908aa116484b957f2139003e0058007002a28dc0078983002e27dc1b8401787ce0004009c3af02b1003e001801507ce00040ce800f06e20c5cadb93fd0039003e445888f107a214c04e91911e89002e1ec8007002a28dc001823107ce00041f48005001603bc0ce83012026041400783d51136007407f8844801f0864009904b2059002e0018015001608649de902c80173d2c01c89830016413c7bf809b009a000c00a83e7000201447db800f20aa005c224844f209a412420093c6802f00e440894cb14a20c5ca9189cd2091003e8278f4b1efe026c4c18039000600541f4867708ae283c8ce94cb104221ec18b95532a4601dcadb8485209226a44fe400b809a000c118801507ce00041f480f72afe0c0482a822700a23edc03b905110f611648ce400787b2005c001801507ce00041f4808f001e006c01493bd0046001c939802c800f036c00c800706ae425c5e0885110a620cc4778fc100ee18a484c861b0016094c1b680f0800f001c51b8ff92016086430c900b0e06295c803864b23dd00a6001808f001e006c00c8017002a0f9c00080291eee398406d802d287e08a47fc8219005621dc18b831d03d63eac03b89210c8100ae30c900a801f023c0d493c9001e13ac51481f68053000c0478017002a006c01480a7030a00acabf802d2abe1d8cb92402b946e296405e8bc117f63dca014c08f005600b452c8b39005202f403b8fac8053296459c9021011e1cc4014831720460ff40f58485037100b6abf80cc805738a44008e7680532964a1f8b390452405c1fe820a803700641f383e9250a2f7c63d80770056286c49081270c820ac44b84017802a28dc00183e91d263fbc00283d9011e003c00d8f7f002e06148098105113621144498029250a412c18b902d04320dc2014c0151136210c00183e90026545c43d864b2afe412405d904e802f000c047801507ce00041f4801680373a4c001801507ce00041f4808f001e01dc00bcfb7096203f41718013844e086482a902d0d2e08a2007c0f30462030405283d50a51001650c8b60800700541f3800107ba0fa400280031d2640ac18d821f002601c4039800f1e96005c7db801b1fde03f49fd8b6104560af410481cd041e012413a802b0e3a413c014844f2091006e1f380170332064200bc00307d20f9c1ee8015000a004c0388073001e3d2c07984451d26006c00b8b6104560af410481cd041e012454b827500561c74827815b005224b200bc3e7000a000400b83d50039005e00183e907ce0f7400a8005002601c4039800f1e9603cc2228343061a1d5c00d8b61002e049c11c80268037000c1f483e707ba0054002801300e201cc0078f4b01e6018c222800120560c6c01e947f02a6009c11c9055014611342a9904c801f40ac10f8001063609b4007888d06e20de43df80370716058c1b74013802a0f9c000800320560c6c1f4801306860c343ab902d00362d840cc81a3202600b47a5898304da5a8c1b4402d80260fa41f3942b00020054002800320560d041a1830d0eae006c5b081a707b2066480981a31efe00b42669055027251fc816830b07ba0b5401a82fd007e154c82694770cba0514676403f90f6188c55e8252806b03cc00983e907ce0014001834106860c343ab801b16c2069c1ec81a302a651fc13a81c1004d00b60a98239012e413c2a780df2bae20a4417800f118e3d2c271873104e9006e00183e707d2004c1a1830d0eae40b4027877d06825a0400a902b043e000418d803d000a0564093826d1e9603cc00b8239012e22e40f38027209e238c2368f7f20a2037c32f401780060f9c00083e9000a0d0c1858341205605641368f4b030a404c1348127061a1d5c816942b002a087c18d83dd078e4154266801706e20dcc51b887b0346069c00480770aa60f648298275209a51dc2d1821c802f0714445888d10c6216c102820107be) (ReplayFast.packedGroup 5 0xf5407183a100161b6437086eb0076064a004c63d000300040e4800911d6055400081c9001223ac0eb96c3189d00260008027039230cc0048ca303de0024651848702e60eac08e8211078e5cac5ed400980125b0c65040098f1e1fb400483c713a22f6cb12889d02c2088c0ac40098f1e0eac08e840d0bb21e743d28635194e00346524001801200040e98ca2800300241e081c90046001c9538001003a0eb4314801b00260564010800e8047000c1e081c9004614741d680008047016437980090006329c3c1879d13f627fc18b810b00461e640908ba5023e072a011c1c90fda274444e8bda8013002400181c902c60164b6182348013072402c85c90c820f2c011871300c200245c4402783920c1c4e94025aace0432005c0470015008e110800a800f001c0054021817e002a00ec29b0015006e4ac800a803307540054017a0b6002a00ac7210015004e3a7800a8023004427a83b7008d00460b884f50fce001c1ea83b7266e458407183a1032202641f686d90dc21bac01d829308dd003e11d815c801b161c181400b89ea002c0068bb304f5003627a800318de00340058d9519f623ac62f400987860dfc004400d996a002e2e4800a801300241fb400b80165b0c2c186828017170c8a48dbe800718c400187848013000c1f840078016001c00884fd2cd9001e006800b05f6006400180250c82001c156871f0bfa0fc4007800103f20892003c003001600640128641000e0fc417e82ff001e0102003c00b000655e40048019004a1904b70800d05f60bcc17f8013001e0fc408180071591004e17f82470086003e27d808512e1002600c800b004a5b84006870505f60bcc17e82ff000600c4019841908ea097c0298021055a003c0c88195002650f41be834100120852009c0190c820bec17982fd00060fc41c48971000e3c14163400f80820fc2006c00b05f6006400183b704b601fcb6489d502f20094adb876928e605d4156400b801a003c00183f10032190417f81a509e2003c17d897512e2182c03b93c900150036006800f0006004c2798168802700642c980190c82003c17f800307e225c427881a4801f004430381f6801b0b9c12b400b833e064a004c00301d60fc2003c96b000200741d786c6800b151c6764003800e00141f3819900060a1c0c94007800a000c1f383e90016055c0068009000e04ea006c005000608c400581510346154c5ee400b800a06641f3800b001a46840c8400d800a069c1ea83dd07ce0fa41a2947f268e24e2005c005034e06641ec83d500060f9c3bb87710efa0444a7d832f031a023c016814b0261001e01795b6800b002c0018007050e))) (q (ReplayFast.packedGroup 4 0x31f4009800908fa093460f85630c7a347200ad13f002d004e0088bb3002a31f45dd80091a3a004ca18889f02cd005e5d98ab680272ecc00a8d1d18fa2eec00980090de6267c15a8056802b2ecc00a801300121bcc3d4871300221e4400b878f11d62b1cb7c945f127a0f1c4cf85d100320524676850d26890066b75879703be55940b9806729f61b5c0d88095038e1964ad180cf0101005e5af89f918890056009815900222ecc61c878f0012335438989c5192e018411182b5133d004e5d98009002633540ac801f197630e43d3878f002a201cb76838b060e088c2ec83c7133e0584b958cc08027004c00b8b5f11d600445bd401780121c4c3d489f9002a0044622401597661c4c379878f075e5bb4a2f83c70022267cb9686488027004c3d98699008a53aa009cbb30026004468e4013976600246f087110c5e2eec63e83af060a36b437987970ac6090c60f8013142a1ab416e84430266226440c83970b4e1ffc6e14013976606d2007c50b05b9001e5d9800300ca003c6ed8c75000e23ac68a4007800e02e400b94f0801f2ecc0078ddb18ea1aa4b7c88eb075e34541cf82c9017253c2007cbb31bb600441e58d14801b47d4044400b8022267a000cbb3000206d400086c32d860792004c0150031000600480010fce05c41db89b308f2) (q (ReplayFast.packedGroup 3 0x8ca001c0030022452427b400393b22ecc0019149016e1e2c0028dc3000e11c45d340079766452400280b71b864cbc0128c10800b452427f40038c82000c003801308f2002400a8013000a0524005913f0786271416e96e711d60eacab58ccf19823bdc254400ba27e02dc6364005801200540028c39188a0c2433689490bfe319c61c8013016e31b43f2847d001e093499c81f318ed001600a8005030232ea002c013113a003c5d980150f4e1e3c0098009001607ccb7683ab001a001464b40159766004c1e18cd518fa1e3c00a8dad002e370c28784791a3a0eac77b8615113a22640059133183d005e5d987e519aa) (ReplayFast.packedGroup 0 0x12292051a000c003000a160c0004005ad86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35725 : (runProg 6 (evenMask 217) (s35725,get4 s35725 0) p35725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h80 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s35725 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),Z7254,(R u1 Z4 1)⟩,⟨Z938,(R Z4324 u91 91),Z938,Z938⟩,⟨(R u65 Z1689 65),(R Z5269 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5974,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R u68 Z163 68),Z3568,Z7580,(R u68 Z163 68)⟩,⟨Z1108,Z4496,Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z5404,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2673,(R Z6310 u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z395 1),Z3789,Z7806,(R u1 Z395 1)⟩,⟨Z1231,Z4646,Z1231,Z1231⟩,⟨Z2072,Z5551,Z2072,Z2072⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6597 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u79 Z639 79),Z4168,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1435,Z5112,Z1435,Z1435⟩,⟨Z2267,(R Z5771 u106 106),Z2267,Z2267⟩,⟨Z2946,Z6951,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,(R (R Z7387 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4354 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z5298,Z1761,Z1761⟩,⟨(R (R Z2502 u80 80) u110 110),Z6074,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z192 1),Z3601,Z7649,(R u1 Z192 1)⟩,⟨Z1129,(R Z4560 u106 106),Z1129,Z1129⟩,⟨Z1969,(R Z5446 u91 91),Z1969,Z1969⟩,⟨Z2698,Z6378,Z2698,Z2698⟩⟩,⟨⟨(R Z466 u14 14),Z3837,(R (R Z7852 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1305,Z4678,Z1305,Z1305⟩,⟨(R u46 Z2137 46),Z5573,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6672 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z747 79),Z4206,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1497,Z5158,Z1497,Z1497⟩,⟨(R u46 Z2297 46),Z5793,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z3002 57),(R (R Z7035 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3425,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4390,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1808 103),(R Z5330 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2581,Z6162,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z269 78),Z3691,(R (R Z7711 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1162,(R Z4579 u106 106),Z1162,Z1162⟩,⟨(R u103 Z2014 103),(R Z5481 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2721 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z4726,Z1335,Z1335⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨Z2898,(R (R Z6747 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4250,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5182,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u46 Z2353 46),Z5820,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3072,(R (R Z7106 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3495,Z7516,(R u4 Z146 4)⟩,⟨Z1076,Z4420,Z1076,Z1076⟩,⟨(R u68 Z1854 68),(R Z5379 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,(R (R Z6232 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z345 4),Z3739,Z7760,(R u4 Z345 4)⟩,⟨Z1198,Z4622,Z1198,Z1198⟩,⟨(R Z2053 u39 39),(R Z5503 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2745 117),Z6522,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,⟨Z1365,Z5082,Z1365,Z1365⟩,⟨Z2236,Z5701,Z2236,Z2236⟩,⟨(R u121 Z2930 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z892,Z4291,Z892,Z892⟩,⟨(R u79 Z1595 79),(R Z5215 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2428,Z5846,Z2428,Z2428⟩,⟨(R Z3104 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R (R Z7277 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R Z4333 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1706,(R Z5274 u106 106),Z1706,Z1706⟩,⟨(R u46 Z2455 46),Z5994,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u68 Z167 68),Z3577,(R (R Z7596 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1115,Z4501,Z1115,Z1115⟩,⟨(R u46 Z1929 46),Z5409,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2678,(R Z6326 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R (R Z7816 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z4652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5559,Z2083,Z2083⟩,⟨(R u117 Z2785 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4177,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1444 u91 91),Z5131,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2275,(R Z5776 u106 106),Z2275,Z2275⟩,⟨(R u57 Z2950 57),Z6976,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,(R Z7401 u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4365 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z6100 u64 64) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3633,(R (R Z7672 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1137,(R Z4565 u106 106),Z1137,Z1137⟩,⟨(R Z1974 u110 110),(R Z5453 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2704,(R (R Z6398 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R Z490 u106 106),Z3858,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,Z4684,Z1316,Z1316⟩,⟨(R u46 Z2143 46),Z5583,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u117 Z2845 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z751 79),Z4217,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1505,Z5166,Z1505,Z1505⟩,⟨Z2310,Z5798,Z2310,Z2310⟩,⟨(R u57 Z3012 57),Z7042,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨Z88,Z3441,(R (R (R Z7467 u64 64) u80 80) u128 128),Z88⟩,⟨(R u53 Z1041 53),Z4397,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1825 4),Z5336,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,(R Z6174 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3707,(R (R Z7731 u64 64) u128 128),(R (R Z303 u15 15) u39 39)⟩,⟨Z1176,(R Z4587 u106 106),Z1176,Z1176⟩,⟨(R u103 Z2022 103),(R Z5485 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2728 53),Z6466,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,Z5059,Z1339,Z1339⟩,⟨Z2216,Z5682,Z2216,Z2216⟩,⟨(R Z2907 u128 128),(R Z6787 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4259,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5191,Z1564,Z1564⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5827,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3076,Z7122,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3527,Z7525,(R u4 Z150 4)⟩,⟨Z1088,(R Z4476 u106 106),Z1088,Z1088⟩,⟨(R u68 Z1862 68),Z5387,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,Z6246,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z352 4),Z3756,(R (R Z7768 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),Z4628,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2058 103),Z5524,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2750 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4142,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1397,(R Z5088 u91 91),Z1397,Z1397⟩,⟨Z2240,(R Z5754 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2934 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z899,Z4298,Z899,Z899⟩,⟨(R u96 Z1637 96),(R Z5221 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2432 103),Z5856,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u62 (R u46 Z3178 46) 62),(R (R Z7172 u64 64) u128 128),(R u62 (R u46 Z3178 46) 62),(R u62 (R u46 Z3178 46) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R (R Z7292 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z4338 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1734,Z5285,Z1734,Z1734⟩,⟨Z2461,Z6022,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z171 68),Z3585,Z7609,(R u68 Z171 68)⟩,⟨Z1121,Z4510,Z1121,Z1121⟩,⟨Z1937,Z5416,Z1937,Z1937⟩,⟨Z2684,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R (R Z7826 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z4660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5563,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),Z6642,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4188,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1459,(R Z5149 u106 106),Z1459,Z1459⟩,⟨Z2287,(R Z5782 u106 106),Z2287,Z2287⟩,⟨(R u57 Z2954 57),Z6992,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4373,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1790 u39 39),(R Z5313 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3642,(R (R Z7687 u64 64) u128 128),Z228⟩,⟨Z1151,(R Z4569 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2005 103),(R (R Z5467 u91 91) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2709,Z6410,Z2709,Z2709⟩⟩,⟨⟨Z517,Z3862,Z517,Z517⟩,⟨Z1325,Z4696,Z1325,Z1325⟩,⟨(R u46 Z2154 46),(R Z5665 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2859,(R (R Z6710 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4224,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5171,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2342 u110 110),Z5804,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3026 121),(R Z7071 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z4404,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5356,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,Z6190,Z2607,Z2607⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3718,Z7739,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1180,Z4592,Z1180,Z1180⟩,⟨(R u103 Z2026 103),(R Z5490 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3914 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1344,Z5068,Z1344,Z1344⟩,⟨Z2222,Z5687,Z2222,Z2222⟩,⟨(R Z2911 u128 128),Z6809,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4273 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5200,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨Z3093,Z7131,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3536,(R (R Z7551 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1097,Z4482,Z1097,Z1097⟩,⟨(R u53 Z1879 53),Z5394,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,Z6270,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z367 68),Z3776,Z7782,(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),Z4633,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2062 103),(R Z5542 u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2754 53),Z6546,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4152 u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1415 u32 32),(R Z5095 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2245,(R Z5762 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2938 121),Z6893,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z911,Z4303,Z911,Z911⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5231,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u79 Z2437 79),Z5867,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3231,Z7202,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R (R Z7342 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4345 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1739,Z5292,Z1739,Z1739⟩,⟨(R u46 Z2469 46),(R Z6042 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z175,Z3593,(R (R Z7626 u64 64) u128 128),Z175⟩,⟨Z1125,(R Z4555 u106 106),Z1125,Z1125⟩,⟨Z1957,(R Z5427 u91 91),Z1957,Z1957⟩,⟨Z2694,Z6358,Z2694,Z2694⟩⟩,⟨⟨Z440,Z3829,(R (R Z7841 u64 64) u128 128),Z440⟩,⟨Z1294,Z4671,Z1294,Z1294⟩,⟨(R u121 Z2125 121),Z5568,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4196 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1473 u61 61),(R Z5153 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2292 u106 106),Z5789,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2976 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,(R Z7450 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4382 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R Z5320 u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6130,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3649,(R (R Z7696 u64 64) u128 128),(R u78 Z256 78)⟩,⟨Z1156,(R Z4574 u106 106),Z1156,Z1156⟩,⟨(R u103 Z2010 103),(R (R Z5472 u91 91) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2715,Z6426,Z2715,Z2715⟩⟩,⟨⟨(R u79 Z532 79),Z3874,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨Z2196,(R Z5669 u106 106),Z2196,Z2196⟩,⟨(R Z2883 u64 64),(R (R Z6730 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4238,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1531,Z5175,Z1531,Z1531⟩,⟨Z2347,Z5815,Z2347,Z2347⟩,⟨(R u121 Z3037 121),Z7087,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,Z7491,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z4410,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R Z5374 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z6214,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z7751,(R u4 Z335 4)⟩,⟨Z1186,Z4600,Z1186,Z1186⟩,⟨Z2030,(R Z5496 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6494,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3942,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1353,Z5074,Z1353,Z1353⟩,⟨Z2230,Z5695,Z2230,Z2230⟩,⟨(R u57 Z2922 57),Z6831,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z882,Z4278,Z882,Z882⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5207,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2413,Z5840,Z2413,Z2413⟩,⟨(R Z3100 u128 128),Z7140,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3548,(R (R Z7566 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1101,Z4488,Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z5399,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,(R Z6294 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z384 u80 80),Z3783,(R (R Z7796 u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R u96 Z1222 96),Z4637,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,(R Z5546 u106 106),Z2067,Z2067⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6566 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z633 78),Z4161,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1420 u32 32),Z5107,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,(R Z5767 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2942 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z916,(R Z4314 u91 91),Z916,Z916⟩,⟨Z1659,Z5250,Z1659,Z1659⟩,⟨(R u103 Z2441 103),Z5962,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u128 128),(R (R Z7256 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4329 u91 91) u106 106),Z940,Z940⟩,⟨(R u65 Z1692 65),(R Z5270 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2446 79),Z5978,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u68 Z164 68),Z3570,Z7586,(R u68 Z164 68)⟩,⟨Z1110,Z4497,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z5405,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2674,(R Z6317 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z396 1),Z3795,(R (R Z7807 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1235,Z4647,Z1235,Z1235⟩,⟨Z2073,Z5552,Z2073,Z2073⟩,⟨(R u117 Z2780 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4170,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1436,Z5114,Z1436,Z1436⟩,⟨Z2268,(R Z5773 u106 106),Z2268,Z2268⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z6958 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R (R Z7391 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4356 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z5300,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6078,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3606,(R (R Z7651 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1131,(R Z4562 u106 106),Z1131,Z1131⟩,⟨(R Z1971 u110 110),(R Z5447 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2700,Z6382,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z467 78),Z3839,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1310,Z4680,Z1310,Z1310⟩,⟨Z2138,Z5574,Z2138,Z2138⟩,⟨(R u117 Z2836 117),Z6678,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z748 79),Z4208,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1498,Z5162,Z1498,Z1498⟩,⟨(R u46 Z2299 46),Z5795,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3003 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3427,(R Z7461 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4392,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5332,Z1815,Z1815⟩,⟨Z2582,(R (R Z6166 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u78 Z274 78),Z3692,(R (R Z7717 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1163,(R Z4580 u106 106),Z1163,Z1163⟩,⟨(R u103 Z2016 103),(R Z5482 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2722 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z4728,Z1336,Z1336⟩,⟨Z2210,Z5679,Z2210,Z2210⟩,⟨Z2901,(R (R Z6763 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z811,Z4252,Z811,Z811⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5186,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5822,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R Z3073 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3498,Z7519,(R u4 Z147 4)⟩,⟨Z1081,(R Z4473 u106 106),Z1081,Z1081⟩,⟨(R u68 Z1857 68),(R Z5381 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R Z6234 u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3746,(R (R Z7762 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z4624,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2055 u39 39),(R Z5505 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2747 117),Z6526,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨Z1367,Z5083,Z1367,Z1367⟩,⟨Z2237,Z5702,Z2237,Z2237⟩,⟨(R u121 Z2931 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z4292,Z894,Z894⟩,⟨(R u79 Z1599 79),(R Z5217 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u103 Z2429 103),Z5847,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R (R Z7282 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z966,(R Z4334 u91 91),Z966,Z966⟩,⟨Z1712,(R Z5276 u106 106),Z1712,Z1712⟩,⟨(R u46 Z2456 46),Z6002,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u68 Z168 68),Z3581,Z7597,(R u68 Z168 68)⟩,⟨Z1116,Z4502,Z1116,Z1116⟩,⟨Z1931,Z5411,Z1931,Z1931⟩,⟨Z2680,(R Z6337 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),Z3805,(R (R Z7817 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z4653,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z5560,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2786 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4178,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1447,Z5132,Z1447,Z1447⟩,⟨Z2276,(R Z5778 u106 106),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z6981 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4366 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1787 u39 39),Z5307,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2507,Z6102,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3635,(R (R Z7677 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1138,(R Z4566 u106 106),Z1138,Z1138⟩,⟨(R Z1975 u110 110),(R (R Z5464 u91 91) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2705,(R (R Z6400 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,⟨Z1317,Z4690,Z1317,Z1317⟩,⟨(R u46 Z2147 46),Z5585,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6688 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4220,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u62 Z1507 62),Z5167,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2313,Z5799,Z2313,Z2313⟩,⟨(R u57 Z3013 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3445,(R Z7468 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),Z5339,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,Z6178,Z2602,Z2602⟩⟩,⟨⟨(R Z304 u39 39),Z3710,(R (R Z7732 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1177,(R Z4588 u106 106),Z1177,Z1177⟩,⟨(R u103 Z2023 103),(R Z5487 u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2729 53),Z6470,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R Z5063 u106 106),Z1340,Z1340⟩,⟨Z2219,Z5683,Z2219,Z2219⟩,⟨Z2908,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z845 65),Z4265,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,Z5194,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5828,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3086,Z7123,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3530,(R (R Z7530 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1090,Z4477,Z1090,Z1090⟩,⟨(R u68 Z1863 68),Z5389,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,Z6254,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z353 4),Z3757,Z7771,(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z4629,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2059 103),Z5525,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2751 117),Z6533,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4149 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1398,(R Z5090 u91 91),Z1398,Z1398⟩,⟨Z2241,(R Z5758 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2935 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z901,Z4300,Z901,Z901⟩,⟨(R u96 Z1643 96),(R Z5225 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2434 79),Z5859,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7187 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u1 Z15 1)⟩,⟨Z970,(R Z4340 u91 91),Z970,Z970⟩,⟨Z1735,Z5288,Z1735,Z1735⟩,⟨Z2463,(R (R Z6026 u64 64) u128 128),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z172 68),Z3586,(R (R Z7611 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1122,Z4512,Z1122,Z1122⟩,⟨(R u46 Z1939 46),(R (R Z5421 u91 91) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2690,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z428 65),Z3826,(R (R Z7831 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z4662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5565,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),Z6646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4190,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1469 u61 61),(R Z5150 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2289 u106 106),(R Z5783 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),Z6993,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R Z7434 u80 80),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4374,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,(R Z5315 u91 91),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3644,Z7689,(R Z249 u14 14)⟩,⟨Z1153,(R Z4570 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2007 103),(R (R Z5468 u91 91) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2710,Z6414,Z2710,Z2710⟩⟩,⟨⟨(R Z518 u15 15),Z3866,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1326,Z4698,Z1326,Z1326⟩,⟨Z2160,(R Z5666 u106 106),Z2160,Z2160⟩,⟨Z2878,(R (R Z6712 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4230,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1527 96),Z5172,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2344 u110 110),Z5806,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3027 121),(R Z7072 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4406,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z5358,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,Z6194,Z2608,Z2608⟩⟩,⟨⟨(R u79 Z321 79),Z3719,(R (R Z7740 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1181,Z4593,Z1181,Z1181⟩,⟨(R u103 Z2027 103),(R Z5491 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2738 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3915 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1346,Z5070,Z1346,Z1346⟩,⟨Z2224,Z5689,Z2224,Z2224⟩,⟨(R u57 Z2914 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z859,(R Z4274 u106 106),Z859,Z859⟩,⟨(R u96 Z1581 96),Z5201,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z5836,Z2402,Z2402⟩,⟨Z3094,Z7134,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3539,(R (R Z7556 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1098,Z4484,Z1098,Z1098⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5396,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2663,Z6282,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z372 68),Z3778,(R (R Z7786 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),Z4634,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2064 103),(R Z5543 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6550,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4157,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1416 u32 32),(R Z5101 u91 91),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2247,(R Z5763 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2939 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z913,Z4309,Z913,Z913⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5232,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u103 Z2438 103),Z5870,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R Z7352 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4346 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z5294,Z1744,Z1744⟩,⟨Z2472,Z6050,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z176 1),Z3594,(R (R Z7631 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1126,(R Z4556 u106 106),Z1126,Z1126⟩,⟨Z1962,(R Z5428 u91 91),Z1962,Z1962⟩,⟨Z2695,Z6362,Z2695,Z2695⟩⟩,⟨⟨(R Z461 u14 14),Z3830,(R (R Z7842 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1299,Z4672,Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z5569,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6662,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z744 79),Z4198,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1476,(R Z5154 u106 106),Z1476,Z1476⟩,⟨Z2293,Z5790,Z2293,Z2293⟩,⟨(R u121 Z2981 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3420,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4384 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1802 103),(R Z5323 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2560,Z6142,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z262 78),Z3651,(R (R Z7704 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1158,(R Z4576 u106 106),Z1158,Z1158⟩,⟨(R u103 Z2011 103),(R Z5474 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2716,Z6430,Z2716,Z2716⟩⟩,⟨⟨(R Z543 u91 91),Z3875,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1330,Z4717,Z1330,Z1330⟩,⟨Z2198,(R Z5671 u106 106),Z2198,Z2198⟩,⟨(R Z2885 u64 64),Z6734,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4240,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1532 78),Z5177,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2349 46),Z5817,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3039 121),Z7089,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3489,Z7492,(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),Z4417,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R Z5375 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6222,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R (R Z7753 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1189,Z4605,Z1189,Z1189⟩,⟨Z2044,(R Z5498 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2742 117),Z6501,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3950,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,(R Z5078 u106 106),Z1358,Z1358⟩,⟨Z2233,Z5697,Z2233,Z2233⟩,⟨(R u57 Z2927 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z885,Z4282,Z885,Z885⟩,⟨(R u96 Z1588 96),(R Z5210 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5842,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R Z3101 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,Z7569,(R u68 Z160 68)⟩,⟨Z1102,Z4490,Z1102,Z1102⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5400,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2668,(R Z6298 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z387,Z3784,Z7797,Z387⟩,⟨(R u96 Z1223 96),Z4638,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,(R Z5547 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2759 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4162,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1431 96),Z5108,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2256,(R Z5768 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2943 121),(R Z6934 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z917,(R Z4321 u91 91),Z917,Z917⟩,⟨(R u1 Z1663 1),Z5251,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5966,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R Z3237 u61 61),Z7229,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3263,(R (R Z7264 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z941,(R (R Z4330 u91 91) u106 106),Z941,Z941⟩,⟨(R u65 Z1694 65),(R Z5271 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5982,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨(R u68 Z165 68),Z3574,(R (R Z7587 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1113,Z4498,Z1113,Z1113⟩,⟨Z1924,Z5407,Z1924,Z1924⟩,⟨Z2675,(R Z6318 u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R (R Z7811 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z4648,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5556,Z2076,Z2076⟩,⟨(R u117 Z2782 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4172,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1438 96),(R Z5128 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2273,(R Z5774 u106 106),Z2273,Z2273⟩,⟨(R u57 Z2948 57),Z6964,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,(R (R Z7397 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4357 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),Z5302,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6094,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3613,(R (R Z7659 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1134,(R Z4563 u106 106),Z1134,Z1134⟩,⟨(R Z1972 u110 110),(R Z5449 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2701,Z6390,Z2701,Z2701⟩⟩,⟨⟨(R u78 Z472 78),Z3841,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1311,Z4682,Z1311,Z1311⟩,⟨Z2140,Z5576,Z2140,Z2140⟩,⟨(R u117 Z2843 117),Z6682,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4213 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1499,Z5164,Z1499,Z1499⟩,⟨(R u46 Z2302 46),Z5796,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z3010 57),(R Z7038 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3428,(R Z7462 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z4393,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z5333,Z1818,Z1818⟩,⟨Z2585,(R (R Z6168 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z277,Z3694,(R (R Z7722 u64 64) u128 128),Z277⟩,⟨Z1165,(R Z4585 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2018 103),(R Z5483 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,Z5057,Z1337,Z1337⟩,⟨Z2212,Z5680,Z2212,Z2212⟩,⟨Z2904,(R (R Z6778 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z814 1),(R Z4254 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),Z5187,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5823,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z3074 u64 64),Z7118,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3501,(R (R Z7521 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1084,(R Z4474 u106 106),Z1084,Z1084⟩,⟨(R u68 Z1859 68),Z5382,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z6238,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z347 4),Z3750,Z7766,(R u4 Z347 4)⟩,⟨(R Z1206 u32 32),Z4625,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2056,(R Z5507 u91 91),Z2056,Z2056⟩,⟨(R u117 Z2748 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z619,(R Z4130 u91 91),Z619,Z619⟩,⟨Z1394,Z5084,Z1394,Z1394⟩,⟨Z2238,Z5704,Z2238,Z2238⟩,⟨(R u121 Z2932 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z895,Z4294,Z895,Z895⟩,⟨(R u96 Z1633 96),(R Z5218 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2430,Z5849,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R (R Z7286 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z4336 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1726,Z5278,Z1726,Z1726⟩,⟨(R u46 Z2458 46),Z6006,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u68 Z169 68),Z3582,Z7603,(R u68 Z169 68)⟩,⟨Z1118,Z4504,Z1118,Z1118⟩,⟨(R u46 Z1933 46),Z5412,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2681,(R Z6342 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z422 65),Z3806,Z7821,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z4656,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z5561,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z6630,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4185,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1450,Z5135,Z1450,Z1450⟩,⟨Z2278,(R Z5779 u106 106),Z2278,Z2278⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6984,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4367 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1788 u39 39),Z5309,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,(R (R Z7681 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1146,(R Z4567 u106 106),Z1146,Z1146⟩,⟨(R Z1976 u110 110),(R (R Z5465 u91 91) u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2706,Z6402,Z2706,Z2706⟩⟩,⟨⟨(R Z514 u15 15),Z3860,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1319,Z4692,Z1319,Z1319⟩,⟨(R u46 Z2149 46),(R Z5663 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2847 117),Z6702,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4221,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u62 Z1509 62),Z5168,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2321 u61 61),Z5801,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3014 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3446,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z4400,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R Z5353 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2605,Z6182,Z2605,Z2605⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3713,Z7735,(R (R Z306 u15 15) u39 39)⟩,⟨Z1178,Z4589,Z1178,Z1178⟩,⟨(R u103 Z2024 103),(R Z5488 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2732 53),Z6473,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1342,Z5065,Z1342,Z1342⟩,⟨Z2220,Z5684,Z2220,Z2220⟩,⟨(R Z2909 u128 128),Z6796,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,Z5196,Z1568,Z1568⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5831,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3088,Z7125,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R (R Z7538 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1093,Z4480,Z1093,Z1093⟩,⟨(R u68 Z1864 68),Z5390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,Z6258,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z361 68),Z3763,(R (R Z7775 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1212,Z4631,Z1212,Z1212⟩,⟨(R u103 Z2060 103),Z5527,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2752 117),Z6534,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4150 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1403,(R (R Z5092 u91 91) u106 106),Z1403,Z1403⟩,⟨Z2242,(R Z5760 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2936 121),(R (R Z6882 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z905,Z4301,Z905,Z905⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5227,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u103 Z2435 103),Z5861,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3211,(R Z7191 u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R (R Z7319 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4342 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1736,Z5289,Z1736,Z1736⟩,⟨(R u46 Z2465 46),(R (R Z6028 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3589,(R (R Z7617 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1123,(R Z4553 u106 106),Z1123,Z1123⟩,⟨(R u46 Z1942 46),(R Z5423 u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2692,Z6350,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z431 65),Z3827,(R (R Z7832 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),Z4664,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2121 121),Z5566,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2810 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4192,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1471 u61 61),(R Z5151 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2290 u106 106),(R Z5785 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4376,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1796 103),(R (R Z5317 u91 91) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3645,Z7691,(R Z250 u14 14)⟩,⟨Z1154,(R Z4572 u106 106),Z1154,Z1154⟩,⟨(R u103 Z2008 103),(R (R Z5469 u91 91) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2713,Z6418,Z2713,Z2713⟩⟩,⟨⟨(R u79 Z520 79),Z3868,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1327,Z4700,Z1327,Z1327⟩,⟨Z2189,(R Z5667 u106 106),Z2189,Z2189⟩,⟨(R Z2880 u64 64),(R Z6716 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4232,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1528 96),Z5173,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2345 u110 110),Z5811,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z3028 121),(R Z7074 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4408,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5360,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,Z6206,Z2609,Z2609⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3725,Z7745,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1182,Z4597,Z1182,Z1182⟩,⟨(R u103 Z2028 103),(R Z5493 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2739 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3926,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨Z2225,Z5690,Z2225,Z2225⟩,⟨(R u57 Z2918 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z864,(R Z4275 u106 106),Z864,Z864⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5202,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨Z3098,(R (R Z7136 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R (R Z7560 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1099,Z4485,Z1099,Z1099⟩,⟨(R u117 Z1903 117),Z5397,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z6286,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),Z3780,(R (R Z7790 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),Z4635,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2065 103),(R Z5544 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2756 53),Z6562,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4158,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1418,Z5103,Z1418,Z1418⟩,⟨Z2248,(R Z5764 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2940 121),Z6910,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z914,Z4310,Z914,Z914⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5234,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2439,Z5954,Z2439,Z2439⟩,⟨(R (R Z3233 u61 61) u64 64),Z7216,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R (R Z7361 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4350 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z5295,Z1750,Z1750⟩,⟨Z2485,Z6054,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z180 1),Z3595,(R (R Z7632 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1127,(R Z4557 u106 106),Z1127,Z1127⟩,⟨Z1963,(R Z5430 u91 91),Z1963,Z1963⟩,⟨Z2696,Z6366,Z2696,Z2696⟩⟩,⟨⟨(R Z462 u14 14),Z3833,(R (R Z7847 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1300,Z4674,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5571,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2833 117),Z6666,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z745 79),Z4200,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1495,(R Z5156 u106 106),Z1495,Z1495⟩,⟨(R Z2294 u106 106),Z5791,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3422,(R Z7455 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,Z4386,Z1018,Z1018⟩,⟨(R u103 Z1803 103),(R Z5326 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2576,Z6146,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3689,Z7707,(R u78 Z263 78)⟩,⟨Z1160,(R Z4577 u106 106),Z1160,Z1160⟩,⟨(R u103 Z2012 103),(R Z5476 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2717,Z6438,Z2717,Z2717⟩⟩,⟨⟨Z546,Z3876,Z546,Z546⟩,⟨Z1331,Z4718,Z1331,Z1331⟩,⟨Z2200,Z5672,Z2200,Z2200⟩,⟨Z2892,Z6738,Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4241,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1534 78),Z5179,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u46 Z2350 46),Z5818,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3050 u91 91),(R (R Z7094 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3491,(R (R Z7500 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z4418,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R Z5376 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,Z6226,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z340 4),Z3732,Z7756,(R u4 Z340 4)⟩,⟨Z1192,Z4608,Z1192,Z1192⟩,⟨Z2047,(R Z5500 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2743 117),Z6506,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3958,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,Z5080,Z1363,Z1363⟩,⟨Z2234,Z5698,Z2234,Z2234⟩,⟨(R u57 Z2928 57),Z6839,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z887,Z4285,Z887,Z887⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5212 u91 91) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2424 u15 15),Z5843,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3102,Z7145,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,(R (R Z7577 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1103,Z4492,Z1103,Z1103⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5402,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2669,(R Z6302 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z3786,Z7801,(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),Z4640,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,(R Z5548 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2760 53),Z6578,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4164,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1432 96),Z5109,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,(R Z5769 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2944 121),(R Z6940 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z922,(R Z4322 u91 91),Z922,Z922⟩,⟨(R u1 Z1666 1),Z5254,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u79 Z2443 79),(R Z5969 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3258 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R (R Z7271 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z956,(R (R Z4332 u91 91) u106 106),Z956,Z956⟩,⟨(R u65 Z1698 65),(R Z5273 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5990,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z166 68),Z3575,Z7588,(R u68 Z166 68)⟩,⟨Z1114,Z4500,Z1114,Z1114⟩,⟨(R u46 Z1926 46),Z5408,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2677,(R Z6322 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3801,Z7815,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z4649,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,Z5558,Z2082,Z2082⟩,⟨(R u117 Z2783 117),Z6602,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4174,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1439 96),Z5130,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,(R Z5775 u106 106),Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R Z7400 u80 80),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4358 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z5303,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R (R Z7666 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1135,(R Z4564 u106 106),Z1135,Z1135⟩,⟨Z1973,(R Z5451 u91 91),Z1973,Z1973⟩,⟨Z2703,Z6394,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z478 78),Z3854,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1313,Z4683,Z1313,Z1313⟩,⟨(R u46 Z2141 46),Z5581,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6685 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4214 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1500,Z5165,Z1500,Z1500⟩,⟨(R u46 Z2304 46),Z5797,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3011 57),Z7040,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3430,(R Z7463 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),Z4396,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1822 4),Z5334,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,Z6170,Z2599,Z2599⟩⟩,⟨⟨Z281,Z3696,(R (R Z7726 u64 64) u128 128),Z281⟩,⟨Z1172,(R Z4586 u106 106),Z1172,Z1172⟩,⟨(R u103 Z2021 103),(R Z5484 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2726 53),Z6454,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3882,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R Z5058 u91 91),Z1338,Z1338⟩,⟨Z2213,Z5681,Z2213,Z2213⟩,⟨(R Z2906 u128 128),(R Z6785 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨(R u46 Z2359 46),Z5825,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3075 u64 64),Z7120,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3505,Z7522,(R u4 Z149 4)⟩,⟨Z1087,(R Z4475 u106 106),Z1087,Z1087⟩,⟨(R u68 Z1860 68),Z5383,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,Z6242,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z351 4),Z3753,(R (R Z7767 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),Z4626,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2057 103),(R Z5522 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2749 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4134,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1396,Z5087,Z1396,Z1396⟩,⟨Z2239,Z5706,Z2239,Z2239⟩,⟨(R u121 Z2933 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z897,Z4296,Z897,Z897⟩,⟨(R u96 Z1634 96),(R Z5219 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u79 Z2431 79),Z5851,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7171 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R (R Z7291 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z4337 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1729,Z5282,Z1729,Z1729⟩,⟨Z2459,Z6018,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z170 68),Z3583,(R (R Z7604 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1119,Z4509,Z1119,Z1119⟩,⟨(R u46 Z1935 46),Z5414,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2683,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R (R Z7822 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z4657,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z5562,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4186,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1455,(R Z5148 u106 106),Z1455,Z1455⟩,⟨Z2285,(R Z5780 u106 106),Z2285,Z2285⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6991 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R Z7428 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4368 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z5311,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6110 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3641,(R (R Z7686 u64 64) u128 128),Z225⟩,⟨Z1150,(R Z4568 u106 106),Z1150,Z1150⟩,⟨(R u103 Z2004 103),(R (R Z5466 u91 91) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2707,Z6406,Z2707,Z2707⟩⟩,⟨⟨(R Z515 u15 15),Z3861,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1322,Z4694,Z1322,Z1322⟩,⟨Z2151,(R Z5664 u106 106),Z2151,Z2151⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6708 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4222,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u62 Z1518 62),Z5169,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2334,Z5802,Z2334,Z2334⟩,⟨(R u57 Z3015 57),(R Z7068 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z4402,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z5355,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,Z6186,Z2606,Z2606⟩⟩,⟨⟨(R u79 Z315 79),Z3716,Z7736,(R u79 Z315 79)⟩,⟨Z1179,Z4590,Z1179,Z1179⟩,⟨(R u103 Z2025 103),(R Z5489 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6482,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),Z3906,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1343,Z5066,Z1343,Z1343⟩,⟨Z2221,Z5686,Z2221,Z2221⟩,⟨(R Z2910 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4267,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1571,(R Z5198 u106 106),Z1571,Z1571⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5832,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3092,(R (R Z7127 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,(R (R Z7545 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1094,Z4481,Z1094,Z1094⟩,⟨Z1871,Z5393,Z1871,Z1871⟩,⟨Z2661,Z6266,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3775,(R (R Z7781 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),Z4632,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2061 103),Z5531,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2753,Z6542,Z2753,Z2753⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4151 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1404,(R Z5094 u91 91),Z1404,Z1404⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2937 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z908,Z4302,Z908,Z908⟩,⟨(R (R u96 Z1654 96) u128 128),Z5228,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z5865,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3230,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R (R Z7331 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4344 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1738,Z5291,Z1738,Z1738⟩,⟨(R u46 Z2467 46),Z6030,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3591,(R (R Z7622 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1124,(R Z4554 u106 106),Z1124,Z1124⟩,⟨Z1954,(R Z5424 u91 91),Z1954,Z1954⟩,⟨Z2693,Z6354,Z2693,Z2693⟩⟩,⟨⟨Z436,Z3828,(R (R Z7836 u64 64) u128 128),Z436⟩,⟨Z1288,Z4669,Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5567,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4194 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1472 u61 61),(R Z5152 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2291 u106 106),(R Z5787 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R Z7444 u80 80),Z35⟩,⟨(R u68 Z1013 68),(R Z4381 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1797 103),(R Z5319 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3647,Z7694,(R Z254 u14 14)⟩,⟨Z1155,(R Z4573 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2009 103),(R (R Z5470 u91 91) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2714,Z6422,Z2714,Z2714⟩⟩,⟨⟨(R u79 Z526 79),Z3873,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1328,Z4706,Z1328,Z1328⟩,⟨Z2194,(R Z5668 u106 106),Z2194,Z2194⟩,⟨(R Z2881 u64 64),Z6725,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4234,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5174,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2346 u110 110),Z5813,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3036 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3475,Z7490,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4409,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,Z6210,Z2610,Z2610⟩⟩,⟨⟨Z334,Z3726,(R (R Z7747 u64 64) u128 128),Z334⟩,⟨Z1185,Z4599,Z1185,Z1185⟩,⟨(R u103 Z2029 103),(R Z5494 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2740 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3934 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R Z5073 u91 91),Z1349,Z1349⟩,⟨Z2228,Z5692,Z2228,Z2228⟩,⟨(R u57 Z2920 57),Z6829,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z877,(R Z4276 u106 106),Z877,Z877⟩,⟨(R u96 Z1583 96),Z5204,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2407,Z5839,Z2407,Z2407⟩,⟨(R Z3099 u128 128),Z7137,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,(R (R Z7565 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1100,Z4486,Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z5398,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,(R (R Z6292 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z379 68),Z3782,(R (R Z7795 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1221,Z4636,Z1221,Z1221⟩,⟨(R u103 Z2066 103),(R Z5545 u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2757 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4160,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1419 u32 32),(R Z5105 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2253,(R Z5765 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2941 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z915,Z4312,Z915,Z915⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5248 u106 106),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u79 Z2440 79),Z5958,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7225,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7369 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4352 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z5297,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6062,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3596,(R (R Z7642 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1128,(R Z4558 u106 106),Z1128,Z1128⟩,⟨Z1966,(R (R Z5444 u91 91) u106 106),Z1966,Z1966⟩,⟨Z2697,Z6374,Z2697,Z2697⟩⟩,⟨⟨Z464,Z3835,(R (R Z7848 u64 64) u128 128),Z464⟩,⟨Z1302,Z4676,Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z5572,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2834 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z746 79),Z4205,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1496,Z5157,Z1496,Z1496⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3424,(R Z7456 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4388,Z1023,Z1023⟩,⟨Z1805,Z5328,Z1805,Z1805⟩,⟨Z2580,Z6158,Z2580,Z2580⟩⟩,⟨⟨(R u78 Z268 78),Z3690,Z7709,(R u78 Z268 78)⟩,⟨Z1161,(R Z4578 u106 106),Z1161,Z1161⟩,⟨(R u103 Z2013 103),(R Z5478 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2718,Z6442,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z548 4),Z3877,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,Z4720,Z1334,Z1334⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨Z2895,Z6740,Z2895,Z2895⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4242,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1537 96),Z5180,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5819,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3052,Z7098,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3493,(R (R Z7511 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1070,Z4419,Z1070,Z1070⟩,⟨(R u68 Z1853 68),(R Z5378 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R (R Z6230 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z341 4),Z3733,(R (R Z7758 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1195,Z4621,Z1195,Z1195⟩,⟨(R Z2052 u39 39),(R Z5502 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z595 u80 80),Z3963,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1364,Z5081,Z1364,Z1364⟩,⟨Z2235,Z5699,Z2235,Z2235⟩,⟨(R (R u57 Z2929 57) u61 61),Z6845,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z888,Z4290,Z888,Z888⟩,⟨(R u79 Z1593 79),(R Z5214 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5844,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R Z3103 u128 128),Z7149,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,Z7579,(R u68 Z162 68)⟩,⟨Z1105,Z4493,Z1105,Z1105⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5403,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2671,(R Z6306 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3787,(R (R Z7802 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),Z4645,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,(R Z5550 u106 106),Z2071,Z2071⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6594,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u79 Z637 79),Z4166,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1433 96),Z5111,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2264,(R Z5770 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2945 121),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z935,(R Z4323 u91 91),Z935,Z935⟩,⟨(R u1 Z1668 1),(R Z5268 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2444 103),(R Z5970 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3259 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35725 ok35725)
