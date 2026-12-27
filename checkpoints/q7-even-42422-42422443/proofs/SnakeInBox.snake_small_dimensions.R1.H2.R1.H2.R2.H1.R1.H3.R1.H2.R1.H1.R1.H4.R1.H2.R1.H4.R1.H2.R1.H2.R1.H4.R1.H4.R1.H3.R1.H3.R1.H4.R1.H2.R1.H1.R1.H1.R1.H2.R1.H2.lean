import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s14647 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 747680005542428694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 102816283967642) (lf 811083) (lf 1026922976333217822)) (node (node (lf 10182981044251920580612) (lf 828759092486406192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1777873) (lf 8892402629997261095088) (lf 7822284277342989189172)) (node (lf 1573025) (lf 102762974726248130400632900) (lf 3326217) (lf 7822347340931912024140)) (node (lf 8781442908838841073806) (lf 6375989279) (lf 3473755) (lf 7231799294908138962958))) (node (node (node (lf 204807) (lf 7674701303260138422298) (lf 204807) (lf 204807)) (lf 34638307647519) (lf 7584194605) (lf 16107044894)) (node (node (lf 3825410071) (lf 990906273405468732) (lf 3825410071) (lf 3825410071)) (lf 1679437) (lf 1728691) (lf 125356405981236)) (node (lf 15436406946) (lf 119311441649815) (lf 3457325) (lf 125358150811726)) (node (lf 3959857203) (lf 6376071249) (lf 3391851) (lf 8191327224318187470862))) (node (node (node (lf 9887797105876965343236) (lf 972865486348320800) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 4362543153) (lf 7584210991) (lf 119858310889516)) (node (lf 10805797013) (lf 122609573945547) (lf 17114783959) (lf 15301640246)) (node (lf 12550774955) (lf 104576584816600607743361050) (lf 3309881) (lf 139652607492186)) (node (lf 101716973740181) (lf 811043) (lf 3187075) (lf 6493992585651732906004))) (node (node (node (lf 3288604689) (lf 7010591500505180471332) (lf 3288604689) (lf 3288604689)) (lf 11953940565910645915652) (lf 1974385) (lf 116559910174766)) (node (lf 52229017165851) (lf 131955422773452) (lf 140204243140798) (lf 139650460008506)) (node (lf 1062946280693907620) (lf 14832853205) (lf 3457357) (lf 936845486160740400)) (node (lf 31339772813353) (lf 8781695141208057757862) (lf 837764092583575582) (lf 936830091722719252)))) (node (node (node (node (lf 1335443) (lf 855766396733718550) (lf 1335443) (lf 1335443)) (lf 35738221977645) (lf 1958125) (lf 12885426206)) (node (node (lf 1237015) (lf 990888681219260464) (lf 1237015) (lf 1237015)) (lf 6107537483) (lf 974899) (lf 105565196386356)) (node (lf 12013854883) (lf 9003002017000365523092) (lf 3195157) (lf 117661435084876)) (node (lf 35737416622125) (lf 69825364451407) (lf 3514795) (lf 7231817309306648477710))) (node (node (node (lf 1006739467) (lf 8560289133987883630618) (lf 1006739467) (lf 1006739467)) (lf 106115691405487) (lf 16175177957) (lf 7084360466799689891884)) (node (node (lf 5972893717) (lf 1044956066809086012) (lf 5972893717) (lf 5972893717)) (lf 51132458639373) (lf 7852564533) (lf 139650057355316)) (node (lf 7046766631) (lf 8191327264458147414166) (lf 3457327) (lf 119860995244116)) (node (lf 12148170899) (lf 778273) (lf 3539307) (lf 6789077440436839301140))) (node (node (node (lf 25840603766799) (lf 8117504229121800667168) (lf 25840603766799) (lf 25840603766799)) (lf 106115691389089) (lf 8523735119) (lf 98967723868206)) (node (lf 14832328853) (lf 122609439694991) (lf 1007675) (lf 8855301948771138011194)) (node (lf 6862972516324592599178) (lf 122610245066907) (lf 3473723) (lf 131956831289446)) (node (lf 1098979476296319140) (lf 107598678076773038304280644) (lf 3383707) (lf 8117306064141126238228))) (node (node (node (lf 1543675923) (lf 882795691481989156) (lf 1543675923) (lf 1543675923)) (lf 12027736546106338197510) (lf 7584161873) (lf 126455514972206)) (node (lf 52229017165839) (lf 5839151123) (lf 925761) (lf 8855392024062220468288)) (node (lf 34637770711055) (lf 1810651) (lf 3490127) (lf 108858295500860)) (node (lf 12886417588) (lf 13282160193960349040680) (lf 837765192095219742) (lf 8560226080294565445652)))) (node (node (node (node (lf 106501) (lf 8191327228716233981974) (lf 106501) (lf 106501)) (lf 35738356211759) (lf 1958091) (lf 1144027563506122782)) (node (node (lf 84022336846697872777953286) (lf 972878680487854136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13893214411) (lf 111830139851395718072385586) (lf 9371864822732938641460)) (node (lf 125355869642914) (lf 52232641372183) (lf 3293463) (lf 126457528238156)) (node (lf 132503030849709) (lf 122610245099727) (lf 3457381) (lf 7674566188674247294990))) (node (node (node (lf 10403029131) (lf 7969741125347505913888) (lf 10403029131) (lf 10403029131)) (lf 105565935583406) (lf 1941733) (lf 102266124582956)) (node (node (lf 1269787) (lf 8560262142076933308496) (lf 1269787) (lf 1269787)) (lf 100344827939109294114897932) (lf 2007221) (lf 954875276826345526)) (node (lf 3825606697) (lf 1777753) (lf 3375413) (lf 139652204838996)) (node (lf 1482805) (lf 761889) (lf 3482023) (lf 6125012668180596998164))) (node (node (node (lf 13825597578) (lf 8191345248612301635616) (lf 13825597578) (lf 13825597578)) (lf 106115624272032) (lf 17114734831) (lf 981880382318624814)) (node (lf 14832377997) (lf 8781650092016033906830) (lf 1933532) (lf 116560715481146)) (node (lf 90673421238059478307651620) (lf 990912328639266970) (lf 3547567) (lf 78071969841166)) (node (lf 34638441930791) (lf 9003074085041039229124) (lf 3506559) (lf 6789194534027151147028))) (node (node (node (lf 14161191059) (lf 1044925280483246116) (lf 14161191059) (lf 14161191059)) (lf 1035945575865442498) (lf 111225344864161882050265136) (lf 954862082686631988)) (node (lf 34636696838159) (lf 14430134419) (lf 3514795) (lf 8855419045659984740416)) (node (lf 91277957943849737030778894) (lf 1826911) (lf 3473749) (lf 122052435230780)) (node (lf 34638710399003) (lf 15638257893) (lf 12080021534) (lf 8559982887014198624278)))) (node (node (node (node (lf 122887) (lf 7969714100451206758426) (lf 122887) (lf 122887)) (lf 69823216705591) (lf 1071986468854513834) (lf 1144034160575987742)) (node (node (lf 1753239) (lf 990899676335603772) (lf 1753239) (lf 1753239)) (lf 13893197963) (lf 2007219) (lf 9371900851529957670964)) (node (lf 1368103) (lf 103367511432038389123694614) (lf 3178785) (lf 117661569302606)) (node (lf 131954281685166) (lf 122610177982670) (lf 3457383) (lf 6789140487533087719438))) (node (node (node (lf 13624270987) (lf 828750296393383968) (lf 13624270987) (lf 13624270987)) (lf 1581121) (lf 1957999) (lf 112161729380396)) (node (lf 14698111123) (lf 100949364644900102929465414) (lf 7986798679) (lf 981901273039798326)) (node (lf 3154485291) (lf 1794139) (lf 3408183) (lf 139652339056726)) (node (lf 31339638464533) (lf 663585) (lf 3506547) (lf 720657308266528788))) (node (node (node (lf 5435957263) (lf 8560036937906308562980) (lf 5435957263) (lf 5435957263)) (lf 13624713411) (lf 16040911055) (lf 9371783754641110941742)) (node (lf 120957017686156) (lf 5436465169) (lf 140204310257855) (lf 125356808634426)) (node (lf 97318390292621) (lf 6241869901) (lf 3162439) (lf 87967574491168)) (node (lf 93696104730989123407855654) (lf 108203214782563297027211302) (lf 13690830855) (lf 7674674278363839266836))) (node (node (node (lf 12013756563) (lf 855775192826740774) (lf 12013756563) (lf 12013756563)) (lf 1908935) (lf 132507057660081) (lf 7527109350565335220276)) (node (lf 86441664369572064459407374) (lf 1744981) (lf 3211529) (lf 126456722931776)) (node (lf 105015240155279) (lf 6376087583) (lf 3490135) (lf 7674566187574735667212)) (node (lf 94905178124557991190806554) (lf 909411) (lf 116553870131230) (lf 8560009908611962896406))))) (node (node (node (node (node (lf 1204363) (lf 8560036930209727168534) (lf 1204363) (lf 1204363)) (lf 35738222026805) (lf 811051) (lf 1080966172666970142)) (node (node (lf 10182981059645284720644) (lf 882802288551755824) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1908945) (lf 1085498367919390896) (lf 7896071253637961613364)) (node (lf 11208532131) (lf 102762974726248130400632852) (lf 3178765) (lf 8043708269816829296716)) (node (lf 8781505959783715651726) (lf 8523603999) (lf 3490139) (lf 7674521152677973508110))) (node (node (node (lf 204805) (lf 7969930273233320935450) (lf 204805) (lf 204805)) (lf 69823216672815) (lf 7315693645) (lf 1144046255204073502)) (node (node (lf 5972893719) (lf 1044949469739221052) (lf 5972893719) (lf 5972893719)) (lf 42336231399437) (lf 1108019663920054450) (lf 9371972909123995729972)) (node (lf 15436464295) (lf 135804250415255) (lf 3359023) (lf 131955220676686)) (node (lf 3959873587) (lf 778329) (lf 3441003) (lf 8560289127390813863950))) (node (node (node (lf 13758734477) (lf 990879885126238240) (lf 13758734477) (lf 13758734477)) (lf 4362543137) (lf 8523735143) (lf 125355869110316)) (node (lf 10805797005) (lf 114912858300559) (lf 16577781975) (lf 15435874358)) (node (lf 12550791339) (lf 104576584825607806998102042) (lf 3359035) (lf 126459138850916)) (node (lf 101716973625493) (lf 1876195) (lf 3219847) (lf 7010501419716539875348))) (node (node (node (lf 5436088337) (lf 7674674287159932289060) (lf 5436088337) (lf 5436088337)) (lf 1026937276964839618) (lf 7584211049) (lf 117659421818926)) (node (lf 18144022421519) (lf 5839167571) (lf 140203706269886) (lf 8855355995265201438784)) (node (lf 1062946280693907596) (lf 14832853205) (lf 3490125) (lf 101161714024504)) (node (lf 31339772813337) (lf 9076870067985174806694) (lf 1080958476085461022) (lf 972858889278554132)))) (node (node (node (node (lf 1597587) (lf 972859988790181910) (lf 1597587) (lf 1597587)) (lf 1564735) (lf 1941731) (lf 13690830878)) (node (node (lf 47830836387863) (lf 1044931877553012784) (lf 47830836387863) (lf 47830836387863)) (lf 5302214723) (lf 811091) (lf 9371810779537410097204)) (node (lf 1351717) (lf 1761367) (lf 3277077) (lf 8855419052257054507084)) (node (lf 62125695688749) (lf 52232909873183) (lf 3375461) (lf 7674539167076483022862))) (node (node (node (lf 1812045835) (lf 6125057710773940551712) (lf 1812045835) (lf 1812045835)) (lf 140200686117051) (lf 1974509) (lf 98967589650476)) (node (node (lf 3825475609) (lf 8560226106682844512324) (lf 3825475609) (lf 3825475609)) (lf 100344827939109294114947140) (lf 7852433461) (lf 12482723894)) (node (lf 3288670245) (lf 9076770979996205891734) (lf 3506479) (lf 125358553464916)) (node (lf 12550824099) (lf 761945) (lf 3285391) (lf 675621311992741908))) (node (node (node (lf 43433863667727) (lf 8191291205416773091360) (lf 43433863667727) (lf 43433863667727)) (lf 106115691323553) (lf 8523735087) (lf 837765192095285294)) (node (lf 14832328845) (lf 122609439662223) (lf 16376496348) (lf 105565599039546)) (node (lf 1417261) (lf 999920078253867210) (lf 3506491) (lf 139653412798566)) (node (lf 1098979476296319124) (lf 107598678076773038304280612) (lf 3408255) (lf 6789149498030877360148))) (node (node (node (lf 1812111379) (lf 936838887815741476) (lf 1812111379) (lf 1812111379)) (lf 12027736550504384708614) (lf 7584161841) (lf 131953073193006)) (node (lf 17044242358287) (lf 14430150867) (lf 3162371) (lf 116561118134336)) (node (lf 91277957943850287122169894) (lf 14832804045) (lf 3375445) (lf 114355853721660)) (node (lf 1515700) (lf 1621353597059760168) (lf 11677319198) (lf 7231817313704694988822)))) (node (node (node (node (lf 172037) (lf 8560289131788860375062) (lf 172037) (lf 172037)) (lf 35738356146207) (lf 1958059) (lf 14227767326)) (node (node (lf 84023517438318590189256710) (lf 990893079265771576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14698520779) (lf 2023669) (lf 7822347327737772490804)) (node (lf 125356406513826) (lf 103367511432038939215151174) (lf 3326231) (lf 131955086458956)) (node (lf 132504104607919) (lf 140202699612375) (lf 3506533) (lf 7969714093854136991758))) (node (node (node (lf 11476770955) (lf 8560036935707285307424) (lf 11476770955) (lf 11476770955)) (lf 139650863194298) (lf 1941709) (lf 8855301941074556616748)) (node (node (lf 50031738740763) (lf 8191345279398627213400) (lf 50031738740763) (lf 50031738740763)) (lf 112713566560397) (lf 8523800679) (lf 981896874993221686)) (node (lf 7046832169) (lf 5973401685) (lf 3424565) (lf 119861129461846)) (node (lf 29140480991253) (lf 729169) (lf 3391859) (lf 6789095454835348815892))) (node (node (node (lf 13825851535) (lf 8560289137286418513952) (lf 13825851535) (lf 13825851535)) (lf 106115624206496) (lf 16175194319) (lf 1026916379263418414)) (node (lf 14832279693) (lf 1712209) (lf 16376496348) (lf 117660227125306)) (node (lf 90673421184014633310388236) (lf 999919527894007962) (lf 3178821) (lf 81370504724500)) (node (lf 34638441930775) (lf 9003074085041039229092) (lf 11677319175) (lf 792714902304587796))) (node (node (node (lf 10403111059) (lf 8117423166527531106340) (lf 10403111059) (lf 10403111059)) (lf 1630405) (lf 132507192074417) (lf 981883680853508148)) (node (lf 52228882882575) (lf 14698569923) (lf 3547567) (lf 119859653066816)) (node (lf 97318524510375) (lf 6376087639) (lf 3490133) (lf 127550328954940)) (node (lf 94905178124558541550665770) (lf 16175145191) (lf 1144013269854748702) (lf 7231844335302459260950)))) (node (node (node (node (lf 188423) (lf 8191075029336124031002) (lf 188423) (lf 188423)) (lf 34638576082975) (lf 1941613) (lf 1080989262411497502)) (node (node (lf 14362534034) (lf 1044942872669356092) (lf 14362534034) (lf 14362534034)) (lf 14698504387) (lf 2023635) (lf 117659824472116)) (node (lf 56628003266595) (lf 119311441748119) (lf 3211553) (lf 8855419053356566134862)) (node (lf 131954281685164) (lf 139652943790294) (lf 3178857) (lf 7674593210272011567118))) (node (node (node (lf 11476885643) (lf 7674674284960909033504) (lf 11476885643) (lf 11476885643)) (lf 4362575929) (lf 7584211047) (lf 113261241024556)) (node (lf 12550627467) (lf 100949364644900102929465358) (lf 7986798647) (lf 14227767350)) (node (lf 3959791659) (lf 104576584825608357357961290) (lf 3424567) (lf 125358956118106)) (node (lf 33538661720085) (lf 827491) (lf 3539315) (lf 7674566191972782178324))) (node (node (node (lf 2214731789) (lf 6789194542823244169252) (lf 2214731789) (lf 2214731789)) (lf 1613893) (lf 17114718415) (lf 105564793733166)) (node (lf 18144022454295) (lf 7583965261) (lf 140203773386943) (lf 126456320278586)) (node (lf 97318390243469) (lf 51133398294605) (lf 3211591) (lf 90166597746724)) (node (lf 93696104730989123407855638) (lf 135805324288167) (lf 16107044869) (lf 7969822183543728963604))) (node (node (node (lf 14161240211) (lf 972868784883204134) (lf 14161240211) (lf 14161240211)) (lf 1712325) (lf 132506789224625) (lf 102266661453876)) (node (lf 2214846489) (lf 51133264076869) (lf 3227913) (lf 131954281152576)) (node (lf 105015105904783) (lf 6376054863) (lf 3359067) (lf 8117306059743079727116)) (node (lf 104466155454634) (lf 1007727) (lf 125351036895262) (lf 6125057705276382412822))))) (node (node (node (node (node (lf 1335435) (lf 828744798835245078) (lf 1335435) (lf 1335435)) (lf 35738222026797) (lf 614443) (lf 12482723870)) (node (node (lf 12147925139) (lf 936845484885508144) (lf 12147925139) (lf 12147925139)) (lf 1908953) (lf 958563) (lf 8412580087702768582708)) (node (lf 12013838499) (lf 102762974726246480931749908) (lf 3244301) (lf 113263388508236)) (node (lf 8781505959233624260750) (lf 69825364451415) (lf 3539291) (lf 7969669057857863204878))) (node (node (node (lf 204817) (lf 8191291202118238208026) (lf 204817) (lf 204817)) (lf 69823216672799) (lf 7315693613) (lf 17046683678)) (node (node (lf 2214797333) (lf 990910671452045372) (lf 2214797333) (lf 2214797333)) (lf 51132727140421) (lf 2007157) (lf 126455917625396)) (node (lf 3288670247) (lf 122609976533143) (lf 3408175) (lf 139651802185806)) (node (lf 12550840499) (lf 6376071201) (lf 3457387) (lf 6051207677487115059220))) (node (node (node (lf 112161729912970) (lf 7674701306558673305632) (lf 112161729912970) (lf 112161729912970)) (lf 4362477601) (lf 7449927759) (lf 131952938975276)) (node (lf 14832378011) (lf 122609573945487) (lf 1040507) (lf 16107044918)) (node (lf 12550758563) (lf 122610379350219) (lf 3391803) (lf 131956697071716)) (node (lf 134702591025301) (lf 1892579) (lf 3416479) (lf 7231862348601457147924))) (node (node (node (lf 5436219409) (lf 8117396144929766834212) (lf 5436219409) (lf 5436219409)) (lf 1630279) (lf 62129856913457) (lf 119858445107246)) (node (lf 34636831121431) (lf 6107603027) (lf 1040497) (lf 112163071557696)) (node (lf 1062944631225090188) (lf 14832853197) (lf 3408207) (lf 104460248924220)) (node (lf 11511056563710483300376) (lf 1908841) (lf 11543085086) (lf 1044916484390223892)))) (node (node (node (node (lf 1597603) (lf 7674701301061115166742) (lf 1597603) (lf 1597603)) (lf 35738356244535) (lf 1941707) (lf 981897974504865822)) (node (node (lf 47830836371475) (lf 855785088431390776) (lf 47830836371475) (lf 47830836371475)) (lf 6107553867) (lf 811059) (lf 8855355988668131672116)) (node (lf 55528894341157) (lf 52232775720983) (lf 3326229) (lf 119860458373196)) (node (lf 91882494649641645356941328) (lf 69825364451359) (lf 3391845) (lf 6125039686479826386958))) (node (node (node (lf 1812062219) (lf 6789140497428692369440) (lf 1812062219) (lf 1812062219)) (lf 140200686117039) (lf 16175177933) (lf 981879282806997036)) (node (node (lf 5972959257) (lf 8117540284307098763344) (lf 5972959257) (lf 5972959257)) (lf 100344827939109294114947084) (lf 2007269) (lf 1080969471201902646)) (node (lf 3825541157) (lf 9076798002144061472918) (lf 3522863) (lf 126458065109076)) (node (lf 12550824083) (lf 6241853473) (lf 3408241) (lf 7010438369321756573716))) (node (node (node (lf 81605370651179753903570950) (lf 8117540257918819696672) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 106115288670369) (lf 7449731119) (lf 918829986595913774)) (node (lf 10805747853) (lf 131406606491791) (lf 1999084) (lf 112162668904506)) (node (lf 33538393350157) (lf 999920078253867162) (lf 3522875) (lf 139654083887216)) (node (lf 1098977826827436180) (lf 107598678076771388835266596) (lf 3441023) (lf 747678906030800916))) (node (node (node (lf 1812127763) (lf 972867685371576356) (lf 1812127763) (lf 1812127763)) (lf 15503909063) (lf 62129454063665) (lf 139649654702126)) (node (lf 34636696870935) (lf 14698586323) (lf 3195139) (lf 8855401031261475225664)) (node (lf 91277957943850287122169870) (lf 1810645) (lf 3391829) (lf 118753900298300)) (node (lf 1573049) (lf 1621357445551800360) (lf 837768490630152222) (lf 7674539171474529533974)))) (node (node (node (node (lf 303109) (lf 7231844337501482516506) (lf 303109) (lf 303109)) (lf 34638576148527) (lf 1859787) (lf 14362001438)) (node (node (lf 1237138) (lf 7674737348549831868472) (lf 1237138) (lf 1237138)) (lf 13893198019) (lf 2007267) (lf 113261777895476)) (node (lf 1026919682631049378) (lf 103367511432038939215151126) (lf 3408159) (lf 139651667968076)) (node (lf 132504104607917) (lf 140202699612367) (lf 3408231) (lf 8560009904213916385294))) (node (node (node (lf 13624254603) (lf 6789194540624220913696) (lf 13624254603) (lf 13624254603)) (lf 139650863194286) (lf 1941677) (lf 105564659515436)) (node (lf 50031738707979) (lf 1695823) (lf 8523800663) (lf 13690830902)) (node (lf 7046897705) (lf 5973401625) (lf 3473717) (lf 125358687682646)) (node (lf 33538930286629) (lf 5973352481) (lf 3424627) (lf 6051252713483388846100))) (node (node (node (lf 1140973581) (lf 6789149506826970382372) (lf 1140973581) (lf 1140973581)) (lf 106115221553312) (lf 16175194287) (lf 11677384750)) (node (lf 87971266199692) (lf 5436465229) (lf 2089087) (lf 119859250413626)) (node (lf 90673421238057828838834188) (lf 1810525) (lf 3195205) (lf 82470016352278)) (node (lf 31339772698647) (lf 1892455) (lf 442373) (lf 828743699323617300))) (node (node (node (lf 12013723795) (lf 8191345250811324891172) (lf 12013723795) (lf 12013723795)) (lf 1712327) (lf 132507191877809) (lf 1026919677798301748)) (node (lf 86441664369572614550798358) (lf 14698569875) (lf 3383707) (lf 8855464081656258527296)) (node (lf 105015240155303) (lf 6376087631) (lf 3408215) (lf 5903597691702104670220)) (node (lf 94905178124558541550665754) (lf 16175145189) (lf 102258474139678) (lf 7674566193072293806102)))) (node (node (node (node (lf 319495) (lf 8560009910810986151962) (lf 319495) (lf 319495)) (lf 69823216705583) (lf 7584194661) (lf 15301640222)) (node (node (lf 1677910037) (lf 1044943972181000252) (lf 1677910037) (lf 1677910037)) (lf 14698504331) (lf 2023603) (lf 119858847760436)) (node (lf 56628540203047) (lf 122610110881991) (lf 3375405) (lf 119860592590926)) (node (lf 1466419) (lf 139652943757518) (lf 3309929) (lf 7969741115451901263886))) (node (node (node (lf 13624369291) (lf 7969822190140798730272) (lf 13624369291) (lf 13624369291)) (lf 4362575921) (lf 8523751535) (lf 116559775957036)) (node (lf 14698373275) (lf 100949364644900102929432590) (lf 7986667575) (lf 1026940568519524406)) (node (lf 3959808043) (lf 104576584825608357357961242) (lf 3473719) (lf 126458467762266)) (node (lf 93091568025198314593337380) (lf 843875) (lf 3252619) (lf 7969714097152671875092))) (node (node (node (lf 3288473613) (lf 792723698397610020) (lf 3288473613) (lf 3288473613)) (lf 55531042086981) (lf 17114718383) (lf 112161863598126)) (node (lf 18144022454287) (lf 132505178595533) (lf 140204243271902) (lf 131953878499386)) (node (lf 130304007577765) (lf 6241820749) (lf 3342663) (lf 91266109374502)) (node (lf 93696104730988573316399126) (lf 9076870068535266394310) (lf 16107044871) (lf 8117396136133673811988))) (node (node (node (lf 1220629) (lf 7969930279830390702118) (lf 1220629) (lf 1220629)) (lf 1777861) (lf 1085498367919587536) (lf 9371783757939645825076)) (node (lf 4362346527) (lf 48933972254741) (lf 3260681) (lf 9372026958916594040896)) (node (lf 105015105872015) (lf 6376054815) (lf 3391835) (lf 1044912086343712780)) (node (lf 104466155454618) (lf 909387) (lf 442398) (lf 6789140491931134230550))))) (node (node (node (node (node (lf 1597579) (lf 7969822184643240591382) (lf 1597579) (lf 1597579)) (lf 33539064504365) (lf 109412288176133264657432618) (lf 1144016568389681182)) (node (node (lf 116560313360530) (lf 972874282441343024) (lf 116560313360530) (lf 116560313360530)) (lf 5302231115) (lf 974931) (lf 8855301945472603127860)) (node (lf 11476983971) (lf 119311307415701) (lf 3162383) (lf 116561923440716)) (node (lf 1450033) (lf 52232909938719) (lf 3318163) (lf 8559964868217642598414))) (node (node (node (lf 9740061028098951397380) (lf 8560262112390119358490) (lf 9740061028098951397380) (lf 9740061028098951397380)) (lf 69823216607263) (lf 7315497005) (lf 95669054717996)) (node (node (lf 3825410069) (lf 1044953867785797692) (lf 3825410069) (lf 3825410069)) (lf 44535388872717) (lf 7852564565) (lf 131953475846196)) (node (lf 3825541159) (lf 9076798002144061571270) (lf 3440943) (lf 117661971955796)) (node (lf 12148170915) (lf 778321) (lf 3506539) (lf 6124994653782087483412))) (node (node (node (lf 1171471) (lf 7969930276531855818784) (lf 1171471) (lf 1171471)) (lf 106115691389105) (lf 7449927727) (lf 139649520484396)) (node (lf 10403094669) (lf 113813078204559) (lf 1007707) (lf 17046683702)) (node (lf 12550758539) (lf 122610379350171) (lf 3440955) (lf 139653278580836)) (node (lf 828761849185206420) (lf 1876069) (lf 3359103) (lf 7674584206371291693076))) (node (node (node (lf 1204243) (lf 855774093315112996) (lf 1204243) (lf 1204243)) (lf 56630687948871) (lf 7584210993) (lf 125356003328046)) (node (lf 52229017165847) (lf 6107619411) (lf 1040449) (lf 113262583201856)) (node (lf 1433647) (lf 14832853197) (lf 3457359) (lf 107758783856700)) (node (lf 12886417588) (lf 62129454243941) (lf 810743593928343582) (lf 7969930269934786052116)))) (node (node (node (node (lf 106663500726410) (lf 7969930271034297679894) (lf 106663500726410) (lf 106663500726410)) (lf 35738356244511) (lf 1941675) (lf 13825064990)) (node (node (lf 47832447049751) (lf 936849882932019256) (lf 47832447049751) (lf 47832447049751)) (lf 5302214667) (lf 679987) (lf 112162266251316)) (node (lf 98967590576290) (lf 48934106488855) (lf 3162391) (lf 125358016593996)) (node (lf 106114751783085) (lf 52232641437727) (lf 3424613) (lf 7231844330904412749838))) (node (node (node (lf 9597722763) (lf 738678303845810208) (lf 9597722763) (lf 9597722763)) (lf 140200551866543) (lf 16175177901) (lf 11543167020)) (node (node (lf 5973155865) (lf 8191327260602071187536) (lf 5973155865) (lf 5973155865)) (lf 100344827939107644646129676) (lf 2007253) (lf 12885426230)) (node (lf 7046766629) (lf 9076798001593970114710) (lf 3309873) (lf 131955623329876)) (node (lf 837768498751226002) (lf 761937) (lf 3441009) (lf 7969669061156398088212))) (node (node (node (lf 11678113930) (lf 8191327234213792120864) (lf 11678113930) (lf 11678113930)) (lf 106115624272048) (lf 16175194343) (lf 954858784151748654)) (node (lf 14832378005) (lf 8781650092566125297806) (lf 1999068) (lf 113262180548666)) (node (lf 33538124849165) (lf 999920078253801626) (lf 3350935) (lf 76972458213388)) (node (lf 1098979476296204436) (lf 134705812644005) (lf 3473791) (lf 7010510426915794632724))) (node (node (node (lf 10134659219) (lf 990882084149493796) (lf 10134659219) (lf 10134659219)) (lf 127008023109831) (lf 7583965233) (lf 918833285130797108)) (node (lf 52228882915351) (lf 14698602707) (lf 3416479) (lf 117660629778496)) (node (lf 91277957943850287122137102) (lf 1810637) (lf 3424597) (lf 120952923586620)) (node (lf 12886417588) (lf 132506789404901) (lf 1080962874132037662) (lf 7969687076654419230742)))) (node (node (node (node (lf 565253) (lf 7674566195271317061658) (lf 565253) (lf 565253)) (lf 34638576148511) (lf 1663147) (lf 14630469662)) (node (node (lf 14362534034) (lf 7969930289725995352120) (lf 14362534034) (lf 14362534034)) (lf 14698537163) (lf 2007251) (lf 116560312827956)) (node (lf 125356406571173) (lf 103367511432038939215052822) (lf 3490079) (lf 116562057658446)) (node (lf 131953275027628) (lf 140202699579599) (lf 3424615) (lf 6125057700878335901710))) (node (node (node (lf 10403045515) (lf 792721499374354464) (lf 10403045515) (lf 10403045515)) (lf 139650796044462) (lf 15906480301) (lf 7822338316140471222316)) (node (lf 12550627475) (lf 44535523106831) (lf 8523800631) (lf 13825065014)) (node (lf 1400875) (lf 14564376788) (lf 3522869) (lf 131955757547606)) (node (lf 33538930286613) (lf 729121) (lf 3473779) (lf 6789122476433113088020))) (node (node (node (lf 2214731791) (lf 747687702123823140) (lf 2214731791) (lf 2214731791)) (lf 4765294659) (lf 17114718439) (lf 102266258800686)) (node (lf 120957017735316) (lf 7583965263) (lf 115457101795695841518534718) (lf 8855464078357723643962)) (node (lf 97318390292645) (lf 6241869909) (lf 3342661) (lf 84669039607834)) (node (lf 34638307581975) (lf 108203214782563847118798886) (lf 13690830853) (lf 7010591491709087449108))) (node (node (node (lf 14161207443) (lf 828753594928267302) (lf 14161207443) (lf 14161207443)) (lf 1777863) (lf 132507057856689) (lf 12080037940)) (node (lf 86441664369572614550798350) (lf 8043744303020015894674) (lf 3178761) (lf 125357211287616)) (node (lf 97318524477583) (lf 8523604059) (lf 3424599) (lf 7674485122781442850828)) (node (lf 94905178115550791936065562) (lf 131957033582820) (lf 112155286749214) (lf 7969714098252183502870)))) (node (node (node (node (lf 581639) (lf 1044919782925107226) (lf 581639) (lf 581639)) (lf 69823216705567) (lf 7584194637) (lf 15435874334)) (node (node (lf 2214797335) (lf 972891874627551292) (lf 2214797335) (lf 2214797335)) (lf 8043708269824413548682) (lf 1859763) (lf 8855464075059188760628)) (node (lf 11678310562) (lf 122610110881943) (lf 3440941) (lf 9371927887421373104206)) (node (lf 3691421747) (lf 778333) (lf 3359083) (lf 828740400788733966))) (node (node (node (lf 1155085) (lf 936836688792485920) (lf 1155085) (lf 1155085)) (lf 4362575905) (lf 7584211023) (lf 117659287601196)) (node (lf 981886983751221386) (lf 100949364644899552838074382) (lf 17114783975) (lf 14630469686)) (node (lf 11745468587) (lf 104576584825608357357895706) (lf 3506487) (lf 131956025983066)) (node (lf 93091568025196665124454420) (lf 811075) (lf 3449251) (lf 6125057704176870785044))) (node (node (node (lf 5435957261) (lf 8117360116132747804708) (lf 5435957261) (lf 5435957261)) (lf 11953940561512599404548) (lf 16040714415) (lf 113261375242286)) (node (lf 34636831121435) (lf 16174948559) (lf 140204243271870) (lf 9372026955618059157562)) (node (lf 130304007577741) (lf 121510733455565) (lf 3375437) (lf 96763667513392)) (node (lf 35737953558581) (lf 9076870068535266394278) (lf 17046683653) (lf 855765297222090772))) (node (node (node (lf 10182836929063844724740) (lf 8191327237512327004198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1908933) (lf 1085498367919587504) (lf 7527136372163099492404)) (node (lf 10625612834976808763408) (lf 51132995510293) (lf 3293449) (lf 139650862661696)) (node (lf 8781505959783715651750) (lf 8523604047) (lf 3440987) (lf 6789068429939049660430)) (node (lf 104466155389082) (lf 909355) (lf 139646432886814) (lf 738672806287671318))))))
set_option maxRecDepth 524288 in
private def p14647 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x131c19d433d898e0cf21a0c4c706810f2e1dd83ca879b0eec1e642dd885a0b722b2c4370af50f8e09f859887a70f141f143c387860f4a1f0c3c507c10f7e1e283de87bb0f141ee44eb8aca101a122c4eb0001090e121883f07662102121c3b9076e227a120c2431072090441b42438486091444042c38016000c14f403181b2035c018804480730b0c01c805082a31094086815085770a1c16a82ba8f1f1e3c3f980eb10290b7622982dd090522e61de8447097604741eb48b591f605aa29ac5350a4316c429045678b62159a352c4c9027a08540f9420d82760814106451f8b1e16fc28f45c98a5215220b7c4470976047447e816e8a471724291462b88a2137a2dec8e7055516d622a819308fd16462d8859089f716f427d80268a1f170428745b38b8a16cc24845098b86142229dc5bf0a7516962df85b50921141e2e085068b3306440c1c455030515f626381a30166231419e854d8a9a15442c24577897e115c26f448b897a122a27ac4af06da132a0b3c57d0cf6059c34e84330d1e0d6427a434f8b7e15da1a3c91b09bd059e2be867b069e059c354840f08561a9c2748689045607fc1a388b486f70bb41bd45698b1215a22bec4350c5604ec21886a1077610cc347842b0d4e132420d84090b3215f435484e309ba082c25f86a50cee10ec0d188b90d3a0a2420385a50b62152446285f0917315f435484090b32137424d840d06d20d2a2ccc42b0d4e23c445c869d06e210d4315813b08621a841dd84330d1e10ac35384c9083616641c983950be21a6c34a84e905aa0a1c34484070b4e16242b482b905761a9402584bf11b2192245cc4330d1e0d6445c48cd8aa2153245cc42b0d4e23c4219868f05120dc421a862b027610c435083bb08561a9c264841b0b32101c2d285b10b020cfc05985f08b3310ec22086a50c9212fc46c84e90d11157e2d88598856313240d1821703e5053e1dd858b0abe0f340a782b0841b132410688ee8b570b9c1b9833a8b4313240598379067d160e1de88f48917023c0ee416782ce19240a1858303f608a42454583865a15f621585aa89df07ec196c49909990ca621584cc82cf059c19481670162112c262832d0b06247c277857d0b42233419e890111760b9434b45838b0610cc486458386aa13420b3c92506aa13444928355119222e434e844b02ce13541968433086a10c4347862b0d420a242c18234924b248c45c869d098a0cb4466857d09de247e2e5891e92471344267840f12431264100491f8be2112c19688d30ced240620d8433086a10c4347862b0d420a2409c83bb080d233646682e506da1a5a466c33b05120dbc34748b986d2051a1afc29305da0d7c1a84147828e080445c81ab035a240245ac4cf09a2126446644fd89fa009a0a3c417028a051c45a45658b4217142b245418b0e150248ec2e70629246e24e81fa9233115424149178b4a101a48ac45109b9244e22a817e9223050c11481fe921f050c20c44d3886e134a2bdc14109a7010c0b144a18b9215ea1a7c4a10d3a0da405e834d069e125c20684d289431284474868f09eb0a24263832d11aa1a841dd842312161a5c47f825d094e15ec27a855f0b160aac1e482d305b60b541f286a70d2a10ac229847c921712bc1b684ce91d310cc1b784d089430d5425080bd0d3a0d641ab868f11d21a5a250c3551216080424c84a109a60d34219869d121b0d64347490b86aa103c20b88bb069e1a5c1ab869c921301cc04d48e9886622ea1c7c33306290cb61c7832d11d21a72196c32d12121a6a1c7c32d0d360e3c34e8909870e17c21c7c371071e02f41a9438f871e24243548371093613721c7c32d0d362424354845b0d2a0e3c2f8432d92121aa42f8832d08b60e0434a432d92121aa4260837109b90ca605e869c85330cb424d8328852b0a6414a800e92130e0c2f843d9877a0f62474c29711d21a52483c4c109b923a61c085f08917139c34442ad855a23a42af848b0b3f13d42cf8406917b101c0b585a10b8a14922c1c4250776131411486490cee17c409c88bd11a513c62788582920b010c0b249038b8a15f2480c29d0536003a467c8cf0af915862d8856091ff0b941ad833a8a5b0f0c256843107a513ce279852c91fb0f5c47dc5270b2f16fc2cb48f9827a05aa47bc139031605aa47ac26707b123ce20385810b621692478c4e50d5123be0d181f291db04f40d181f886270b8c18948eb895e0d8426548e986760ab4473c57b0b92157a2d5c4e50d4d14a62d8852889fb16ac27e41cf8206044a0e3c1c70932073a0bac175023d23960d281fa91c7040c08848e182821062148c4590522106246fc23108ba08ca46ec3c5097e128a46dc103024115660ba81228a8b17042ac40f983f203e42a285c50a29236622e822d09bd03de10d804b01ed235e0a081650196080246ac431095a1332469c4c5096e089426b48d18ac6101c27885a68a8717242a148cf89de172a45fc3bb0952109445f48cd881e07ea465c57b05ca097427a856b06010f461e183d0919307f40ff8499081e134a463c18702a1231605981f891870bbc1c88297069523062e28544917f04341e6489984ba226245ec4070b9617142d045c78b92171a45dc4af09a522e61a884a1040122de1ae8300916b0d4417982f5001d0dee1b0834a85730dec14382670571189e09e813b0c4d) (q (ReplayFast.packedGroup 6 0x273622b84bf07bd272e2e48932938f13242bf85850b4a233420181f88f2b0d6c4e340f390a61e5407987f8938b271405f400b801602fa1e6c35b07991e4e3fb80f30f25096612c829e9393126c1a949a9877a12ec08e89a8879b129c12e83cd138f0b944e344d78b22158426b49c785120d021e6c97b07990f6e1b583db07850cbe04a832e938b001c17b49c3832a2706217848283b304f40d1811d03b205ac294853c937f11340c4813909e522e625b86ba85e70bcc14d834a89e70a342798932916b047445a88b8937b10ac31589bb892613324dcc209031204e40a849b7827e10bc20c49838226260a4dac4d1099e102424984de8c6f108c21286368aa310741f3855111730f9c45c41f38342081c0f9408b8036022a156c289055914be253852e934b115c4d249b3885613424c4c0a3131102060528080925f0e0449749b1858a014a2c4c4c90b11269625f8984835306a44d2494b8322252a4d7c27307b926b61b788fc93570c8c04b49a98b6614e40ec44ed80ca13b2476c2c511d9269e01e803b083111ee23d8196934b069c00749a38206047a4d0c36f12d9267e14382aa933b133c26884b102cd266e17783930695060e0c9818292d7113c1ee4029813a25aa008c02900aa00424ccc2cb005d15762ae8026932f0c2c19b498b84d6262c02049958a8a09ac185809893270bb41a8499180a608b41ce498f80de025a27dc45b09c50aa600f84fa838b0aa400841c1810e07040e284a28a1302942844033806600d420c4051802601424c6c4af099d262e2aa855a8b870e5c2e14989861e024a2cac435092b12542664551879615442ca4091813a01a404845318a8614c20c6c0610319161e202834089f3161c27c495b89d2256a4c3c19108fd0b3e14b82ce86d7040c08741ab895e0daa0a2c1ab028a07ea4c2c11f07a5260e21b8164930311e423a841884c30974130497f85260d2a4bec42b12990f160868490864f0bbc1934291878a0a42169c2ab05a611f24b3c451120d12464b3819f092125ee2c8858084c3098415589798ac6164a0f9c13b03e502160d48085039501de03b8075094525de0d581450401014602884f68a271574289497392e602024bac63d066618fa4b9c54f0a1925c6206841702c125be21a896d8962132a4b5c06901010f3e1e7811292d30c8404b450980d60202028c509010100be017805092cf067c0ef81bc92cb0ccc3954963894e12a434b47c5898e13143a040158026005c00a87c492c31aa4255873092430504490895486070b8c181495f844e112c2164937833e24da4a0c423128107d60d0820303e9257614482ae92b7139c3a64925845e24924acc3330e5d255e1d982aa92ab10d4266495388b2130c13783dc92a3043425483ca929f10140fc492784560d1e49383470999253625884cc8b4f086c09e85a6929704fc0b14949827e10624a3c0b303ed251608681bc92870b9419e494184ba0f3248ec4bd01ea0edc48e493f8512168249ec295083113ce27984069277100419d4935845224d249cc4bd0e6d24de1de84bb0b491b7e10b86de811b1134046493582862392499c04b089a05b2498c1a3091524be025844d05750c5647f8314925b023c25e838f85c60e3a495c41702c524a604784bd0666247229bc08f097a2472248c53709210d1e204840f068d249e249849909be104c0fd492588ba050c1a3491f834a072a3d0c81101c61e8248dc4350995245e149836706a123ae0d284a286f70dec20688ea921b12fc22b84dc920b08a447841af895616920a3c005035d02f605e81469203108c19984a705c60d742b8c25d06020aac2b0857091ff15e42cc48fd886212b42654361895e0d82297c25d0a5d00de01b804e91ef050410048f5869e15fa478c14303f516c621185b08a5f0d6c29783c891df172c48183c8916f097419982e3094e22da476c03700a1168e1ac82890b452316116889f88ba138a41bc1a103f10d861b084ce902b0c042b985928fe710cc1b284ca85730b5415c45c58ace16022e1c45b120d0dae219836b0995170621984d08b7f10cc1b784ca8b770a2419d45b985ca16de146833a8a5f0c042b7857e85e301cc04a418d89f214bc0c6429985320c9c17880948b63097413045ab827a07e22d4c45b09b9023609c858e8117022c046824509d90f2614483c8855b131c156414f884a053a07cc4c901f115f610b857c82df0ef40b745a78992231215cc4450571168e26385aa8b3b110447b458d886e24122c4c21511d90f2626388fe84c30eec1e4407f802601fa12fc01704bd010600b82608023004402040938036024a048c01b0121013600c804c8107004c041408180260202134c01f04d109ae00f826a87af0ef41eb456d8b8a15b22a8c5c50b1914de2a885368af316242bc45738b1215ca2b1c5890ac5145e2c485168b1f16c448b45338b7e14ca2b7c5bf0add155e2df858e8a9f153c2ab455d8a9e15722c3c5870b3914be2c3852e8003170c00045558b861552122c5c1048912462dd84908b3316e4248457b8b6e1242203c5a9080d14062d3840689ff168c20340278a02009a27cc4ff004d13de27c802689db13dc013400189da000226bc25d0846129c157803f02ca042c1e641f3899207ca0fcc4c903f107d626481f483ef13240fb442d898a135a19fc4c7067d0d0e26383428677) (ReplayFast.packedGroup 6 0x22c08a873f122e080c24d89568237045439f85490a8e159c1a782bb071e1c4c1af872e8117188408a873f027a086c0a585490a52022c1c989dd0b86243421c87230e92012c0b8811d0d89022e0a58547069e14ec2a485670a52188410d813d022a1cfc2ee85db0e6e07ec4ef8723089a012c499892f02e21c4c08c808b0e92115c1e98265023624e4362411b8e6e0df42a3834f035605ca045c1250096113425c82670236022a0fdc4bf0d8a1d2408e84ea8297188410d813d0992045439f814b0e9212fc48689df06e21c8c226804b03f61c4c16a834313fa0fc43a241fb822a170439f414b82961b120b9c72f12b20c4a045c381057a0afc16c828f0516022c18c831705d20cd4276414b888e188410d813d022a1cfc08e858901622724391804b02e2149c295853b0ad213ac497873702e61c4a08ac11506de1c4c1b6872f06aa15843a6837713d5045647e87451262045436e89f10d4e043410383c70296133c257872f06ae045c43741158ac21d341bb85dd0bb623f43a281150cd604e44f886a70952133c257872f055e26fa08ac9f1028623f43a2814b0ac21a9c08681150452256c37d411591fa15843a68415028a07ec08a849910e616fc1ac871293d7235427c87448ac3242c474872f06ae27ac38983c90b021584503873712b214bc4fc4a078e261cbc2e18723133e27e646a874493d70dd41b987230b861cda4dfc8e90e25128622384a0926327cc32244eb842e24c2168c45b05a1105636282250c41080e10189a10d4d0a7625c84ea835312c420a829d035122f6103899c8d4b12cc21644dd89360d2426e41af85ca06ba2e4c3bb13d5163e1dd84c9027627e22c1c3bb08460a1c28044a1842a1a9408e85c902d5062609c818911790cf625085c7067e0cf41fe8487085913ae2228582891f238c1efc3d304f20f7a1f6c3bb07d90636264818c8427084c4df418d871602cc146858f0a9216040c685a681f7086c1c080fb01fa03da1a1c3bb084613ac15d40fb843602cc14680f701f615242c08a06831b123c1a140fb81f6012c226828d043604f426483bb0a52163c046893302e21074092818c81ef02cc14680f70a2a240c4608a078686123c2d5408d877602324a5c42f12951c7e1c0871e811b1094046430386660c0a502c37909f1274632a82190cad234612e88d08b1f04f44e843ed84ba108c1ae83ec860b0b9412e835b06090fb616a88d0855f0a241ad82e50846097426283bb078a0f2429785810afe16442b0858f0ade16c415782ab08860c14097805f01520fb2197c49709260cba501c3e70c3d16f620e835704ba0a241e482db0b7924a61bc8928862b0b8c199831492f70f9c0b749578cd6236437d43158992068c04784bd062900fe172803e88ef11dc20c44f9879216042b0828904ba108c4ab852e87db13e41f643c5879225ec4a04353852e0e541a5429386d213420b9c29306a5041e0838173023d0c2610483c484b7096c03e830894030a242c7452d8a5a0dac1ef4941894e25022d8c4a70b6125462128950933f108c4cf49bb885626ec48a49d7881213324e5c4bf13ad237e09e89cb0d49138626e88df09c127fe10b81f8933f09744cf48d1850e23424cfc2d5133d13ae14384ea93fb115c1ef89d7023209940b882bd0ad214aa1a0c21706811a960d186a4938f10d427a494f9182240c4a74987885e11544c3493d88a624f24a7c94f0685233e264813b0842163a1c4c9c70712233a1f0c44f07c127ee21584f4938f11241c4842c82bb04fc0c0415782ae057420c417584aa05d412843dd87e6130c227826d07b90c061dd825d0601104620889dc88bf117c4a449c3834607e22c3c45113850d060d184c70166271c1a0858693930e5414b89c913bd27be22789ee938710bc214c19508fe0a0c4e143db89260f6a1f0c42907de0f824e9c4c111b11fce1b489b486cb0a4c1b287f3092e0d2a127c42b129a06540f5824e87c3274c1f049af885612b44d744ed848a13b24f7c42913dd0c9e1c983268b0f161c0fc49c7842e068c05989c693f3109428049f786aa23f24fac51f02a124660c9891891df0e34477895e93e710d426845a58b4a15fc19d45438a86162a4f8c4b1099d27be1f7847e93a30a344e841638826058a1e8c42907a127b6217816293d710742c749e986d226ca4f3c4b112a925be1b4896e882310441a949e18726259a4cdc9e111be2772265c42b099502f61b480bc86a70bbc1c9835288b3266c20889dc882f105c1a8426f84de130c22c8984935f113c4d748bd877a111c08e88bc935f0fbc4d783d092bb083c4ae42d3884609741448451085624541b883c90b0216442b082d30b61279613f827b08f90b4e1f282d293c713c41e445c186ca170249dc9031275233e46785b6921f115448749b788aa26da4f0c4c1072613824efc3950b51268621989a093bb0e4c48349db8a9a250a269c191027e134a4ecc22f11e127561ab89d493af115c1ee4949886a16544a448d191a2267a4eac3750b7114be172852e93a709cc1e841a98352128a47dc2e311f500fe12e803e93a311342c7473d8c821cf408e859c864f130419349cf8026005c18248fb877a23ea4aec0b30f2a10062a681f4807f0c14200807d007e0352180c3010ae61662200c35b12b90d062a383410802169247dc4b90b490f5e0b588fb07ad))) (q (ReplayFast.packedGroup 6 0x4342128153124e04a41b7871482530b94144825d12820f140948593074205b62b182aa82a7249c398412984ba20544a040118022012649386468023249c3a38927021a00440588049131a13443988433079a1c52024c0bd124e1d02008c8c9041625dc4888425021a12a41dd89b3017a249c3a0808b0bbe19b436386250f8a04e4220818b0aa2067c20b874b0e4a09bc39c82e7097a023c1c3848b0af6149429c85750b221484250859d02da076c18c83cb02a60044094804903c60aa4282430d87de0f42180c9630d4212ac395407193260d44038808685bb10ac228847c839307240d3811e855f08044bb849f035a24f214dc3fd07f216920cec19d06ee278a148c06d061a102a0cec4e5011626cc1b683770ba21394045829112fa10ac0ce84430b261cb434b829b032616d44f783e50e562544214863c853706741bb85d10cc2112c45c842c852306741b684e70dd50676273837711aa0a6c0c2842b099a12c4252819d01620d5416e82af05ca0ddc25b83ff0712244414842af86ee174422186c30d56175418082ae85bb06141728377067a12dc1b788d505b90cf621584cd094a1744262842d07f216640d081a3096506760ce837709120d5419e856b05ca061421584cd094a273c157429b853611741b786e4855f17440c2836f055d0ffe2e884c5096e10b41fc844b0b32067c32442af88561334252849311aa13941bb82af085a12dc16ec6c108ba1ad2157c3ff08960aba0cec43d05ca0d540ce8389096e13aa0cec5d1087a0ddc2448355128615fc27584b7085a0fe40ce829189ce0ddc46a81850d9e1b2c36c819308ba0b74366419d896e139427382e506ee131446a829109da12e44828935033a06bc25a44ed828610ac4be84cd09de12941148599033e1a22148c14309ce10cc14884ef04521b9a275c6ab0603139427386c5028610ac18086ae855f26bc2e9865d055e199a244c43d06ee17442218489089610b425b86c289130ddc22186db0cd213940a184e70e921be421583008887110c352443d8a9612241ff843d03f206840d184b3011512e637a845d0dc512d634f845d0d1912ce21584cd096219da244c3770ba2152c21684e7091212cc25b81f902761b0c0c2862f0d5e10a6215844f085100ce01980448943131c500449b92f222fa24ac9d104460874355448b877612a40cf85b2862b0df418a42d3894e0b4a0d7c4c7035d03de10d80f689070d5c502445d86ae13e216cc13b05b106f610381bc860b129c1824449870e14da1e6c423079905c61ca8170888b12c448f443b896223aa042c4b10109072625881c8839b12c40e641cb8962072a1e7c4b1079d105e26384f28427131c109432b887622d2166c493092e0caa15cc5a30b8a0ae2164c2cd0592106218fc31f0131105630983330c29104e1bf83750c31102e06d809288070ccc36941058962091c0e381cb020a04421f8c409082605921efc3df07660edc3dd43df8fce0ee43de438f827a12821b3c4a912890d8e07c88e713a90a7608e829c86bf10ac228847e869b10ac24142d386b60b4a171c42505c50cd614688f313a90c5e103810d04ba21a2189c4f10b1d0c0611484ee85eb0b9c47f853685df20b40dd883885d322ac45882fd0fd10b8e1dd859f0a3a054216cc951040e27d2168c25d117d09862118260857f05e401b407f80d601fa15ec01d025213da0f6c24d03d90aee125810080ff029403f429b89ce1bda147c3e701150a2e283851901fd076625d8447042a0762138c9510a8607ca02ec40b0929014602e8050837b0684254813b021a054429a81bc840706dc0dc886e83eb07d41dc83b7115907ee274808a83eb21341d988488353029407f418589ca022a0b9c2ef12fd05c614b82d0829701bc04a411589ca13a437f40fd81fa089411185ea81fb195411385fc81eb03d430b83830e8103d61bb83790c49022e04586dd022a02f439f408b937e242c39781150e7e0da404580f50e9a132408a873f118623f44f987230e8a1914224813b07d903e61ae899e81eb045439f83690e6e242c39782e312b2022c3a684b5099223f43a289f10d4e06844df84a706ba0c02045c1150e7e022c33580f5072a272444f80b101f903d631081150e7e022c335845d13ba1cdc1be86c5011e24e40d182170e4603d408c848b0a7a14e429f855f118215e414e838f0e921cbc25f8957041a271c32240f58e46045439f808b0cd611744ee87370c421b1404780f9008e03d405880dd02960d9c1b1871305c20cdc4ac82d50132203a0a5c723022a1cfc22e89dd0e6e1884362808f029608b437d8171122e0d341a8871305c2136414d82d507be06a43a482710d4e07a413381df112905c617a82ed01360cdc4ac81010fed052e22e84df030a126c20b40f58c42045439f808b0cd611744ee873706fa1b1404789390346085c07e8577030a1d2409b826703f2151c2a5834f0a2e0c5c1db80f481fb188408a873f011619ac22e89dd0e6e0df4362808f042e08b437d80fd01ea145446081f502370da44ce40f981f204ec32284030c42045439f808b0cd611744ee873706fa1b144e3872f062a12ac4b786a681f31c8c045866b08ba03e42228749097e0f7a07cc621022a1cfc045866b08ba277439b86c5011e068c10b837d01f202c439189390992046c158814b0e260d0c4fc414b8162) (q (ReplayFast.packedGroup 6 0x32c4f643fb8c2e1c3424d873a861b10bc1fd40358932252c0c88455005e00d40ae81cf061a105a1f1c41900720f8a14cc275053111ce21f84410cbd05ee09e85a7091a128202ec05d02f504b602e812c873b01741ce429780ba0a5a0acc05d02b1055e02e8156801f017400741e380ba078a019c05d006510ee02e890e883301744db440b80ba10ea0e0c05d038101de02e807687f7017447043f980ba10621eec05d09450c9620588d282f304f409c85e081d305e43c980e901ce1e120bcc7a1109d037e075817901bd087e26a821e807b0d5c01e42f5834627fa14dc37d125909664e9899a806b00d412c40af815e147a01fc4a7007d051e25e82f482530fec14d403d894e04a2005c03d001501e603c8146808b000c02242ef858a2642090c3250131015e19b8056803b0f740904019803a0064244879b076a1e72096c47308ed049e09a8127025a2162164c2ef07f105ee0bd82c8843b088c10e85f489e71414451846b11090ace15984f31012075443c418b8c82062c33242b389e6074c0e8880084b30acc12c4537896e1aba295c7a90f96075c3eb41df83be1a5a28fc0a701561ef228ec47d0f8606d43eb41638b2a058a0efc1df0dd513e63f181b910d9058e0a0843502c613e420c42d58e160b5438d41df83be1aea0aac10d084a055228cc1e91121145e48185a289ef0b840fa449589720044370445f88be051414a448b8de61a740ef86be88f30eec468440b8b9a172c49d81ae869310ac45d421183be067c10889a8851711540c889c080f701ec1a4405988161c2201dc03b00b1037e06f828a88eb1a5c199869a80bf017c23c42ef876e0bba02fc05f08e911e602f884f074e211a207c3b7081d0d3608a834c88eb0ecc1d1884a881f0e8c40d42ef8766205a0adc1b105de122c0ad8005021d102e199870681bf102c06f80db1019102e41080e50fd90a5e23a8296873b2604170415782ae057a1cdc15b02bd0b7e4f98196852f11e40ca803281ff027c07f405780ae0e6c1cf4229881e102a06bc0d70451015e02b81f484531b1436f862281af1b1410c82250c05015e47480568173224443d81d51015015e16f82e1052e02e406b89f100e1013602b804c817302e448589f313e212520c1c6610666198a0a1c1430452060a16fc1f505be0e741cf441388261bba265c9b3097304540454495810e00c2209c3330dd507d620981f4873f0e7c24a449b84ba12e224ac49507460ea44264413875e0ec41d58846873f0e7c209449591660edc428441387560ec4427440f87560ec4420440b914a0edc421434d8996022a12dc453069906fe0df872906b21c1a0dfc35706ba1c32039c8bf04b606fa007c05b000e01cc007438b86c6190a1c1c4e90c11095e12b826a85571394312424180da0902148c35b070509be05682908483027c20540f7871603da01fc423007d06261088188843f089c10f82aa847b08f4137849a847b09bc209421b847a086c370423d892a19b20bfc409081e05fa11dc41d0842190a0afc111022d03ce11e823a81df057c07940e181c203ba11dc23b048112ce25984f68a0b11a4237888a86930d244e244b38a0a1f440da87c0847f242c19b40eb81d608fc06e84b2847f1e2c06d8782847708fc11d88348a0f08b40cb417982f2014a25cc78f0972037406d878081d71fd43c880eb102d0a2e42287f501da205a0afc28b02be1e1a088c1cb0222071a077c7f910a603bc40e450589ee06ec0db885a82bf039c3d1415982b2057c20c44f9881a24aa0b1c40902c513de42e888103721f4a279c805111a075c43b44ef8be2181410385e485df0bbc3da87b7036a1ee2276c4ef09da1f840dc886a89df13b40db81b50f8d13b643187d90376223a005c29f000f001c00544eb87ce1b0a070c4eb01b6038440944eb8fe2039c41444df9406187218ec31d07a505261f382d880b301640a444b98f12038c3f5400f934e003a1a0c3190ffa06ec40242ef85de06dc0dc882e863306dc0dc87fe817f0b9c1a0405f87520c6202dc00500b3002405f405580b6015402f80590ee901563bc80550f21016e02d806300ae1dda25ac4e50c8d08f611e82408967038c3f641cd882e236c0e6428b81d2038c409404d8516013224fc32501350216042809489370de438f441388261842245c15b0089122600e80190f1911f60db81bb10c1110e35f808b0e7a19921ffc08b05b60b5c38243fd87fa0ffa21ec0cf099d0e261ab838888670d6449f442d921a1b6a200c49d0932275c26f420f841e168405984008393268c0e44429821a054428f8940882f042409043ff90360ee441243fd874e0ea440b43f990460ee440c43d18cde068c33c43cb879620f41d9883a87970ee41db889687130de405989db128d0e0e25388cb0f29051e0a380be81f303e412e849a86ff04ec4e1433d894e12ac351431987720edc45742ab8cb217a4112864a8437085410d85fe85531394008426f86fe0ddc1c1860c83c705ec01c8418834f219c44681b90fbd04460d381108023249c0f180110d51078e46a80bd124e268448581db8e8e1c54398874101ea1172008c8d50021054e3ef87d503a21f32024c3790b7900464938747002223a44938715138e249c05e8741051210d40a0873106b6135c2c080f50791004605e89270e82249c3a3801106da00441aa84a90092) (ReplayFast.packedGroup 6 0x8ac0c385eb0a0e006423d8033024612fc13a896a8067273430f838f12fa13ba00cc007002a006419b8415045a08ac2f58047048e092c12184ef039200c40078047000e082c0c3822d0bd6006430a84bd027a0f9401d861f0066141a029c27907a500ee223811d07ad00c64e6861f023a21f41dc883080330054003800f045a170c283896713c20dc430b86130bd613241ab82e50c1e17942db828d0b02023446a861c802b08b44e389fb032d002e22d80ef072a0b3a003c00f008e068c116824b030e082c0ac80590b86001c005890b002a241c1b88019032a26cc4be835511d200c434e80e1040e190200cc05904960564005822d001e242c00a890706e2001c09e88d50b86011c0d184c9030e082c00c81f506aa23a4018808b0e3a1c34394873b08e60fb2018c13d0166169c2a4854b0a5213c44998030803323a4170401589820052005c90b02b201640078007027a23542e184c1008e08b41158187041623a414080190162016c0058589023e15242a580450a5213c403d893305ba065c4f389f302260d5406583f1120e0dc438e80318866250c380401980b2170c12588e9050200640a580df050a0b741ff401982b201642e1824b001e13044748281000e04f446a8047048e00c408280d506aa0e6c00c8371063e037c1dc815b0d3a15f407b82e50d25006648a83fd01661a7416a84ec800f08b400781590032001c198890b0032235447486610cca19741488666803302cc332400780b213040ac8247045a08ac12580790ab2001c00ac4db0532017a003c8d50b86242c00382c90506005412a881d076e209a00ac32911d20a5c13a80d502960b32003c65f11aa014c00388e90016098c03d801505c20e740ca803a802b235400c81f50796032406580af02ae005402a82dd024e022c12a84fd05ae1fa428584ed05d2020a03dc3f7032a00ec09640798b86130422b807904da0f4a03cc175020e0034002805b059223a414f839c80b308b402c89b305bd0166125822d02de08ac123800f02b208fc48588d5008e068c105835511d20374058825100b6032408f810500f2060c02c85ab0a9613c421981790e6501e603c8909016202e407484d900f60f742528171017e1c242198585119a162433141718e661a740478807036e1eba082c8d513ce041206ec09902e202cc399808f06fa03740bcc3330e51037640887f701ba0ee43c282c5101d05c60d181710fde206404780e70e661c24393845d0e6905c6164827b0306103c02c85ab1362152c278843307f61ca20b7c24b02b20e64474890b066e017c4dd82e082b3092c0ac8393072a17041b0833713d20da427b415991d203bc4dd815904960b840b7836908b105be11f805e82b3116c0b88275059d03be11682bf1392014a075c45b139213741a940e18cca237c38e40bf897a02fa03bc90b0c79012e03b8094808f011c4f4822d001e011c0ca822b030e082c46a8329136625f424984af06aa23a4070804b0bf617dc16985f881c3194435e86b90c5a19cc359813d0137081c214404b922a0dc404d8585119a012c329864d05a6193a04dc0b30866250c358404b827a02cc2d3883707a219d41698670808f1b14105824b045a091c0078047083a012a023c04700972354360404787761b1426485fd0caa04f422080470b861adc0c6838100961afc1a185c10d69011e3628655088217f40c38047013623a435a409b85b611c42d785ad0aae240c2d884330d760d8435f40478d8a195422085fd030e0f9423484eb121a115c25f816f139a04640ba81c911f2002433b85250136068446085ab01620bbc075400f8456003c3554045921a115c18e403387e62732007c22d0456061c105800f092612fc36d80330bd2235419489550c02180c0bc832a8067003c24983290456003c25f86db09b2091c125803311aa0fdc022828f05961b5a022c0e104a203ba019c00f09820262007c8d50456003c48686db0b52082c125822d008e00cc0c386050cae1b6404586cf009625ea007c24b0456011c0a584db11d200c41b48045086a003c06a82c302b10b2e1f386d88587025404c85c3058501160a582f1008a0252018c9f3006100ce0a581950065011602280d48067114421588e9006627a400780d4808f08b4115824b008e1b6c46a86d9059627ec36888e90d9a27a416986d48597181422b808b07aa170c4ee82cb0d9e016c16b82ef01bd0f5604586d3047e023c47486cd05b60bbc40783b70fe90bbe141827513950b2e13689a482df014c02782cb000a2612023c22d0456195c1ea85590456092c0c3820b023a181446a86d9008e0bbc0ca897d02de18c408b867b021a20aa177c3d507ee0a3c21d416f8db206544be8631022e19ec08687fb01c61e5a023c22d030e082c023805302de170c2d483e5051e0bbc16e443b823a05bc41980e310050e1610489b90a6a0d9a192c1290649051e230836d02861c240fd86e50e2a1c1c46a870f0776129c49386cd0c160c5435a414382861c1c25783290309050e35a870909ca050c1c282f9098a022c4be88d50d1e0c04387819f06660eec0a3860a8287022c4f4870c8073050c48c803908750e2609d81a1040e0e221f7c44f07de14b21afc425021a15241f28521118e0d7a16ac2d505b60b5c38142558cce0a3c334425184a20afc12a441991ea112220bc14111ee)))) (q (q (ReplayFast.packedGroup 6 0x11743484043808625f401c803100a9010e02180310dd6139c39840438062002c46a86eb03be249402186bb033e18f439583850cc100ee0cf8384807300c427486ea80630aa4029808b006223544d9836f085600e44be800b0022249c01d870d01ea185c320873b0cca0b44225858b0b8e234c35f403191aa26cc1b78355085600e44be801106ee00ec018819d08ba199c113861c8063004430580310d69014e008890b0e52002c1bb88e90e0e0d64045832911aa126448286130e56198431e83bb0c6e112c09c84a10b02173c2dd848712bd00c61c68030809708b44da400f801e1aac02586cf0c0a016446284e10926017c36a8289099e0e1c173830b06aa0db419d80530831017e1b480ea80b30e5436a85a30afe0d3c494890b0da1012e02580590c09012e15a804b001e15b41b083690da223f445b86d880b30ad402586ab001e15d414d83610da1012e36786d5001e0c2c15c86db07322432007c6d30b860964485800d91aa1b5436786d106c61b62005c435129a27cc006800f124e050400584610096276410080cb0332058a025c4350659003e00584e5001d00d64a1833f05121c1a007c00d00220454005400d801e003401a843505261d0201ac00f001a271c39889f306de0d54007800d0016271c4b0871505b600be02e8058801f27cc4e38035001610d41b78369001e1ca438384c705121b4402386eb0342133446a84930e5623643308441027a17242a485a70c25003e1b4836f006a002c023800f0e1a1b940a385d70bb21b344e985c311aa1974382860b01f61c3a007c4ab06d20d5400582db005e1b5414488d50db216f40078371085900be255836906aa271c00584c912aa2354249802f0de61cec46c83bb0cca110409e83ed0e3a170c0258616805f0b6c20f846100ba1bdc03c88d9005e110402f40798b46275439a85c30e41017e2c08585119a05ec30e405d88ba0e8c022405b877609740b6850080af170c025c6bf062a1cca01ac4e9001500be144866704c20d8c02283e504aa197c4a98182801f0f9c130400d89ca002e0458435001613540068195065226cc1278499082e016a006c00b09aa022c4e38435001a115409f8949129601e405e800f00be01ec01782af052a032c061804b1236015c02e82c7065d00be05e819108aa25244b8894b027e00d40178417030223f40e7407b832211544a4897108be00d44784079832211544a48971027e10d4119891307c6236c1f98480801b002c04589c7136623a41b484e70a6e182437286f30dd623bc32d400b8116271c21a800b00f226f422889e713d226cc19488d5137623a424c83710b0e07a403d823112420c3446b80bb018a03240858113001a0a7c2e182c1066e0f7c1e582430dee1bac0db848b078a19fa03dc98705060a2a03cc4350dfe0654194824f0022016e11b8455027e16d448c8161079e078c025400b811627a411c808b138e10d400589bd08a2279c4d9832911aa26ec47481e90932016c1188921061a235c05d80c50192010c089800d053e170c160833707be0f2c0db824280b706444a580d101e5002e46a8239138e016c02f800b03b5017e0a0843511ca25b40d282350322105a02dc9c70e821cc4312835706f20b9421a86c70e8e1b84059857d128604dc202813d0b0219b426b84d30e29016646a874680ab07ec3744005800a15da022c4230089014e20186d0809b12ac47d404b885e06440ae810302c1011e0b380430cf617c446a86a109ea1a5c01d86a9008e0da41b7869d0d1e02cc148836308ea170c34a404782ce134201dc16700760a4c34e404585ca0a242b84043808602f434e40438086004401dc03b02ce13d4474804480871a2402184e70d51011634b819d0d1d010e3448167017a13d4474869d11aa133434b868f0d42124c16981fa807717c41128676806702cc219854d06fd00c625582e5096e067c192401980960c8c04c401580de025c4d5831b0381002e4e3800b002a05142b2804306de0aec06c4015810e003e0d680b711ed002e0218141135a260a003c3c90afe15bc1e281bb0609001600a8007008e003c116820b000a002c2e1823e801717ac11c81870c1e002c30f84bf003204640228336803317ac226813d030e05ac2928903118216240588613047e10444ea86168017113409e81a3077a12ec08e81d9007605ac09a85270a4a14ec2cb88c103ba0a742c480a100da185404980b10822144430b85410c2606bc0f24005801e001c00a822d0bd604f400c80470496061c1058033000a156430f84bb088e047401d816b07ca149c292859712060f64132805f03ea00c41b88355082a170c19386130c1e16e430b4005845a0064123824b121a115c02681751346041c0068005001627cc21a816507f2010c1a2829e80170134125824702ea0424004800d045a041c4d18119121a0dc4105800f008e001c00a8019006617ac09e81950346061c2e1800b0c2a0bdc30b84bd11ba07d417384a501160d542c6812902d6051c28b8524809b12fc22b8053139900ce0ca81870066013430f8283139901362f5813d034608e425d8447023a07640b585270a4a14ec2cb88c103ba0f642c48089014202c402a82b50b86272430a84150c2e0c4441880b510fe01344d8879c80ab099417084370c1e099c30a82cd099900ce17781228033001c023800f045a) (q (ReplayFast.packedGroup 6 0x4e00480130442085c32b40138c0a08542f540098012093412581870326063c0098017002a085c00c880505e20264488802a8033022407882b302ee1e7a00ac18511aa004400a8047055615dc30e86050bca137c16c4015802a17ba00bc24d0496021400d82b28027063c12680170012000c00980470376063c1268019042e2354008802b0132045c1a081d701e221540bb87988033063c00884ee802b180c2f181bd0c35004e0c981848013000c12680090326004c0db8015088a004411284e50bdd005612680090006004c0db801511b212740e58046802b09340048003002606dc0c78015002f23540884015802a089410b867c802b17b410c85f2802700240c9801305e2026448889d30056035c10b82aa8027000c0e9824d04960acc00d80210682011a004c1d103a6000c126824b002606c40db81b900120c644d182b280130254004811f003a215a009c24d0026111402340138026085410b85e709620052009c24d0496195c11082230bda181c20081ca8007009c125801705e2025403a81fd00060264009824d0032054c0e887b303e200ac02780250cad00ae0c989d301ae00a627286e0804f092c00b82f1012a01d40fe8009049a021404c80130032054c3d887cb03e2009c32b8193031e274c08780d70f7e13940da867c804f0884302402583a205a43bf4013849a092c00b8095010a00240238013003b002c0874019849a092c012801705e2092c08381ff01320254004811f003a274c06b84e50c4a085c3704017849a092c00b801b004200640138087008d009e016824d0496005c0138019020e074c01487db05021f6401583af018a1f72016c24d0496005c00d8021004e006408380470756021c0e980290fba0314015c1ff0f6607c4302402983a603b407887b30efe05dc01b4027849a092c012c01b0042008e00980468043268c0c7836a803709340e481c7031e235447140198faa1f7c0e987aa802f14ac00b87cf03aa1eb200bc1d303a21e9a00ac9550652065a009c51d034d0006000876704f600043b3808d07661daa000c3bf0776004c00b876d00c6097c3a98019002e1db41dd83bf0026010417d876f00c61d4c0008755077a03243ab806d019e1d6400a801b1312144c010401b84ea1da200bc0170045005600080150ea9005e00b875300260efc1dd804104be0bfc153876f0e9e03441dc8758802f0efc1dd801304be005c01140198ed6005e15382a50e9e034c3b7401581b6038c07387570ea223b43b8401380261d6400c876d004a00ac3a980170a9e004c3ac80290aaa146c000875500360054013802d0ebe04c409587630eb6070c0f3823901fd00b60008755003600542a78017004e00643b6855505021dac0168751050a1dcc15e812f0eba1d6c0bb89a2805b00643b685530a8a00b413b8768805b0efc1de80608057005c2a780130eb200643b685550a36154c2878545077e0ef4016802b0ea20a043b582770ed2018615b8268805b004c0128758805700043aa80290122143400d8015004e00ac3af802d0eca0afc3ab807f035206c40f0823903de1d8a016c0010eaa02440eb875d02ee0a144d18773025e1d6a015c133050a1dca014c0010eaa006c00a80db01c603943ab87510eca0afc3af8061004e0494095875d0eb6040c0be811e8033004c3ac854f0a1a00043aa80190ea601a417e808080430c3c12b4019802e154c009875900321d5c009875901920eb43b740198a1e00043aa801b07820efc120806d04de0c3c12287710ed200b4015875113321d3a009c553002e0064010876d05fa004c3a9402180320be42a98545077a09dc3b4899704ad00662a7850d00021d5400c80290ea500662a98017002700043aa801b07820efc06680c10e9e1d5c015806d0489000604982f10eae01ac0098767002a0ef404c830b0002156c12b876906421db417e897300c5000601082f10eae01ac0098767002e0f041df855500c61db419080190ed20bfc00f876f000200ac068874e80431d640a5875300261d9c1de80210eda0e9417e80630ee2154c2a785450a1a1424040875700ce242424f830b04ae1da2010c31f012d004e009827f0ee5004e04c830b02961d4c009806f0ebe09ec3b58065077e0ef41dd813308da00841f4876d0b360e842a2877104d604843b4409787521dc2037c27b00dd024e0a58752811b09f43b6406f811a1d8c1df83bd04fe09cc3b9876900de26542cd408d84fa02340f68758811b1db41da876a80df0ef41dd813507d5018e1df83bb05fa0102010c3210ed2007c00a855d00410096031802385021daa010c3bf077a0c2c190826b0ed100661df83bb0081005600c8759013e1d54052875300de02ac3b180ad0eda0efc1de83bb131e00544b4830b05f20c1c3b4898b0ecd006600c82f10eaa02740608752803300643b180a701421d4c0a5875480331d5c0108753013a1d54054876d03d612c400c4021804a008c01083c1077e033c066876f0e9e00ac0a58755014601b43b682450a06071413e8766810f1ea40da87a4810723f43a3407b86de26ca03cc4c706690176474805280b30d6c02a405380161c540298730807b0434211803c80ab01741d3845c807f04341ad82d1079a164c05885630ae600fa029c6470846014c086803c80a71a640298691078e0cf41ad852f074e0112029c3a30d32) (ReplayFast.packedGroup 6 0x15240d580050dc90026274833911d2242c37288d5007216f437b4007801e195a002c5210b220eec09d8207117e25440a8815508ca0a8c467400391d2002c48588d5002600940048047022e000c045842b001a0ca4229849313ca001400882070c7218f432182d3000e0ddc00d401191d2002c48588d5002600940048047022e000c045842b001a114c4f28005034206fc00887070c7a0a2409d80210c250046474800b1216235400980250012011c08b8003011610ac006845313ca00141808011005e190a008c1bf0016015431c80270c150016394870d0c820c5c39d4003801623540018009022e011c0128013121623a400287290e1a190439d813b040e00a40c38428800b002446a890b11d21394002802b0e6100160128009008e0064103813b000a06840088013121623a40df88d50b8600b400a82890041001623080250026242c00588e905c20ffc002402b80361d1a00cc8d512160024180801311d206fc005802b0c71002646a890b001623a44be894d0116102401880090c7218f432182db094e16f400c837106ee25d44838646806325f404588e900261c3416d803112161ca446a873b094e0eec012861709ca015c3a0400992fa022c00988d5121623a4004802c8063022c01280131216002c47482e1000900b630586130c3a0a2416d8363120216f430786150b8603d2004c0250276004c48588e9037e02cc1bc80350b0a233417a86b5004a02cc09d890b11d20de400981bf006a161446682f512fa022c46a86bb0b7a1b02001c0250026242c00588e900061ca40198706800723a400588d500260094001801f001200b402384ef040e18e43208379000d00b6474800b11aa004c0128011019e000c00f890b037e25f44a6808b081200b431c864100921792016c08b094e0eec018870d0c2e1afc12e82db062a085c0a787330a4613943a0802d13a6110a018c13b094e00c402a860a80630b941bc857d0b7a1ad200fc0310e1d000e001801f08560034229847f0506096a017c3890c39007e00880cf0006009400988d51216002c474808b09ca007c4a6840903b600b41fb84f305c209ec2e1801502220734124817f09c60dc4018802f0e5200ce03b8613002e1aea018c6430e76187400b86c0805f16f412e818b110500b62bb84bf0492123c0e3401f8116000c00888d50016011c00f84f3050a00b41d9846f110d00b646a808b00160044023801f022e033c0f584ec803f031406780d1000609ec13a82810506045c00f81eb0965007e23588710fca207c44d889d114e1df409580a900d6007c17e80508023004c48588e9037e009446a8009001626cc4f8808b06020044001802d111211bc23588a1050622a2016c8bd09de18e4320863d0092190a008c1bf11aa004445e86390c8200ae31e80550c8500460088281045100a6086825310ba082c2358270804b242c00486d111aa1b6425388e90d9a004c02c86d4802700244f4808b004a004c367805f0051004e009802593d2022c2728369133a23544858009001623a401286d10c621b3407c86d8804b23a415a89e905c2022c16b843f06d22674485800b004a0a1c01580830e6203e4323402b86d226740d084c905261034267849706a202c41a589e901162354485800b0fe6012c1c9820b0c4e07e42a485470b920d3c395861d0d820a6c39a402586d226744f888d5001623a431c870f117a043408b886a80270da4149840d099e125c1a588e900261c141c8805f02861c52009c9e90116002c009863b00be12d2009c293081a0da4267849706a202c44ce81a1083627a404584c911aa04ec45e800103ee13942a488cd0b2214840098407004a22fc1518154804b1c8402f874680270da44ce89f113d2022c46a844108c6119c4a880130096199a002c4c911aa08ec0df80050e0a1c7438b863b0e420a2409d85bd1202016c1b8823d0e3210e44834005837e235411d843f004a0014320838b0c79001621f84c911aa04ec0158479000a0dd439d402b887e132439587290b0613c42198612800b10fc46a84790e760ab403c83bd090a00043a1814d09ca1d84002802e804b06fc38687070c721c3c1ba828d062616e2006c9e913f625f4023800d0016235401580250e3a1c5c31d803d0e41009646a800b12fa011c01287290e7603e43204025801600b431e80250c2500b646a83630c86009430e402b801623a400686390e0a182c012c97d008e009403d80278e0e0e24386402592fa011c103813b03420a8414381bf00421ca407c88d50e75003601888e9001a1b32011c20310ca06ec44940218b4215344a3401d866e0e7a00dc2f900a500661ad8044802f085c019401586de051a008c01107620ebc41f401190860ee445040038006002605e8030800700440c980030caa00444d980cf032a235412589bd03260934004821b043e0872008c0110006092c0c380150aee2354493800b0d8a011c36186ab0d82052431740158022061c009c8d5001623a448580470116139424a86470e2a1d1c398813b01350046258824d087a0042001c0130006030406789f1121613444d9840d011601c4272874100ba020a009c0030496033c4da401191aa279c088400982be044401140038012093412588d50006005c005815f0045000e0048003049a092c00588d502be071c23e80468013002400980fd0021))) (q (q (ReplayFast.packedGroup 5 0x15fc2b7803b061627ec19b81b1098e002c08b872b060225943a18303009a06cc436403b861627ec19b81b10016000c01681170e560c044b2830300fa13e428c4033877600ca01cc1fb001900de01b800c8027004c01bc1fb12fa011a009c8d5005206c40094033897a00ca006c00d001e000c344403591aa1a12006c97d0019005600186ea801b242c00489a10616000c4f888d50826006c00680150dc500361b9852f001900260148008806712a418440318006003c343402f87ea0f0a016c4ad086200b2014c029001e046a014c9e903f5009e395863d0da209c409d835f03e50096001800f0d15008e273800e803b1394319400f8006008c1b686eb06de1b94005800f06d2002400e8371079216042c882d10051008e00180310046002c0078003004a002448586eb07121822012c4a90776002c00780230276081c019819f004a007400183930c121bbc15883150a8e1bac25782ed004d008e00181b103d2002c00786cb017a23f4004800d021a00bc01a803710de008c0a687c90ef6031c49140378362045a01ac8fd001606c408b80030d9602f4004802f0016003c47e800d021a00741b8885f006a1bac1e288e90dc900d60018349033500be001802e8067000c35740258006132a00ec025003900b61f783db07c100ae26183ee803b000c0158369005a00740b986e506ba0dec375401d80560da41bd801c806323f437b402d800600ac1b4800b001e02f4365820705e6000c1b2837b11fa1b9413186eb11320032015c0030c12002c00781b100120de401683b112161bac01584ad001a043401f86e506de045c43a402b8006002448586eb0016003c2df802a805b000c3048009005a00be1ac83570dca06ac375402d86f2002c007800310a20db41b786eb00571b9401f802991aa1bda013c10d0aae14cc039402580060402010c8d50025006e00286e8803312bc001836d0699004e00986d50012139c004800309161d040058347045e1cec320866500761afa009c0030de6004c001873b040e068424586bf06ce14c4106401380161902008c0050115003e0018634801b000c37b400980061bca002c00309d200140058634800b13a41c180050de623a4372890b0dd6235424186f6800b13a4002843f017a0da436589f111fa132409d88bd008e1bdc00482870b821b92004c3bb08420b8c27f846b0aae2542002c38308c212e400284e90dce017c379400586f213a400484610dce1b2c00280b30972170c27d86ef04160b9c35781a3011e253c28a857512390016230800b0c6a04ec25c83970dde0b9c00283550afa1aba002c13b13e223f445e80470dee06841c489470dd6) (ReplayFast.packedGroup 4 0x8140fd84c10052010c394800b0c56082c309802713ee083a002c00f0002000c002868112fa006a002c007001a00144fd8029000600c437e86f10dda268426082eb0dc6102c35686c9002e1822003c00109aa139c00c8014800323a400080070012004e4be81fa800f011c0148020800300044be80108003000401180468003004c0068003000a000400786830062009426082d3006900060238013007a12ac104842705ca131c00681fb0056001c46a87350b86249400087210c3a084c3334007807a12ac14482e5098e002c00f802d005e1aac00386da805f12ac14482e5098e25742fe80070c3d007e0058029003e1b62003c427126e06242a3820d000d00ae215820900161d1c36384ad005a1d2c1de84bb0922042c01740138026011c2588003065200140fd86e2802700ac255800f05ca07ec0078209001a1c2401980010e22004c212803709ce1c5201bc5c3124a182c38282130cb900ce00784c700461c5449286b504221972015c6cd0712182a009c1b1001600ac387400d801a004c01b8039007623a44fd83730616002c019863d12ea14bc31c4033801a004c26382e7006e00e401d8033021a082418589fb066e06c400583c7022e1aec199886c807700ec47488d50e1d00ee005803b007f2354321403b8026082446a83590b46)) (q (ReplayFast.packedGroup 2 0x2c014890b000e004432082d3007d001e000800b0c790016000800b001a18fa001c0050002002c0018009001e001a004c4e70009001e314897d00390016000800b0c8d00060008007000a00643984005800a00241b6834903f50026000800d0e4e000400285c30052010c3688717002600a4394828d008e) (ReplayFast.packedGroup 0 0x23a4000800b0c72000c00284c10002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14647 : (runProg 6 (evenMask 217) (s14647,get4 s14647 0) p14647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h100 h112 h124 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s14647 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7217 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1498 u94 94) u125 125),(R u53 Z2731 53),(R Z4973 u79 79)⟩,⟨⟨(R Z462 u14 14),(R Z7633 u94 94),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u100 (R u68 Z1862 68) 100),Z2908,Z5342⟩,⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),Z2157,Z3359,Z5653⟩,⟨Z1178,(R u48 Z2410 48),Z3738,Z6909⟩⟩,⟨⟨⟨(R u4 Z145 4),Z7364,(R u4 Z145 4),(R u4 Z145 4)⟩,Z1570,(R u53 Z2757 53),(R (R (R Z5051 u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z7755 u94 94),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1924,(R u121 Z2944 121),(R (R Z5405 u60 60) u124 124)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2224,Z3531,(R (R Z5740 u60 60) u124 124)⟩,⟨(R u57 Z1242 57),(R u48 Z2459 48),Z3803,Z7028⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z7448 u94 94),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u64 Z1624 64),(R u53 Z2810 53),(R (R Z5169 u60 60) u124 124)⟩,⟨(R u78 Z679 78),Z2005,(R u121 Z3037 121),(R (R (R Z5496 u60 60) u91 91) u124 124)⟩,⟨(R u117 Z1058 117),Z2320,Z3586,(R (R Z5836 u60 60) u124 124)⟩,⟨Z1317,(R u57 (R u53 Z2525 53) 57),Z3866,Z7083⟩⟩,⟨⟨⟨(R u4 Z351 4),Z7513,(R u4 Z351 4),(R u4 Z351 4)⟩,(R Z1736 u36 36),Z2859,(R (R Z5274 u60 60) u124 124)⟩,⟨Z709,(R (R Z2080 u72 72) u112 112),(R (R Z3260 u125 125) u128 128),(R (R Z5585 u60 60) u124 124)⟩,⟨(R Z1124 u94 94),(R u126 Z2380 126),Z3675,Z6469⟩,⟨Z1396,Z2662,(R Z4907 u79 79),(R Z7131 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7248 u94 94),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1511,(R u117 Z2737 117),(R (R (R Z4988 u60 60) u79 79) u124 124)⟩,⟨⟨Z493,(R Z7648 u94 94),Z493,Z493⟩,(R u53 Z1879 53),(R u57 Z2922 57),(R (R Z5349 u60 60) u124 124)⟩,⟨(R u65 Z851 65),Z2187,Z3413,(R (R Z5677 u60 60) u124 124)⟩,⟨Z1184,Z2415,Z3763,Z6924⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7395,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1581,(R u117 Z2780 117),Z5075⟩,⟨⟨(R u4 Z561 4),(R Z7764 u94 94),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1942,(R u57 Z2955 57),(R (R Z5416 u60 60) u124 124)⟩,⟨(R u4 Z980 4),Z2237,Z3540,(R (R Z5765 u60 60) u124 124)⟩,⟨(R u121 Z1271 121),(R u64 (R u48 Z2464 48) 64),Z3809,Z7042⟩⟩,⟨⟨⟨Z289,Z7475,Z289,Z289⟩,Z1638,(R u53 Z2820 53),(R (R Z5205 u60 60) u124 124)⟩,⟨(R u78 Z685 78),Z2018,(R u57 (R u53 Z3123 53) 57),Z5517⟩,⟨Z1070,Z2334,Z3594,(R (R Z5863 u60 60) u124 124)⟩,⟨(R Z1336 u94 94),Z2581,Z3881,Z7091⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7523 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1788 u36 36),(R u64 Z2876 64),(R (R Z5304 u60 60) u124 124)⟩,⟨Z714,(R u57 Z2099 57),(R u64 (R u48 Z3284 48) 64),Z5613⟩,⟨Z1146,(R u126 (R u78 Z2384 78) 126),Z3686,(R Z6541 u94 94)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R Z2689 u36 36),(R Z4923 u79 79),Z7161⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7284,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1558,(R u117 Z2744 117),(R Z5011 u79 79)⟩,⟨⟨Z514,(R Z7692 u94 94),Z514,Z514⟩,(R u117 Z1900 117),(R u57 Z2929 57),Z5362⟩,⟨(R (R Z913 u66 66) u84 84),Z2207,Z3428,(R (R Z5699 u60 60) u124 124)⟩,⟨Z1212,Z2438,Z3780,Z6940⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7418,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R Z1600 u79 79) u91 91),(R u126 (R u117 Z2784 117) 126),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z599,Z7835,Z599,Z599⟩,Z1950,(R u126 (R u121 Z2979 121) 126),(R Z5444 u91 91)⟩,⟨(R u4 Z987 4),Z2242,Z3563,(R (R Z5787 u60 60) u124 124)⟩,⟨Z1288,(R u64 (R u48 Z2470 48) 64),Z3830,Z7055⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u72 72) u79 79),Z7483,(R (R (R Z329 u67 67) u72 72) u79 79),(R (R (R Z329 u67 67) u72 72) u79 79)⟩,(R (R Z1655 u94 94) u128 128),(R u117 Z2834 117),(R Z5214 u91 91)⟩,⟨(R u78 Z693 78),Z2029,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z5548 u60 60) u124 124)⟩,⟨Z1098,(R Z2346 u125 125),Z3620,(R Z6061 u94 94)⟩,⟨Z1346,Z2607,Z3885,Z7107⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7529 u94 94),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1817 u67 67),Z2882,(R Z5317 u91 91)⟩,⟨Z722,(R u121 Z2125 121),Z3337,Z5628⟩,⟨Z1155,Z2401,Z3712,(R Z6557 u94 94)⟩,⟨Z1450,(R u100 Z2695 100),(R (R (R Z4949 u60 60) u79 79) u124 124),Z7186⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7302,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1566,(R (R u117 Z2752 117) u125 125),(R Z5035 u79 79)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R Z7744 u94 94),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,(R u117 Z1913 117),(R u121 Z2934 121),Z5381⟩,⟨Z917,Z2215,Z3469,(R (R Z5722 u60 60) u124 124)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z2449 u79 79) u112 112),Z3789,Z6948⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7434 u94 94),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1606,Z2806,(R (R Z5135 u60 60) u124 124)⟩,⟨(R u78 Z632 78),Z1998,(R u57 Z3013 57),(R Z5465 u91 91)⟩,⟨(R u53 Z1027 53),Z2295,Z3574,(R (R Z5815 u60 60) u124 124)⟩,⟨Z1302,(R u64 (R u48 Z2474 48) 64),Z3840,(R Z7072 u94 94)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z7499,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u65 Z1692 65),(R u117 Z2844 117),Z5234⟩,⟨(R (R u78 Z704 78) u94 94),(R u48 Z2039 48),Z3256,(R (R Z5574 u60 60) u124 124)⟩,⟨Z1105,(R u48 Z2350 48),Z3642,(R Z6309 u94 94)⟩,⟨Z1363,Z2639,(R (R Z4503 u60 60) u124 124),Z7122⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7588 u94 94),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u100 (R u68 Z1854 68) 100),Z2901,Z5328⟩,⟨Z731,Z2136,Z3352,(R (R Z5644 u60 60) u124 124)⟩,⟨Z1163,(R u48 Z2405 48),Z3722,Z6787⟩,⟨Z1473,(R u53 Z2726 53),(R (R Z4956 u79 79) u91 91),Z7200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7225,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1501,(R u53 Z2732 53),(R Z4975 u79 79)⟩,⟨⟨(R Z466 u14 14),(R Z7644 u94 94),(R Z466 u14 14),(R Z466 u14 14)⟩,(R u100 (R u68 Z1863 68) 100),(R Z2909 u128 128),Z5343⟩,⟨(R u65 Z840 65),Z2159,Z3372,Z5655⟩,⟨Z1179,(R u48 Z2411 48),Z3739,Z6911⟩⟩,⟨⟨⟨(R u4 Z149 4),Z7383,(R u4 Z149 4),(R u4 Z149 4)⟩,Z1571,(R u53 Z2759 53),(R Z5053 u79 79)⟩,⟨⟨(R u4 Z555 4),(R Z7757 u94 94),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1931,(R (R u121 Z2945 121) u125 125),Z5407⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2225,Z3536,(R (R Z5747 u60 60) u124 124)⟩,⟨(R u57 Z1248 57),(R u64 (R u48 Z2460 48) 64),Z3805,Z7034⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z7449 u94 94),(R u78 Z274 78),(R u78 Z274 78)⟩,(R u64 Z1625 64),(R u53 Z2817 53),(R (R Z5180 u60 60) u124 124)⟩,⟨(R u78 Z680 78),Z2007,(R u121 Z3039 121),(R (R (R Z5500 u60 60) u91 91) u124 124)⟩,⟨(R u117 Z1064 117),Z2321,Z3589,(R (R Z5854 u60 60) u124 124)⟩,⟨Z1328,(R u121 (R u117 Z2538 117) 121),Z3868,Z7086⟩⟩,⟨⟨⟨(R u4 Z352 4),Z7516,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1763 u66 66),(R u64 Z2864 64),(R (R Z5282 u60 60) u124 124)⟩,⟨Z710,(R u57 Z2086 57),(R (R Z3261 u125 125) u128 128),Z5594⟩,⟨(R Z1126 u94 94),(R u78 Z2381 78),Z3677,(R Z6493 u94 94)⟩,⟨Z1397,Z2665,(R Z4917 u79 79),(R Z7132 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7252 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1553,(R u117 Z2738 117),(R (R (R Z4999 u60 60) u79 79) u124 124)⟩,⟨⟨Z500,(R Z7650 u94 94),Z500,Z500⟩,(R u53 Z1883 53),(R u57 Z2926 57),Z5351⟩,⟨Z864,Z2189,Z3417,Z5683⟩,⟨Z1186,Z2416,Z3775,Z6926⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7398,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1583,(R u126 (R u117 Z2781 117) 126),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u4 Z563 4),Z7806,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1945,(R u57 Z2956 57),(R (R (R Z5428 u60 60) u91 91) u124 124)⟩,⟨(R u4 Z982 4),Z2239,Z3542,(R (R Z5776 u60 60) u124 124)⟩,⟨(R u121 Z1279 121),(R u64 (R u48 Z2466 48) 64),Z3823,(R Z7043 u94 94)⟩⟩,⟨⟨⟨Z301,Z7476,Z301,Z301⟩,Z1640,(R u53 Z2821 53),(R Z5208 u91 91)⟩,⟨(R u78 Z687 78),Z2021,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z5518 u60 60) u124 124)⟩,⟨Z1076,(R Z2342 u125 125),Z3595,(R (R Z5867 u60 60) u124 124)⟩,⟨(R Z1337 u94 94),Z2582,Z3882,Z7096⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7525 u94 94),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1789 u36 36),(R u64 Z2877 64),(R (R Z5307 u60 60) u124 124)⟩,⟨Z716,(R u121 Z2112 121),Z3317,(R (R Z5614 u60 60) u124 124)⟩,⟨Z1151,(R u126 Z2391 126),Z3707,(R Z6545 u94 94)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R Z2690 u36 36) u60 60),(R (R (R Z4934 u60 60) u79 79) u124 124),Z7180⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7290,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1561,(R u117 Z2745 117),(R (R (R Z5018 u60 60) u79 79) u124 124)⟩,⟨⟨Z515,(R Z7693 u94 94),Z515,Z515⟩,(R u117 Z1905 117),(R u121 Z2930 121),Z5363⟩,⟨(R (R Z914 u66 66) u84 84),Z2210,Z3430,(R (R Z5702 u60 60) u124 124)⟩,⟨Z1217,Z2439,Z3782,Z6941⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7421,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1602 u79 79) u91 91),(R u126 (R u117 Z2787 117) 126),Z5123⟩,⟨⟨Z615,Z7843,Z615,Z615⟩,Z1957,(R u57 Z3010 57),(R Z5446 u91 91)⟩,⟨(R u4 Z989 4),(R u48 Z2243 48),Z3566,(R (R Z5793 u60 60) u124 124)⟩,⟨Z1296,(R u64 (R u48 Z2471 48) 64),Z3835,Z7057⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u79 79),Z7486,(R (R (R Z332 u67 67) u72 72) u79 79),(R (R (R Z332 u67 67) u72 72) u79 79)⟩,(R (R Z1656 u94 94) u128 128),(R u117 Z2835 117),(R Z5216 u91 91)⟩,⟨(R u78 Z696 78),Z2030,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z5556 u60 60) u124 124)⟩,⟨Z1099,(R Z2347 u125 125),Z3632,(R Z6129 u94 94)⟩,⟨Z1347,Z2608,(R (R Z4243 u60 60) u124 124),(R Z7108 u94 94)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z7535,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 (R u68 Z1848 68) 100),Z2892,(R Z5319 u91 91)⟩,⟨Z723,(R u121 Z2126 121),Z3339,(R (R Z5629 u60 60) u124 124)⟩,⟨Z1156,(R u48 Z2402 48),Z3713,(R Z6561 u94 94)⟩,⟨Z1469,(R u100 Z2698 100),(R Z4951 u79 79),Z7194⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7304,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1567,Z2753,(R Z5043 u79 79)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z7746 u94 94),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R u117 Z1914 117),(R u121 Z2937 121),(R (R Z5387 u60 60) u124 124)⟩,⟨Z930,Z2219,Z3470,Z5728⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z2450 u79 79) u112 112),Z3793,Z6965⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7438,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u64 Z1619 64),(R u53 Z2807 53),(R (R Z5145 u60 60) u124 124)⟩,⟨(R u78 Z633 78),Z2001,(R u57 Z3014 57),(R (R (R Z5470 u60 60) u91 91) u124 124)⟩,⟨(R u53 Z1032 53),Z2316,Z3575,(R (R Z5825 u60 60) u124 124)⟩,⟨Z1305,(R u57 (R u53 Z2512 53) 57),Z3841,Z7076⟩⟩,⟨⟨⟨(R u4 Z345 4),Z7501,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1712,(R u117 Z2846 117),(R (R Z5244 u60 60) u124 124)⟩,⟨Z706,(R u48 Z2044 48),Z3257,(R (R Z5578 u60 60) u124 124)⟩,⟨Z1114,Z2353,Z3644,(R Z6361 u94 94)⟩,⟨Z1364,Z2648,(R (R Z4709 u60 60) u124 124),Z7123⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7592 u94 94),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u100 (R u68 Z1857 68) 100),Z2904,(R (R Z5337 u60 60) u124 124)⟩,⟨(R u48 Z765 48),Z2147,Z3353,(R (R Z5647 u60 60) u124 124)⟩,⟨Z1169,(R u48 Z2406 48),Z3733,Z6802⟩,⟨(R (R Z1495 u94 94) u125 125),(R u53 Z2727 53),(R (R Z4960 u79 79) u91 91),Z7202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z7238 u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1502,(R u53 Z2735 53),(R (R (R Z4976 u60 60) u79 79) u124 124)⟩,⟨⟨(R u78 Z472 78),(R Z7646 u94 94),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u100 (R u68 Z1864 68) 100),(R u57 Z2916 57),Z5346⟩,⟨(R u65 Z845 65),Z2161,Z3375,(R (R Z5660 u60 60) u124 124)⟩,⟨Z1181,Z2413,Z3741,Z6912⟩⟩,⟨⟨⟨(R u4 Z152 4),Z7385,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1572,(R u53 Z2760 53),(R (R (R Z5055 u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z557 4),(R Z7759 u94 94),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1935,Z2946,(R (R Z5409 u60 60) u124 124)⟩,⟨(R u4 Z976 4),Z2233,Z3538,(R (R Z5751 u60 60) u124 124)⟩,⟨(R u121 Z1268 121),(R u48 Z2461 48),Z3806,Z7039⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z7455,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,(R u64 Z1626 64),(R u53 Z2818 53),(R (R Z5187 u60 60) u124 124)⟩,⟨(R u78 Z682 78),Z2012,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5503 u60 60) u91 91) u124 124)⟩,⟨(R u117 Z1067 117),Z2323,Z3591,(R (R Z5857 u60 60) u124 124)⟩,⟨Z1330,(R u121 (R u117 Z2544 117) 121),Z3875,Z7087⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7518,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1765,Z2866,(R (R Z5289 u60 60) u124 124)⟩,⟨Z711,(R u57 Z2089 57),(R u64 (R u48 Z3272 48) 64),(R (R Z5595 u60 60) u124 124)⟩,⟨(R Z1127 u94 94),(R u126 Z2382 126),Z3682,(R Z6533 u94 94)⟩,⟨(R Z1420 u60 60),Z2666,(R (R (R Z4918 u60 60) u79 79) u124 124),(R Z7135 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7259,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1554,(R u117 Z2740 117),(R Z5004 u79 79)⟩,⟨⟨Z506,(R Z7688 u94 94),Z506,Z506⟩,(R u53 Z1885 53),(R u57 Z2927 57),Z5359⟩,⟨Z882,Z2196,Z3420,(R (R Z5684 u60 60) u124 124)⟩,⟨Z1208,Z2417,Z3776,Z6933⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7400,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1588,(R u117 Z2782 117),(R Z5094 u91 91)⟩,⟨⟨(R u4 Z564 4),Z7833,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1948,(R u126 (R u121 Z2977 121) 126),(R Z5439 u91 91)⟩,⟨(R u4 Z984 4),Z2240,Z3543,(R (R Z5780 u60 60) u124 124)⟩,⟨(R u121 Z1280 121),(R u48 Z2467 48),Z3827,Z7044⟩⟩,⟨⟨⟨Z303,Z7479,Z303,Z303⟩,Z1649,(R u53 Z2822 53),(R Z5210 u91 91)⟩,⟨(R u78 Z689 78),Z2023,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R Z5529 u60 60) u124 124)⟩,⟨Z1090,(R Z2344 u125 125),Z3596,(R (R Z5870 u60 60) u124 124)⟩,⟨(R Z1339 u94 94),Z2585,Z3883,(R Z7097 u94 94)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7526 u94 94),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1799 100),Z2878,(R (R Z5311 u60 60) u124 124)⟩,⟨Z717,(R u121 Z2115 121),Z3319,Z5621⟩,⟨Z1153,(R u126 (R u78 Z2393 78) 126),Z3708,(R Z6549 u94 94)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R Z2691 u36 36) u60 60),(R Z4938 u79 79),Z7182⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7299,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1564,(R u117 Z2747 117),(R (R (R Z5026 u60 60) u79 79) u124 124)⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),Z7712,(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,(R u117 Z1909 117),(R u121 Z2932 121),(R (R Z5370 u60 60) u124 124)⟩,⟨(R Z915 u66 66),Z2212,Z3462,(R (R Z5706 u60 60) u124 124)⟩,⟨Z1223,Z2441,Z3786,Z6944⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7423,(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1604 u79 79) u91 91),(R u126 (R u117 Z2788 117) 126),(R (R Z5124 u60 60) u124 124)⟩,⟨Z619,Z1977,(R u57 Z3011 57),(R (R (R Z5451 u60 60) u91 91) u124 124)⟩,⟨(R u4 Z990 4),(R u48 Z2249 48),Z3568,(R (R Z5804 u60 60) u124 124)⟩,⟨Z1299,(R u48 Z2472 48),Z3837,Z7068⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7490,(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1658 u94 94) u128 128),(R u117 Z2836 117),(R (R (R Z5219 u60 60) u91 91) u124 124)⟩,⟨(R (R u78 Z699 78) u94 94),(R u48 Z2032 48),Z3211,(R (R Z5563 u60 60) u124 124)⟩,⟨Z1101,Z2348,Z3633,(R Z6193 u94 94)⟩,⟨Z1349,Z2613,(R (R (R Z4357 u60 60) u91 91) u124 124),(R Z7118 u94 94)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7561,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 (R u68 Z1851 68) 100),Z2895,(R Z5321 u91 91)⟩,⟨Z728,(R u121 Z2128 121),Z3341,Z5639⟩,⟨Z1160,(R u48 Z2403 48),Z3718,Z6716⟩,⟨Z1470,(R u100 Z2704 100),(R (R Z4952 u79 79) u91 91),Z7196⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7305,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1568,(R u53 Z2754 53),(R (R (R Z5044 u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z548 4),(R Z7752 u94 94),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 Z1917 117),(R u121 Z2938 121),(R (R Z5394 u60 60) u124 124)⟩,⟨Z935,Z2220,Z3527,(R (R Z5729 u60 60) u124 124)⟩,⟨Z1235,(R (R Z2452 u79 79) u112 112),Z3799,Z6966⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7439,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u64 Z1621 64),(R u53 Z2808 53),(R (R Z5154 u60 60) u124 124)⟩,⟨(R u78 Z635 78),Z2002,(R u57 Z3015 57),(R Z5482 u91 91)⟩,⟨(R u53 Z1038 53),Z2318,Z3577,(R (R Z5829 u60 60) u124 124)⟩,⟨Z1310,(R u57 (R u53 Z2518 53) 57),Z3854,Z7077⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z7502 u94 94),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1729,(R u117 Z2847 117),(R (R Z5255 u60 60) u124 124)⟩,⟨Z707,Z2059,(R (R Z3258 u125 125) u128 128),(R (R Z5581 u60 60) u124 124)⟩,⟨Z1115,(R u48 Z2359 48),Z3651,(R Z6409 u94 94)⟩,⟨Z1367,Z2660,(R (R Z4711 u60 60) u124 124),Z7124⟩⟩,⟨⟨⟨Z440,Z7618,Z440,Z440⟩,(R u100 (R u68 Z1859 68) 100),(R Z2906 u128 128),Z5339⟩,⟨(R u48 Z768 48),Z2151,Z3355,Z5649⟩,⟨Z1172,(R u48 Z2408 48),Z3735,(R Z6846 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u53 Z2728 53),(R (R (R (R Z4963 u60 60) u79 79) u91 91) u124 124),Z7204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z7243,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1505,(R u53 Z2736 53),(R Z4978 u79 79)⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z7647 u94 94),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,(R u53 Z1874 53),(R u57 Z2921 57),Z5348⟩,⟨(R u65 Z849 65),Z2177,Z3382,(R (R Z5669 u60 60) u124 124)⟩,⟨Z1182,Z2414,Z3756,Z6915⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z7390,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,Z1573,(R u53 Z2763 53),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z7761 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1937,(R u57 Z2954 57),(R (R Z5412 u60 60) u124 124)⟩,⟨(R u4 Z978 4),Z2236,Z3539,(R (R Z5758 u60 60) u124 124)⟩,⟨(R u121 Z1270 121),(R u64 (R u48 Z2462 48) 64),Z3808,Z7040⟩⟩,⟨⟨⟨Z281,Z7474,Z281,Z281⟩,Z1637,(R u53 Z2819 53),(R (R Z5191 u60 60) u124 124)⟩,⟨(R u78 Z683 78),Z2016,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5507 u60 60) u91 91) u124 124)⟩,⟨(R u117 Z1069 117),Z2325,Z3593,(R (R Z5861 u60 60) u124 124)⟩,⟨(R Z1335 u94 94),Z2560,Z3880,Z7089⟩⟩,⟨⟨⟨Z387,(R Z7522 u94 94),Z387,Z387⟩,Z1782,(R u64 Z2868 64),(R (R Z5300 u60 60) u124 124)⟩,⟨Z712,(R u57 Z2095 57),(R u64 (R u48 Z3274 48) 64),(R (R Z5605 u60 60) u124 124)⟩,⟨Z1129,(R u78 Z2383 78),Z3684,(R Z6537 u94 94)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),Z2667,(R Z4921 u79 79),Z7158⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z7278,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1556,(R u117 Z2741 117),(R (R (R Z5009 u60 60) u79 79) u124 124)⟩,⟨⟨Z512,(R Z7691 u94 94),Z512,Z512⟩,(R u53 Z1887 53),(R u57 Z2928 57),(R (R Z5360 u60 60) u124 124)⟩,⟨(R (R Z911 u66 66) u84 84),Z2198,Z3422,(R (R Z5695 u60 60) u124 124)⟩,⟨Z1210,Z2419,Z3778,Z6938⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7401 u94 94),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1594,(R u117 Z2783 117),(R (R (R Z5099 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z566 4),Z7834,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1949,(R u126 (R u121 Z2978 121) 126),(R (R (R Z5440 u60 60) u91 91) u124 124)⟩,⟨(R u4 Z986 4),Z2241,Z3550,(R (R Z5783 u60 60) u124 124)⟩,⟨(R Z1282 u91 91),(R u64 (R u48 Z2468 48) 64),Z3828,Z7048⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u79 79),Z7480,(R (R (R Z328 u67 67) u72 72) u79 79),(R (R (R Z328 u67 67) u72 72) u79 79)⟩,(R (R Z1654 u94 94) u128 128),(R u117 Z2833 117),(R Z5212 u91 91)⟩,⟨(R u78 Z691 78),Z2027,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R Z5539 u60 60) u124 124)⟩,⟨Z1093,(R Z2345 u125 125),Z3613,(R Z5989 u94 94)⟩,⟨(R Z1340 u94 94),Z2601,Z3884,Z7098⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7527 u94 94),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1808,(R u64 Z2879 64),(R Z5315 u91 91)⟩,⟨Z718,(R u121 Z2121 121),Z3331,(R (R Z5622 u60 60) u124 124)⟩,⟨Z1154,(R u126 (R u78 Z2394 78) 126),Z3710,(R Z6553 u94 94)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z2693,(R Z4948 u79 79),Z7183⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7301,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1565,(R u117 Z2751 117),(R (R (R Z5033 u60 60) u79 79) u124 124)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z7718,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,(R u117 Z1911 117),(R u121 Z2933 121),(R (R Z5379 u60 60) u124 124)⟩,⟨(R (R Z916 u66 66) u84 84),Z2214,Z3465,(R (R Z5714 u60 60) u124 124)⟩,⟨(R (R Z1231 u72 72) u84 84),Z2444,Z3787,Z6946⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7424 u94 94),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1605 u79 79) u91 91),(R u117 Z2789 117),Z5128⟩,⟨(R u78 Z631 78),Z1984,(R u57 Z3012 57),(R (R (R Z5461 u60 60) u91 91) u124 124)⟩,⟨Z1023,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3570,(R (R Z5811 u60 60) u124 124)⟩,⟨Z1300,(R u64 (R u48 Z2473 48) 64),Z3839,Z7071⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z7491 u94 94),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u1 Z1663 1),(R u117 Z2843 117),(R (R Z5232 u60 60) u124 124)⟩,⟨(R (R u78 Z701 78) u94 94),(R u48 Z2038 48),Z3237,Z5573⟩,⟨Z1103,(R u48 Z2349 48),Z3641,(R Z6253 u94 94)⟩,⟨Z1358,Z2635,(R (R Z4501 u60 60) u124 124),Z7119⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7578 u94 94),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u100 (R u68 Z1853 68) 100),Z2898,(R (R (R Z5324 u60 60) u91 91) u124 124)⟩,⟨Z729,Z2131,Z3351,(R (R Z5640 u60 60) u124 124)⟩,⟨Z1161,(R u48 Z2404 48),Z3719,Z6725⟩,⟨Z1472,(R (R Z2714 u84 84) u124 124),(R (R Z4954 u79 79) u91 91),Z7197⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7360 u94 94),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1569,(R u53 Z2756 53),(R (R (R Z5048 u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z551 4),(R Z7754 u94 94),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1919,(R u121 Z2943 121),Z5404⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2222,Z3530,Z5731⟩,⟨(R u57 Z1239 57),(R u64 (R u48 Z2457 48) 64),Z3801,(R Z6982 u94 94)⟩⟩,⟨⟨⟨Z228,(R Z7447 u94 94),Z228,Z228⟩,(R u64 Z1622 64),(R u53 Z2809 53),(R (R Z5162 u60 60) u124 124)⟩,⟨(R Z651 u79 79),Z2003,(R u121 Z3036 121),(R (R (R Z5485 u60 60) u91 91) u124 124)⟩,⟨(R u117 Z1053 117),Z2319,Z3578,(R (R Z5832 u60 60) u124 124)⟩,⟨Z1313,(R u57 (R u53 Z2524 53) 57),Z3861,Z7082⟩⟩,⟨⟨⟨(R u4 Z347 4),Z7508,(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1735 u36 36),(R u117 Z2848 117),(R (R Z5265 u60 60) u124 124)⟩,⟨Z708,(R u100 Z2062 100),(R (R Z3259 u125 125) u128 128),Z5583⟩,⟨Z1118,Z2379,Z3671,(R Z6453 u94 94)⟩,⟨Z1395,Z2661,(R (R Z4725 u60 60) u124 124),(R Z7128 u94 94)⟩⟩,⟨⟨⟨(R Z461 u14 14),Z7624,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u100 (R u68 Z1860 68) 100),(R Z2907 u128 128),Z5340⟩,⟨(R Z779 u14 14),Z2154,Z3357,(R (R Z5651 u60 60) u124 124)⟩,⟨Z1177,(R u48 Z2409 48),Z3737,Z6890⟩,⟨(R (R Z1497 u94 94) u125 125),(R u53 Z2729 53),(R (R Z4965 u79 79) u91 91),(R Z7205 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14647 ok14647)
