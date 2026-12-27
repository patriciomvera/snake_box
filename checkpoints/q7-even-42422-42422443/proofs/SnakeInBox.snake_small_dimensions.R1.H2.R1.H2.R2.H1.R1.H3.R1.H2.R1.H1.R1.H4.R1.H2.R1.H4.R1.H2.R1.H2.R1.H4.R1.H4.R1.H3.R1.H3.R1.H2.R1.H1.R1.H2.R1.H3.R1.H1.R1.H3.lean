import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s17581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963865986091106350) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 1153035864151556122) (lf 12550758539) (lf 12550758539)) (lf 12765696388194831515674) (lf 3162439)) (node (node (lf 13624270987) (lf 139651667968076) (lf 13624270987) (lf 13624270987)) (node (lf 104465954168998) (lf 104465416306736) (lf 104465954168998) (lf 104465954168998)) (lf 130857454854342) (lf 3408255)) (node (node (lf 5972893719) (lf 84671790792716) (lf 5972893719) (lf 5972893719)) (lf 112163609419908) (lf 1958063) (lf 16107233392)) (node (node (lf 10625756950164884619280) (lf 6494001592850987663380) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14966907023) (lf 17249067233) (lf 819230))) (node (node (node (lf 1597587) (lf 17046683700) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 7674692299359418548256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 52232909938719) (lf 3211609)) (node (node (lf 1140973581) (lf 123159932829786) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 127555697705016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1080992019110232232) (lf 126452763508766)) (node (node (lf 14564139161) (lf 5682272792713718054926) (lf 14564139161) (lf 14564139161)) (lf 7047028805) (lf 141303419117745) (lf 126452763508820)) (node (node (lf 92370051022980) (lf 84672461881366) (lf 92370051022980) (lf 92370051022980)) (lf 14027432081) (lf 3162383) (lf 1144031961552699422))) (node (node (node (lf 1171591) (lf 123157516910646) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 6936768495413189017636) (lf 62125695688749) (lf 62125695688749)) (lf 53332690018337) (lf 3391845)) (node (node (lf 11879587985) (lf 15436054630) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 122058542137406) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 425989)) (node (node (lf 12684894357) (lf 1153009475066789902) (lf 12684894357) (lf 12684894357)) (lf 6107521035) (lf 7986798647) (lf 1035947770123173978)) (node (node (lf 8486322024707362447494) (lf 1153018271696814102) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1761367) (lf 3408159) (lf 12482723884))) (node (node (node (lf 1384593) (lf 12483067962) (lf 1384593) (lf 1384593)) (node (lf 33538661834789) (lf 7231916401692590342182) (lf 33538661834789) (lf 33538661834789)) (lf 141302345375905) (lf 3424627)) (node (node (lf 83572884127876) (lf 9372026971011221946454) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015844192430) (lf 118761215164496) (lf 105015844192430) (lf 105015844192430)) (lf 1957999) (lf 1106004)) (node (node (lf 52229017165839) (lf 114358739402766) (lf 52229017165839) (lf 52229017165839)) (lf 114912724033677) (lf 208915598884924) (lf 918829986595848222)) (node (node (lf 12416524453) (lf 87971265249306) (lf 12416524453) (lf 12416524453)) (lf 1777753) (lf 3375413) (lf 131948912345132)))) (node (node (node (node (lf 548883) (lf 12214255668) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1153049058291286042) (lf 26941055082509) (lf 26941055082509)) (lf 14899962010) (lf 3490125)) (node (node (lf 9887797105876965343236) (lf 819284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 104465886920854) (lf 114361021104176) (lf 104465886920854) (lf 104465886920854)) (lf 62129454243941) (lf 3539327)) (node (node (lf 3825475609) (lf 1153009474932572172) (lf 3825475609) (lf 3825475609)) (lf 15503794375) (lf 13577312605488510992464) (lf 17046683653)) (node (node (lf 1335331) (lf 1153018271562596372) (lf 1335331) (lf 1335331)) (lf 1071971074081079438) (lf 3293443) (lf 17046683678))) (node (node (node (lf 106501) (lf 1035945568885194804) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 104464342564896) (lf 105015240155303) (lf 105015240155303)) (lf 15101321435) (lf 3391835)) (node (node (lf 2214731789) (lf 14630748250) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 107764756545596) (lf 105015911211163) (lf 105015911211163)) (lf 892971) (lf 1089580)) (node (node (lf 10404224882845061103626) (lf 7305586271203111387150) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 13490512069) (lf 9445818464107209818288) (lf 9060712532)) (node (node (lf 56628540203047) (lf 7010483406417541988374) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353741) (lf 3326223) (lf 119855089664030))) (node (node (node (lf 204817) (lf 12214829110) (lf 204817) (lf 204817)) (node (lf 132503030849705) (lf 1153018272636338212) (lf 132503030849705) (lf 132503030849705)) (lf 1585320401457315872) (lf 3408231)) (node (node (lf 1543675923) (lf 17046683772) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705583) (lf 8560226106682844512324) (lf 69823216705583) (lf 69823216705583)) (lf 7584194661) (lf 139646432870405)) (node (node (lf 103364831690900) (lf 6936768483318561112078) (lf 103364831690900) (lf 103364831690900)) (lf 1794251) (lf 2105529) (lf 123154363023456)) (node (node (lf 7046766631) (lf 104463671476246) (lf 7046766631) (lf 7046766631)) (lf 103367511432038939215151174) (lf 3277089) (lf 14630469676))) (node (node (node (lf 1646761) (lf 139650460008506) (lf 1646761) (lf 1646761)) (node (lf 33538930286613) (lf 104464745218086) (lf 33538930286613) (lf 33538930286613)) (lf 1153045214564843680) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 1144034160576069722) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 17181573200) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 14362402902)) (node (node (lf 52228882915351) (lf 17181032462) (lf 52228882915351) (lf 52228882915351)) (lf 8707800064226900869260) (lf 14093884496544902529118) (lf 119852807651358)) (node (node (lf 1400875) (lf 7010555466210603302938) (lf 1400875) (lf 1400875)) (lf 12691760790363645214744) (lf 3522871) (lf 819750798014988334)))) (node (node (node (node (lf 1335429) (lf 688180) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 7231916398394055458848) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1826911) (lf 3375445)) (node (node (lf 1171471) (lf 17046683732) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 122057602613296) (lf 12416639145) (lf 12416639145)) (lf 62129454227497) (lf 245767)) (node (node (lf 10805780631) (lf 1153018271025725452) (lf 10805780631) (lf 10805780631)) (lf 8486466154191170060422) (lf 141303419363537) (lf 112159246417996)) (node (node (lf 11476967587) (lf 8191210134026410508308) (lf 11476967587) (lf 11476967587)) (lf 1712209) (lf 3178761) (lf 1144026463994478622))) (node (node (node (lf 1155205) (lf 1080987063388209204) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 1153035864554209312) (lf 131403519221903) (lf 131403519221903)) (lf 17114603743) (lf 3539291)) (node (node (lf 5436088337) (lf 131956428636256) (lf 5436088337) (lf 5436088337)) (node (lf 103366643761306) (lf 118759872987196) (lf 103366643761306) (lf 103366643761306)) (lf 811083) (lf 123154362794028)) (node (node (lf 14698373275) (lf 6493947546356924235790) (lf 14698373275) (lf 14698373275)) (lf 14564270277) (lf 974899) (lf 1008923973335646294)) (node (node (lf 127005338443943) (lf 6936714444521079078934) (lf 127005338443943) (lf 127005338443943)) (lf 5839167571) (lf 3326229) (lf 1144037459110920222))) (node (node (node (lf 1253511) (lf 8855446061760190873654) (lf 1253511) (lf 1253511)) (node (lf 1080961229026295952) (lf 103365099356196) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123710025179345) (lf 3391851)) (node (node (lf 10134659219) (lf 8322318420) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672799) (lf 1153043563551637572) (lf 69823216672799) (lf 69823216672799)) (lf 8389501029) (lf 12482723845)) (node (node (lf 18144022454295) (lf 8191147080333092323342) (lf 18144022454295) (lf 18144022454295)) (lf 42336231399437) (lf 15638143161) (lf 139647037456484)) (node (node (lf 3825606697) (lf 114359276273686) (lf 3825606697) (lf 3825606697)) (lf 122610110881943) (lf 3375405) (lf 16107044908))) (node (node (node (lf 2885787659) (lf 13690896460) (lf 2885787659) (lf 2885787659)) (node (lf 11363464594523139899412) (lf 6936804530807277813808) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 57731139018789) (lf 3391869)) (node (node (lf 963853893275631750) (lf 1144037459111149664) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 17181638744) (lf 13624713411) (lf 13624713411)) (lf 17114734831) (lf 15033475168)) (node (node (lf 34636696838159) (lf 6493947549655459119124) (lf 34636696838159) (lf 34636696838159)) (lf 14027415695) (lf 115457101795695841518534718) (lf 12482723870)) (node (node (lf 3154468899) (lf 8191147086930162090010) (lf 3154468899) (lf 3154468899)) (lf 14564384921) (lf 3391803) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 819252) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 8191147090228696973344) (lf 26941189316623) (lf 26941189316623)) (lf 69825498701911) (lf 3359063)) (node (node (lf 11745239183) (lf 126458199326806) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665770) (lf 103366441533496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15638257865) (lf 117656804573214)) (node (node (lf 12416393365) (lf 107761535320076) (lf 12416393365) (lf 12416393365)) (lf 5973286983) (lf 141303419347153) (lf 1144026464598868044)) (node (node (lf 55528357437477) (lf 1153043560330412052) (lf 55528357437477) (lf 55528357437477)) (lf 62128917192721) (lf 3326217) (lf 8322187294))) (node (node (node (lf 122887) (lf 112162400469046) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 17181179936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 17114587351) (lf 3440993)) (node (node (lf 11879456911) (lf 16107044964) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860085) (lf 17181409340) (lf 68723570860085) (lf 68723570860085)) (lf 1958125) (lf 963865986695086126)) (node (node (lf 12684894363) (lf 6493974567954688507918) (lf 12684894363) (lf 12684894363)) (lf 15638143177) (lf 8523800679) (lf 1008926172358901850)) (node (node (lf 127005875298467) (lf 6936768487716607623190) (lf 127005875298467) (lf 127005875298467)) (lf 48933972254741) (lf 3277079) (lf 139646433460254))) (node (node (node (lf 1253509) (lf 12482936890) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 122056797306916) (lf 3691421747) (lf 3691421747)) (lf 123710025113761) (lf 3457393)) (node (node (lf 46732801122323) (lf 8855419057754612645974) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911309487) (lf 8560262136579375169606) (lf 105015911309487) (lf 105015911309487)) (lf 8389500973) (lf 13691297868)) (node (node (lf 18144022421519) (lf 104463134605326) (lf 18144022421519) (lf 18144022421519)) (lf 12249124496039062568972) (lf 1007707) (lf 360478)) (node (node (lf 11879653543) (lf 1153043560464629782) (lf 11879653543) (lf 11879653543)) (lf 122060287959190) (lf 3408175) (lf 1144031961552699436))) (node (node (node (lf 11476770955) (lf 13691027532) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 7010609521500759752752) (lf 31339772698647) (lf 31339772698647)) (lf 65427989127207) (lf 3506557)) (node (node (lf 1253401) (lf 6493893502061884063756) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 17181769832) (lf 55531042086981) (lf 55531042086981)) (lf 1958119) (lf 819207)) (node (node (lf 1318945) (lf 7969714097152671875092) (lf 1318945) (lf 1318945)) (lf 14966988943) (lf 140754603065566) (lf 688158)) (node (node (lf 11745452195) (lf 104463939911706) (lf 11745452195) (lf 11745452195)) (lf 1794139) (lf 3244351) (lf 126455514972206))))) (node (node (node (node (node (lf 90119) (lf 8855446057362144362542) (lf 90119) (lf 90119)) (node (lf 837765199679471754) (lf 122056126218266) (lf 837765199679471754) (lf 837765199679471754)) (lf 104576584825607806998102042) (lf 3260743)) (node (node (lf 11476885643) (lf 14362001492) (lf 11476885643) (lf 11476885643)) (node (lf 104465954168982) (lf 8191210149419573297200) (lf 104465954168982) (lf 104465954168982)) (lf 130857454854310) (lf 3441023)) (node (node (lf 2214797333) (lf 6493974566855176880140) (lf 2214797333) (lf 2214797333)) (lf 1630279) (lf 1974385) (lf 1015813)) (node (node (lf 15100813465) (lf 6789194534027151147028) (lf 15100813465) (lf 15100813465)) (lf 16040845455) (lf 17248952545) (lf 15435874334))) (node (node (node (lf 1597603) (lf 1144026463994478644) (lf 1597603) (lf 1597603)) (node (lf 97318524510375) (lf 7969840204539308245024) (lf 97318524510375) (lf 97318524510375)) (lf 69825364451359) (lf 3277145)) (node (node (lf 2214731791) (lf 14630551642) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559979) (lf 17181376568) (lf 105016045559979) (lf 105016045559979)) (lf 909421) (lf 131950455947294)) (node (node (lf 1269787) (lf 5903633721598635327502) (lf 1269787) (lf 1269787)) (lf 5973352521) (lf 9445818464107210014928) (lf 126452897726548)) (node (node (lf 11074289796) (lf 1153006177068728342) (lf 11074289796) (lf 11074289796)) (lf 16174948553) (lf 3211535) (lf 1008926169741606942))) (node (node (node (lf 1237127) (lf 12214632502) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 7231916400593078714404) (lf 62125695672361) (lf 62125695672361)) (lf 53332689952801) (lf 3424613)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (node (lf 34638576148511) (lf 17181425726) (lf 34638576148511) (lf 34638576148511)) (lf 1663147) (lf 1089588)) (node (node (lf 12684894349) (lf 8191093037137563779086) (lf 12684894349) (lf 12684894349)) (lf 1679563) (lf 7986667575) (lf 119855828140122)) (node (node (lf 1384489) (lf 7969822184643240591382) (lf 1384489) (lf 1384489)) (lf 52232775721043) (lf 3178785) (lf 13690830892))) (node (node (node (lf 1646737) (lf 126456320278586) (lf 1646737) (lf 1646737)) (node (lf 33538661834773) (lf 96768163708966) (lf 33538661834773) (lf 33538661834773)) (lf 1153045214564909264) (lf 3506547)) (node (node (lf 1237015) (lf 8855446081551400173658) (lf 1237015) (lf 1237015)) (node (lf 139650796044470) (lf 8560262142076933308496) (lf 139650796044470) (lf 139650796044470)) (lf 7584211047) (lf 14362001413)) (node (node (lf 52231030448159) (lf 118756785979406) (lf 52231030448159) (lf 52231030448159)) (lf 130306155323533) (lf 1711436586065690684) (lf 1008901980485435422)) (node (node (lf 15637749925) (lf 1153009475872096282) (lf 15637749925) (lf 15637749925)) (lf 53332287348821) (lf 3424565) (lf 11677368366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870381587218484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 90170691190816) (lf 33538393350157) (lf 33538393350157)) (lf 122060489179290) (lf 3211601)) (node (node (lf 13758472331) (lf 15435874388) (lf 13758472331) (lf 13758472331)) (node (lf 11511025036863824265240) (lf 8191291214212866113584) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 62129454243913) (lf 1089543)) (node (node (lf 5972959257) (lf 1153011673955860492) (lf 5972959257) (lf 5972959257)) (lf 14430036163) (lf 13577312605488510992432) (lf 17046741118)) (node (node (lf 2617548835) (lf 7969822183543728963604) (lf 2617548835) (lf 2617548835)) (lf 1071978771065159822) (lf 3416479) (lf 981896874993221662))) (node (node (node (lf 172037) (lf 1144031961552699444) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 1153025968949411872) (lf 97318524477583) (lf 97318524477583)) (lf 140202833862875) (lf 3440987)) (node (node (lf 3288473613) (lf 139652607492186) (lf 3288473613) (lf 3288473613)) (node (lf 104466222637226) (lf 7969930291925018607676) (lf 104466222637226) (lf 104466222637226)) (lf 909411) (lf 360455)) (node (node (lf 10404368998033136959498) (lf 82472901722126) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14027399367) (lf 9445818464106941382832) (lf 139647037456468)) (node (node (lf 88858040197222780681601030) (lf 7969714098252183502870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 132506252353737) (lf 3195157) (lf 1144034160575987742))) (node (node (node (lf 598033) (lf 139650191573046) (lf 598033) (lf 598033)) (node (lf 132503030849681) (lf 101166076067876) (lf 132503030849681) (lf 132503030849681)) (lf 1585320401457250336) (lf 3457383)) (node (node (lf 1812111379) (lf 9371927886321861476428) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705567) (lf 8560262135479863541828) (lf 69823216705567) (lf 69823216705567)) (lf 8389533805) (lf 139646432870407)) (node (node (lf 103364831690892) (lf 7010555459613533536270) (lf 103364831690892) (lf 103364831690892)) (lf 1663115) (lf 1908953) (lf 1144037459715145824)) (node (node (lf 3288670245) (lf 1153025968278323222) (lf 3288670245) (lf 3288670245)) (lf 103366625961301253300994070) (lf 3227941) (lf 15033172012))) (node (node (node (lf 7379454317793767374980) (lf 963872580610719802) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 1153025969352065062) (lf 31339638464533) (lf 31339638464533)) (lf 1153045214162190496) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 9372026973210245202010) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 1153049061915164752) (lf 4765294659) (lf 4765294659)) (lf 7449927727) (lf 14630469637)) (node (node (lf 34636696870927) (lf 1153043559927758862) (lf 34636696870927) (lf 34636696870927)) (lf 1062963875027697804) (lf 14093884496544902529086) (lf 123151745187870)) (node (node (lf 3154485291) (lf 7231916395095520575514) (lf 3154485291) (lf 3154485291)) (lf 12691792317210438467608) (lf 3277113) (lf 102266258800686)))) (node (node (node (node (lf 1138823) (lf 14362001460) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 7674638256163890004000) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332690034775) (lf 3424597)) (node (node (lf 81604190059559036492267526) (lf 119861129461846) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416639129) (lf 127555160834096) (lf 12416639129) (lf 12416639129)) (lf 13282160193960214593576) (lf 1105950)) (node (node (lf 12416393367) (lf 103363488743436) (lf 12416393367) (lf 12416393367)) (lf 1646665) (lf 132507191877809) (lf 981896878013235276)) (node (node (lf 11476983971) (lf 107762072190996) (lf 11476983971) (lf 11476983971)) (lf 62128917192781) (lf 3227913) (lf 123151745450014))) (node (node (node (lf 1220741) (lf 1144037459110920244) (lf 1220741) (lf 1220741)) (node (lf 105015105904807) (lf 118757993938976) (lf 105015105904807) (lf 105015105904807)) (lf 14967070935) (lf 3318163)) (node (node (lf 5436219409) (lf 15033401440) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 8191327249606954909756) (lf 104466155389082) (lf 104466155389082)) (lf 811051) (lf 11678031918)) (node (node (lf 981886983751221386) (lf 7010456380421731205134) (lf 981886983751221386) (lf 981886983751221386)) (lf 15638012101) (lf 811091) (lf 117656670666838)) (node (node (lf 127005875314855) (lf 90170020102166) (lf 127005875314855) (lf 127005875314855)) (lf 6107603027) (lf 3162391) (lf 139646433263646))) (node (node (node (lf 1384583) (lf 9372026953419035902006) (lf 1384583) (lf 1384583)) (node (lf 131953275027600) (lf 1153024869706203172) (lf 131953275027600) (lf 131953275027600)) (lf 141302345490649) (lf 3457387)) (node (node (lf 10403094675) (lf 139646433263700) (lf 10403094675) (lf 10403094675)) (node (lf 69823216607263) (lf 7969930297422576746566) (lf 69823216607263) (lf 69823216607263)) (lf 7315693645) (lf 12483338298)) (node (node (lf 18144022454287) (lf 1153018271159943182) (lf 18144022454287) (lf 18144022454287)) (lf 44535388872717) (lf 140753059381432) (lf 1144040757645852679)) (node (node (lf 7046832169) (lf 1153035863883120662) (lf 7046832169) (lf 7046832169)) (lf 119311441649815) (lf 3440941) (lf 1015852))) (node (node (node (lf 1812062219) (lf 117661435084876) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 101166881374256) (lf 1499191) (lf 1499191)) (lf 13134568226422340206660) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 139646433460324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 111063963566275) (lf 1153043564893814872) (lf 111063963566275) (lf 111063963566275)) (lf 1974511) (lf 15033491552)) (node (node (lf 52228882882575) (lf 8191048004439824875540) (lf 52228882882575) (lf 52228882882575)) (lf 14966988999) (lf 141304358887647) (lf 918836583665713182)) (node (node (lf 3959808043) (lf 1153018271965249562) (lf 3959808043) (lf 3959808043)) (lf 15101272265) (lf 3440955) (lf 119858445107246)))) (node (node (node (node (lf 1335435) (lf 15435874356) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 1153018272367902752) (lf 34637904994319) (lf 34637904994319)) (lf 53332690001951) (lf 3408215)) (node (node (lf 11745222795) (lf 131955757547606) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 104465953177656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638257833) (lf 119855827861534)) (node (node (lf 14563877013) (lf 122055186694156) (lf 14563877013) (lf 14563877013)) (lf 7047028807) (lf 141303419347121) (lf 117656804573268)) (node (node (lf 55528894341157) (lf 5903651740395191353366) (lf 55528894341157) (lf 55528894341157)) (lf 12396716473473078722576) (lf 3195149) (lf 139646433132574))) (node (node (node (lf 188423) (lf 12214501430) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 1153043561135718432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1144037465621479638) (lf 3490145)) (node (node (lf 14026940559) (lf 1015908) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860077) (lf 107764890763326) (lf 68723570860077) (lf 68723570860077)) (lf 1941707) (lf 1035923580733145134)) (node (node (lf 12684845205) (lf 7010483402019495477262) (lf 12684845205) (lf 12684845205)) (lf 8560262142083443769540) (lf 8523800663) (lf 119855693725786)) (node (node (lf 127005875364007) (lf 7010555464011580047382) (lf 127005875364007) (lf 127005875364007)) (lf 1531272257522516036) (lf 3162395) (lf 11677319212))) (node (node (node (lf 1384581) (lf 117660227125306) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 127554355527716) (lf 3959857203) (lf 3959857203)) (lf 141302345490593) (lf 3482023)) (node (node (lf 46732801155093) (lf 9371927891819419615318) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866551) (lf 122059079008326) (lf 140200551866551) (lf 140200551866551)) (lf 7315497005) (lf 688133)) (node (node (lf 34636831121431) (lf 1153025967741452302) (lf 34636831121431) (lf 34636831121431)) (lf 114912724082885) (lf 1007675) (lf 119852807585822)) (node (node (lf 12416524455) (lf 1153049058022850582) (lf 12416524455) (lf 12416524455)) (lf 118761685827734) (lf 3457327) (lf 1144034160575987756))) (node (node (node (lf 13624254603) (lf 126457528238156) (lf 13624254603) (lf 13624254603)) (node (lf 34638307581975) (lf 103365904662576) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798918) (lf 3539325)) (node (node (lf 1677910037) (lf 7674485122781442850828) (lf 1677910037) (lf 1677910037)) (lf 918844288368394372) (lf 16040911023) (lf 15436128358)) (node (node (lf 53328528793625) (lf 87970862596116) (lf 53328528793625) (lf 53328528793625)) (lf 16040730767) (lf 140754603065534) (lf 14362001438)) (node (node (lf 12550791339) (lf 7969876230037792391194) (lf 12550791339) (lf 12550791339)) (lf 12765696389844703002698) (lf 3277119) (lf 131953073193006))))) (node (node (node (node (node (lf 155659) (lf 1080959576402952238) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 17181130778) (lf 24741897609229) (lf 24741897609229)) (lf 122610245001371) (lf 3342663)) (node (node (lf 1155085) (lf 14630469716) (lf 1155085) (lf 1155085)) (node (lf 101167352037526) (lf 107763951239216) (lf 101167352037526) (lf 101167352037526)) (lf 130857387475110) (lf 3473791)) (node (node (lf 3825410069) (lf 7674566187574735667212) (lf 3825410069) (lf 3825410069)) (lf 12027664485213765386246) (lf 62129856913489) (lf 1089660)) (node (node (lf 15100813457) (lf 6936768486617095995412) (lf 15100813457) (lf 15100813457)) (lf 1071978771065159878) (lf 141304291786976) (lf 16107044894))) (node (node (node (lf 7158066364012550996100) (lf 8322187316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 103364830920736) (lf 105015240155307) (lf 105015240155307)) (lf 69825364418591) (lf 3342681)) (node (node (lf 3288473615) (lf 126458467762266) (lf 3288473615) (lf 3288473615)) (node (lf 105016045559963) (lf 7969849227131725791292) (lf 105016045559963) (lf 105016045559963)) (lf 893027) (lf 139646903238686)) (node (node (lf 50031738740763) (lf 6493929531958414721038) (lf 50031738740763) (lf 50031738740763)) (lf 7047094345) (lf 9445818464107210014896) (lf 8322187269)) (node (node (lf 11275640964) (lf 6493974572352735019030) (lf 11275640964) (lf 11275640964)) (lf 16175079633) (lf 3244303) (lf 119853479051294))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 96768029491236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332287299617) (lf 3457381)) (node (node (lf 14027202705) (lf 16107143280) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705591) (lf 1153043563148984382) (lf 69823216705591) (lf 69823216705591)) (lf 130857723052202) (lf 425991)) (node (node (lf 12684796045) (lf 91268994875406) (lf 12684796045) (lf 12684796045)) (lf 14698520779) (lf 2105577) (lf 1144034161180262490)) (node (node (lf 3288670247) (lf 1153022669743390742) (lf 3288670247) (lf 3288670247)) (lf 65427317923927) (lf 3211553) (lf 688172))) (node (node (node (lf 1384601) (lf 131953878499386) (lf 1384601) (lf 1384601)) (node (lf 29140480991253) (lf 8560081975002093977638) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976446263456) (lf 3539315)) (node (node (lf 47832447049751) (lf 1008926171620704346) (lf 47832447049751) (lf 47832447049751)) (node (lf 139650796044462) (lf 122059750096976) (lf 139650796044462) (lf 139650796044462)) (lf 8523751535) (lf 14362386518)) (node (node (lf 17044242358287) (lf 122055320911886) (lf 17044242358287) (lf 17044242358287)) (lf 1062963875027697860) (lf 208915598770236) (lf 426014)) (node (node (lf 12416589993) (lf 8191093043734633545754) (lf 12416589993) (lf 12416589993)) (lf 53332287332425) (lf 3473717) (lf 963865983540690990)))) (node (node (node (node (lf 1138821) (lf 12482723892) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 6936768493214165762080) (lf 33538124849165) (lf 33538124849165)) (lf 14698496154) (lf 3244369)) (node (node (lf 13758505101) (lf 16107044948) (lf 13758505101) (lf 13758505101)) (node (lf 11511025036863824265240) (lf 118759067680816) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 62129454243881) (lf 95666437472286)) (node (node (lf 5973155865) (lf 7674638245168773726220) (lf 5973155865) (lf 5973155865)) (lf 127008023044291) (lf 13577312605488510795824) (lf 17046683655)) (node (node (lf 2885984291) (lf 101165002326036) (lf 2885984291) (lf 2885984291)) (lf 1071978771065127054) (lf 3514795) (lf 1008918473160097822))) (node (node (node (lf 303109) (lf 119855089664052) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 107762877497376) (lf 105015240155279) (lf 105015240155279)) (lf 15101321431) (lf 3473755)) (node (node (lf 5435957261) (lf 15033204832) (lf 5435957261) (lf 5435957261)) (node (lf 104466222637210) (lf 114361826410556) (lf 104466222637210) (lf 104466222637210)) (lf 909387) (lf 1105964)) (node (node (lf 12550627475) (lf 1153003977508569102) (lf 12550627475) (lf 12550627475)) (lf 14564270279) (lf 9445818463007429755056) (lf 981902375571374166)) (node (node (lf 88859811084653856798556166) (lf 87970996813846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 132506252353681) (lf 3277077) (lf 1080987063388209182))) (node (node (node (lf 79791760605869320014184452) (lf 963870381587464246) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318457376912) (lf 8560118002699601379364) (lf 97318457376912) (lf 97318457376912)) (lf 12986944728738332016672) (lf 3309929)) (node (node (lf 5570207763) (lf 9371954907919625748556) (lf 5570207763) (lf 5570207763)) (node (lf 34638307647519) (lf 122058944790596) (lf 34638307647519) (lf 34638307647519)) (lf 7584194637) (lf 12214902838)) (node (node (lf 103364428988556) (lf 7674638246268285353998) (lf 103364428988556) (lf 103364428988556)) (lf 14698504387) (lf 1777849) (lf 131950455947364)) (node (node (lf 3825541157) (lf 107762206408726) (lf 3825541157) (lf 3825541157)) (lf 103367511432038939215151126) (lf 3260711) (lf 819244))) (node (node (node (lf 1006739467) (lf 1008908577555513402) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 1153030367398641702) (lf 33538661720085) (lf 33538661720085)) (lf 827491) (lf 3219847)) (node (node (lf 118209782145171) (lf 1144034160576266330) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570601027) (lf 122060286967896) (lf 5570601027) (lf 5570601027)) (lf 8523735087) (lf 14630821978)) (node (node (lf 52228882915343) (lf 5903633724897170210836) (lf 52228882915343) (lf 52228882915343)) (lf 1062963875027648652) (lf 14093884496544902398014) (lf 139646432870430)) (node (node (lf 3959791659) (lf 7969786158045244817434) (lf 3959791659) (lf 3959791659)) (lf 15101272279) (lf 3309881) (lf 112161863598126)))) (node (node (node (node (lf 1204359) (lf 14630469684) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7969786161343779700768) (lf 1433647) (lf 1433647)) (lf 69825498701915) (lf 3473749)) (node (node (lf 9961376916589078724614) (lf 123159664394326) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101717040758936) (lf 17181311024) (lf 101717040758936) (lf 101717040758936)) (lf 16175145191) (lf 112159246352414)) (node (node (lf 14563877015) (lf 1153024868095590412) (lf 14563877015) (lf 14563877015)) (lf 4899528773) (lf 141303419347177) (lf 1035940073541779532)) (node (node (lf 93469629776035) (lf 1153030366190682132) (lf 93469629776035) (lf 93469629776035)) (lf 62127843418129) (lf 3260681) (lf 6711574558))) (node (node (node (lf 1351813) (lf 139646433460276) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 122056528871456) (lf 105015105872015) (lf 105015105872015)) (lf 140202699612375) (lf 3375457)) (node (node (lf 9731956877) (lf 139653010145376) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 122058407919676) (lf 1548349) (lf 1548349)) (lf 614443) (lf 11678048302)) (node (node (lf 10805797013) (lf 84671925010446) (lf 10805797013) (lf 10805797013)) (lf 14564335817) (lf 679987) (lf 1144031961552699399)) (node (node (lf 100617059360931) (lf 7010510428015306260502) (lf 100617059360931) (lf 100617059360931)) (lf 6107619411) (lf 3211543) (lf 1144040757645852702))) (node (node (node (lf 1646727) (lf 1144014369366966326) (lf 1646727) (lf 1646727)) (node (lf 1080961229026295952) (lf 8191210142822503530532) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123710025179297) (lf 3285391)) (node (node (lf 10403111059) (lf 126452159529044) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070832541742) (lf 8560226107782356140102) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 7315693613) (lf 963872583764852794)) (node (node (lf 34636831121435) (lf 8191183109130111352846) (lf 34636831121435) (lf 34636831121435)) (lf 12249124497688531386436) (lf 1024123) (lf 131950456045680)) (node (node (lf 7046897705) (lf 122055857782806) (lf 7046897705) (lf 7046897705)) (lf 122609976533143) (lf 3457325) (lf 17046683692))) (node (node (node (lf 9597722763) (lf 119860458373196) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 8560118009296671146032) (lf 34638441930775) (lf 34638441930775)) (lf 13134568226422340206628) (lf 3441021)) (node (node (lf 963870386017198214) (lf 972859989528608790) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1613893) (lf 127558247841886) (lf 1613893) (lf 1613893)) (lf 16175194287) (lf 819205)) (node (node (lf 52231030431759) (lf 6493974571253223391252) (lf 52231030431759) (lf 52231030431759)) (lf 16040730823) (lf 141304358887615) (lf 1008908577555300382)) (node (node (lf 3154468875) (lf 8191183115727181119514) (lf 3154468875) (lf 3154468875)) (lf 15101272217) (lf 3506491) (lf 123156980039726)))) (node (node (node (node (lf 1597579) (lf 16107044916) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 7969822190140798730272) (lf 34637770711055) (lf 34637770711055)) (lf 69825498701855) (lf 3424599)) (node (node (lf 783705509597364358) (lf 14362312790) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558541550600218) (lf 8191210153817619808312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175145161) (lf 123154362794014)) (node (node (lf 12416458905) (lf 17181016076) (lf 12416458905) (lf 12416458905)) (lf 5436416069) (lf 132507057660081) (lf 119855827861588)) (node (node (lf 88253503491431971867082756) (lf 6493947550754970746902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15101206733) (lf 3244301) (lf 981902372551442462))) (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 1153049058693939232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843297) (lf 3514795)) (node (node (lf 11879456909) (lf 17046683748) (lf 11879456909) (lf 11879456909)) (node (lf 68723570810925) (lf 114361960628286) (lf 68723570810925) (lf 68723570810925)) (lf 1941675) (lf 1080959577141149742)) (node (node (lf 12684845197) (lf 7674566188674247294990) (lf 12684845197) (lf 12684845197)) (lf 1663051) (lf 8523800631) (lf 119855827943514)) (node (node (lf 6715398561535624495238) (lf 96767089967126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1531272257522515988) (lf 3244315) (lf 426028))) (node (node (node (lf 1646725) (lf 119859250413626) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 17181212708) (lf 3959873587) (lf 3959873587)) (lf 141302345441489) (lf 3359091)) (node (node (lf 10182836929063844724740) (lf 117656066490454) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551866543) (lf 17181491270) (lf 140200551866543) (lf 140200551866543)) (lf 16175177933) (lf 1089620)) (node (node (lf 52229017165847) (lf 1153029266276384782) (lf 52229017165847) (lf 52229017165847)) (lf 114912724082829) (lf 208915598884972) (lf 139646432804894)) (node (node (lf 15637749927) (lf 6493974574551758274586) (lf 15637749927) (lf 15637749927)) (lf 999917878962077846) (lf 3211569) (lf 1080987063388209196))) (node (node (node (lf 10403045515) (lf 131955086458956) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 8191201142220318539824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 108203214782563847118798886) (lf 3359103)) (node (node (lf 2214797335) (lf 6051198665889813790732) (lf 2214797335) (lf 2214797335)) (lf 109964384813188) (lf 2089199) (lf 15436144742)) (node (node (lf 53328528793617) (lf 6493992585651732906004) (lf 53328528793617) (lf 53328528793617)) (lf 14966939847) (lf 140203706269886) (lf 14630469662)) (node (node (lf 11745452171) (lf 107762474844186) (lf 11745452171) (lf 11745452171)) (lf 12765696389844703002650) (lf 3350935) (lf 11677958190))))) (node (node (node (node (node (lf 548875) (lf 1144009971320455214) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 1153043560733065242) (lf 33538393350181) (lf 33538393350181)) (lf 14899962058) (lf 3457357)) (node (node (lf 9887652990688889487364) (lf 15033172052) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855785096552431766) (lf 7969930285327948841008) (lf 855785096552431766) (lf 855785096552431766)) (lf 1908841) (lf 3506559)) (node (node (lf 5972893717) (lf 87970325725196) (lf 5972893717) (lf 5972893717)) (lf 14430052551) (lf 62129454063665) (lf 1106044)) (node (node (lf 123156108083344) (lf 96766955749396) (lf 123156108083344) (lf 123156108083344)) (lf 999913480043151502) (lf 3162371) (lf 1015838))) (node (node (node (lf 1089541) (lf 139646433132596) (lf 1089541) (lf 1089541)) (node (lf 97318524510351) (lf 8191201133424225517600) (lf 97318524510351) (lf 97318524510351)) (lf 123710025195735) (lf 3359067)) (node (node (lf 5435957263) (lf 131956025983066) (lf 5435957263) (lf 5435957263)) (node (lf 103916399583387) (lf 104466221613116) (lf 103916399583387) (lf 103916399583387)) (lf 893003) (lf 139647037456414)) (node (node (lf 50031738707979) (lf 7010438366023221690382) (lf 50031738707979) (lf 50031738707979)) (lf 7047159881) (lf 8892402629997261095088) (lf 8322187271)) (node (node (lf 1368103) (lf 6789122477532624715798) (lf 1368103) (lf 1368103)) (lf 16174948497) (lf 3260687) (lf 1080983764853276702))) (node (node (node (lf 1630343) (lf 131953610063926) (lf 1630343) (lf 1630343)) (node (lf 11216124826914660876304) (lf 8560081973902582349860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1585320401457315920) (lf 3506533)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (node (lf 34638576082975) (lf 7969930296323065118788) (lf 34638576082975) (lf 34638576082975)) (lf 1941613) (lf 8926167092)) (node (node (lf 87971266199692) (lf 1153012773601722382) (lf 87971266199692) (lf 87971266199692)) (lf 1663171) (lf 2105561) (lf 1035951068523839584)) (node (node (lf 3825541159) (lf 103364159832086) (lf 3825541159) (lf 3825541159)) (lf 48934106488855) (lf 3244321) (lf 14362001452))) (node (node (node (lf 1646745) (lf 12483264570) (lf 1646745) (lf 1646745)) (node (lf 33538930286629) (lf 8560118003799113007142) (lf 33538930286629) (lf 33538930286629)) (lf 1153045214564909216) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 9371954915616207143002) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139650796011694) (lf 127557308317776) (lf 139650796011694) (lf 139650796011694)) (lf 7584210991) (lf 14362001415)) (node (node (lf 34636696870935) (lf 127552879132686) (lf 34636696870935) (lf 34636696870935)) (lf 936861435992506508) (lf 2089087) (lf 112155286732830)) (node (node (lf 15637815465) (lf 6936768489915630878746) (lf 15637815465) (lf 15637815465)) (lf 53332287332377) (lf 3424567) (lf 100067235512366)))) (node (node (node (node (lf 1204357) (lf 13690830900) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 7010555469509138186272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122060489179290) (lf 3260753)) (node (node (lf 918813498284261508) (lf 1015892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1405154423445192728) (lf 8191327243009885143088) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 62129454227529) (lf 1089566)) (node (node (lf 10268893333) (lf 96766418878476) (lf 10268893333) (lf 10268893333)) (lf 15503909063) (lf 132507192074449) (lf 17046757502)) (node (node (lf 11208532131) (lf 103364025614356) (lf 11208532131) (lf 11208532131)) (lf 1071978770662473870) (lf 3383707) (lf 112158508154910))) (node (node (node (lf 565253) (lf 1144034160575987764) (lf 565253) (lf 565253)) (node (lf 131404458762415) (lf 114359947362336) (lf 131404458762415) (lf 131404458762415)) (lf 140202833862871) (lf 3490139)) (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844155546) (lf 8191291220809935880252) (lf 855787295844155546) (lf 855787295844155546)) (lf 909355) (lf 117656670355500)) (node (node (lf 12550627467) (lf 5903651735997144842254) (lf 12550627467) (lf 12550627467)) (lf 14027399365) (lf 974931) (lf 1008923973201428566)) (node (node (lf 100617059377319) (lf 1153009475603660822) (lf 100617059377319) (lf 100617059377319)) (lf 8855446076609772716176) (lf 3293461) (lf 123153624596510))) (node (node (node (lf 1187975) (lf 963870384137617462) (lf 1187975) (lf 1187975)) (node (lf 131953275027624) (lf 7010609514903689986084) (lf 131953275027624) (lf 131953275027624)) (lf 1585320401054597152) (lf 3359083)) (node (node (lf 1812127763) (lf 1008926169741606996) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 17181474884) (lf 69823216672815) (lf 69823216672815)) (lf 7584194605) (lf 1144014369366392839)) (node (node (lf 103364831641740) (lf 96766553096206) (lf 103364831641740) (lf 103364831641740)) (lf 1679437) (lf 17248887001) (lf 9060712548)) (node (node (lf 7046766629) (lf 1153030366324899862) (lf 7046766629) (lf 7046766629)) (lf 122610110881991) (lf 3309863) (lf 15435874348))) (node (node (node (lf 1812045835) (lf 102262903570490) (lf 1812045835) (lf 1812045835)) (node (lf 11363464596172608782372) (lf 17181229094) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 843875) (lf 3375485)) (node (node (lf 819738705199775878) (lf 1144037459110953056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13356277955) (lf 127557845188696) (lf 13356277955) (lf 13356277955)) (lf 16175194343) (lf 14630838362)) (node (node (lf 52231030431771) (lf 6789077440436839301140) (lf 52231030431771) (lf 52231030431771)) (lf 14966989003) (lf 14093884496544365527102) (lf 12214255646)) (node (node (lf 3020251147) (lf 96767358402586) (lf 3020251147) (lf 3020251147)) (lf 14564384969) (lf 3359035) (lf 11677630510)))) (node (node (node (node (lf 1597575) (lf 15033172020) (lf 1597575) (lf 1597575)) (node (lf 34637904994343) (lf 96767761055776) (lf 34637904994343) (lf 34637904994343)) (lf 53332690034719) (lf 3490133)) (node (node (lf 9961448981879765196806) (lf 14362116182) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1531963) (lf 7969840217733447778360) (lf 1531963) (lf 1531963)) (lf 132506789404841) (lf 8926167070)) (node (node (lf 10805780629) (lf 104463000387596) (lf 10805780629) (lf 10805780629)) (lf 5436416071) (lf 132507057856721) (lf 112159246745676)) (node (node (lf 29140078370853) (lf 17181081620) (lf 29140078370853) (lf 29140078370853)) (lf 62128917192777) (lf 3293449) (lf 126450682986526))) (node (node (node (lf 1613957) (lf 102266795671606) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 127554087092256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114587355) (lf 3408225)) (node (node (lf 10805715087) (lf 15435874404) (lf 10805715087) (lf 10805715087)) (node (lf 33539064504365) (lf 127555966140476) (lf 33539064504365) (lf 33539064504365)) (lf 109412288176133264657432618) (lf 918829990421299246)) (node (node (lf 10805797005) (lf 1153006176531857422) (lf 10805797005) (lf 10805797005)) (lf 15638077641) (lf 13651140118577370775602) (lf 1144031962157006934)) (node (node (lf 127005338427555) (lf 7305658333195195957270) (lf 127005338427555) (lf 127005338427555)) (lf 46734814781461) (lf 3227927) (lf 1144046255204073502))) (node (node (node (lf 1187973) (lf 112162668904506) (lf 1187973) (lf 1187973)) (node (lf 131953274978448) (lf 108862657576996) (lf 131953274978448) (lf 131953274978448)) (lf 141302345490641) (lf 3408241)) (node (node (lf 84672462880915) (lf 139646433460308) (lf 84672462880915) (lf 84672462880915)) (node (lf 96114251522628260181950494) (lf 1153035867104346182) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8389501005) (lf 1008908580172857402)) (node (node (lf 52229017165851) (lf 103363622961166) (lf 52229017165851) (lf 52229017165851)) (lf 12249124497688531386380) (lf 1040507) (lf 139646433460231)) (node (node (lf 11342766245) (lf 17181098006) (lf 11342766245) (lf 11342766245)) (lf 122060287959238) (lf 3522861) (lf 8322187308))) (node (node (node (lf 10403029131) (lf 123158993305676) (lf 10403029131) (lf 10403029131)) (node (lf 65425170178103) (lf 1153022671488221232) (lf 65425170178103) (lf 65425170178103)) (lf 13134568224772871192612) (lf 3473789)) (node (node (lf 963870385950048390) (lf 5903597691702104670220) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042021443) (lf 17181687902) (lf 55531042021443) (lf 55531042021443)) (lf 17114718439) (lf 1089636)) (node (node (lf 86441664369572614550765582) (lf 6789122476433113088020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027382927) (lf 141304358756543) (lf 13690830878)) (node (node (lf 3959775243) (lf 103364428267546) (lf 3959775243) (lf 3959775243)) (lf 1008925627905540248) (lf 3522875) (lf 11677761582)))) (node (node (node (node (lf 1335443) (lf 1015860) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 101165807632416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364451415) (lf 3490135)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 122058139484216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16175145129) (lf 8926298142)) (node (node (lf 14563942553) (lf 8191020979543525720078) (lf 14563942553) (lf 14563942553)) (lf 5973286981) (lf 141303419314385) (lf 8926298196)) (node (node (lf 92370051022980) (lf 7010456384819777716246) (lf 92370051022980) (lf 92370051022980)) (lf 16174948557) (lf 3260685) (lf 1080981565829988382))) (node (node (node (lf 581639) (lf 119858981978166) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 6789194542823244169252) (lf 1450033) (lf 1450033)) (lf 53332690018385) (lf 3375461)) (node (node (lf 14026940557) (lf 131956831289446) (lf 14026940557) (lf 14026940557)) (node (lf 1548474) (lf 118760007204926) (lf 1548474) (lf 1548474)) (lf 1958091) (lf 1144009971319816199)) (node (node (lf 10805747853) (lf 87970459942926) (lf 10805747853) (lf 10805747853)) (lf 6107537483) (lf 7986798679) (lf 1035947769988956250)) (node (node (lf 8486285992611741450374) (lf 8191147084731138834454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1531270608053633044) (lf 3359007) (lf 12214255660))) (node (node (node (lf 1253521) (lf 123157785346106) (lf 1253521) (lf 1253521)) (node (lf 31339638579221) (lf 6789194543922755797030) (lf 31339638579221) (lf 31339638579221)) (lf 123709622460577) (lf 3391859)) (node (node (lf 10182981044251920580612) (lf 1144031961552814166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833775) (lf 1153049061244076102) (lf 140200551833775) (lf 140200551833775)) (lf 16108069068) (lf 688135)) (node (node (lf 34636831121423) (lf 108861181181966) (lf 34636831121423) (lf 34636831121423)) (lf 130306155323589) (lf 1711436586065690684) (lf 11677319198)) (node (node (lf 11879653541) (lf 7010483408616565243930) (lf 11879653541) (lf 11879653541)) (lf 122060220711062) (lf 3309873) (lf 1144037459110920236))) (node (node (node (lf 11476787339) (lf 13691224140) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091735) (lf 1153024870511509552) (lf 105015777091735) (lf 105015777091735)) (lf 108203214782563297027211302) (lf 3383707)) (node (node (lf 3825410071) (lf 82472767504396) (lf 3825410071) (lf 3825410071)) (lf 112163408068740) (lf 17114718383) (lf 16107217008)) (node (node (lf 1297054836638023696) (lf 90169885884436) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 14966939791) (lf 17249067249) (lf 15033171998)) (node (node (lf 12550758563) (lf 114359544709146) (lf 12550758563) (lf 12550758563)) (lf 12765696389844702937114) (lf 3547567) (lf 139649654702126))))))
set_option maxRecDepth 524288 in
private def p17581 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12da319c65b0cb1178e33485e28c2719a430946258cd2190a2fec5fd0c4918162fe86048c5318cc32645df8c66177a2e7c6330b9d020633580808a6f199429b45998cc614da2cbc65d0a6d01362cc804c8b23165c02645898b220132005c58900150a7621182cb024a0a6c29a8557053a12d429884af0ae21a04339862908050a662ad82988543156c150429b8ab60a6a14fc55b053d15762aa855c8ae3155c2b843ff8ab20ffa201c55908050fee2ac83fa87fb15641fe44018ab2100223ac46d08e911de23684769767010c5d94bd5873e2f525e5c4dd17952db621b8b9c967b00cc59e431180862db2119c083046506f602281bc837f01140df41c1808e0c420d2c045038103c602180f081e7010c07940f7808603da07ac04301e90276020809c811f00c404740e180660382077c04301dd00d601a81a4834300d40d041a3806a068a17dc03705f50bfe01b82fe85fb00dc17e4301806e0c02586c55516192c062aa8bd8921700dc58045878416081c48540818b0e002a03fc09d00fe02042624be3918a2f863fe82410fa52f7e0a7814900ee023a5eec1fb05b208ea5edc1bb1789239626a819b041d1ea6472841d082a1ea2472c8e508461eba5ecc5590aae23b25ebc4f3092a19f25e8c04707b92ec627585390ae129ae4ad821914d50a4e1498bd094b32bd452c84711599007600e834b17611f061f987c097ab13cc5e9c34307152f46148806a979f010c0228288979b27844d68165127d2f2e279839f0a5117be2aa85ee88fb11bc275854108f92e1e0f982c9179519c65c3867088fb06a423e4bcb89da15ae2aa856a979304142ca456389a215542b14bc789a2157e2aa855e8bcb17942eac65b0ba915862aa8560961707cc5854bc5892a2eea59fc49509de14922b5c55f167e15aa599c41f0ad117be59985ee96cb15545b2855e9787083c32186690ba52f0626085288be717cc29b4bbf89e60e942914bbd89ea07ec16c823c89e313c42bd4bbb89de120a313c6270cfe18d422346458cb619125dcc77105a220da23dc4e908f5164e333859300992ea61cd8ba900992eae3af82c90ee1203632186690ce916ce33585b28f830fd4035466d823a2eaa32fc6730cbe14da2e3c5c70f820ae43de45c785760af440641818302171c2db45ab8cda16aa5dbc0c901d12ed645a88a1083e22525d9c11501dd2ec6188838e975f0eb403545e78cd2179a330c6690cc214da2d0c66b0b41171e33385c68b3719b42cd4bad823e2eae060806a9753164c333860c8b97199c2e54ba7817601aa5d2c12100d52e8e0f682bb05392dbe5b78b0297430a742fb8402973f0a2414080d5022603c25cec4fd0af92d7e27f8b5e8bef17dc2ff86309737156c162863a84fb150c13e4b998182061a30ec6690c392e5e2ff85f68c97196c3254b438ab60b145a14b958ab6097416182988cfb0c3c240456b8cfa17bc2ab856b0a620a625c9c63708912e46592866e971f142c11f8236971b0ed420983fa9717156c092841707fd2e2606283af00d2095a5c3c6730c6d2e1629c84e90ad109f6072827c96b3163c5ac4b83873e0e225c0c34306c916ee5bf82b0825304a42e1866b0b7517262e481d783ae01325bfc4c3081917b631985ec96fb0ed41e64b7b89ba148a329c4e50ad112de32984b696f313c42bc458b8b1619c25a8c55909ae2d425bbc1fb09892dd616e84ff0af92d3e2ac858f16b22d3c3134b738cfe189a5acc55907fe0ff42568b588adf155c2b74b71861e2bf231dc53d0ad9163e2aa867d0d02163c2c5866f0c522dc22c6c58d0c752dc61ff8b6f894e15725b6c0d501ed2dae1f183cc84a7079c126424f84a6018412749b581ca0b340d489b496d30d2c1a3802496cf155c2ae8b65968e2d8e2ab853909d215aa23fc46f08fd2d8627c830f0909159626b856496bf0b742bd4b5d85be15ea327c4b70cde19fc327462f8b1a18ba5adc6730c512c8e2b48b230c512d6629785688c0f196c3034b578a162d5633886730cad2d4e2ab8b518cfa2d3e2c7866f0ab92d362728b4b8aae15aa5a4c1fb04752d1e59f867c968b07ac120821e9687097414c45698aae15a25a0c627167f19fc33745db8cb6176a59ec0d101c11656147804d0bd6075e32a8594833f00d40eb819e952f02a40bf426384be098c54b419f831e067a59dc2bb0be108ce11982a90326080a59cc345098928f651e850714612cde50c85771435000e08e81868003001c0018001009a0c142c886018cd6180259ac55507fe189c599c58f0ac719bc2b14b318aaa17bc2fa858f0b1a19bc31783ff094e158a597c5570a7a0b442b845f38cc219a42f94b2d88522c52595c05f07ed2ca61d883e307912c9e280838e964b19fc2f74b199632111a591c58b0d012c2623684d516112c861f18446963f16dc33385a4963b0d142064b1b824a0a8258ccaff0c692c5e2198b158692101a589c433081d2c3626c82bd0abd2c1e2ab8b128be3155c586858f0cde2c1c2f8858b0d022c4e2b784a30abd2c463408b0f8ce617c2586c5570bde19f414d85310ad92c2e12d82989613066c23b4b07853a12a42af4b058aae189c314858f0b1619bc340855d094615a2207c349081d19462ab84ed03d615ac25b86810ce61942581c55907660fea580c2ef06520bf257fc67f0cf92bf627d81bb09092bee02f806504ad) (ReplayFast.packedGroup 6 0x6040734ced81aa2eca595c063165506fe0df801b013918a6051862899d702e412a822d04560a025dccbb910d2212c161878897732ee416282cb0edd33a605a807580ea0272673c06f010d3396408881905f2203a2d9c5c30b66039a671cb250bc1338607e80e897d3134c17c8be899bf104c66ec3b507f9336e2cd808686c30cbc05f8361075d33660ee8552967b0d241c546f9821e2cf2362c6c50d56066c37c418f831e068266bc1ff0555304e2428c130901335605e80c506d1147605b8c048a27147428984c499a70d142054cd185b615f265dc2f91975333e29e8b4a999b078401a4ccb803e068265fcbc5167e33240ec8cbe999313bc24a8522998f14ec1da8b0498ab31545db452d983215a2295c52d097214aa662c11101e1330e12c85430b2d2cce02f80ee95e70c3c1eb4ad18a762cca4cccad113322bca213c427081d33060ef824c8bbb109c614424581560914043859b0bb932fe062824c997b19143164cbb88e60d5465cc6090c8d10ae215857883c7078c01a4cb786660c0265ac4e5099a0e4c2844cb383da0a62658c415170932be243823f0a15186630c8656995b047c655c0c3030d17b624484728b532bfc2b440098572157a002c009000a025418286050b51128624284a086db0db425d83668b5f07fc158428b81ba0a2c2f685ae8a1f12f4261836a866f0cdc1d7838d8a2e143c2624387870e0e325e9c0c5075d2d5e65383ae844313f45e941f5897212fc1b541f189962d5a040c3250a0e087c11081f103ea029c0404ca989f606ec2414ca786ba0d8c2624ca586860daa555c0b51555328e1e083f68b97172c2ce808681bf16ac06f45bd85de0bf22dbc06d0b6d168e2cd85a28b6b03742da80e88b6f025465185a28257033c09580e90b6e16f2651c59b011132865a58b1105312d5e5ab855c8c53056407e8629019e16942db80e89567171c40f87d3056e219a555c075011d288e5598aab0886288a64fc80d08e532762988298993702940518a128c5301cc04a45918162029c49c427f84fe03d2249c5910c52124a64cca17151a1114544467f865219fa64bc3b10779325608880f498fb13e40dc84848b6b16ac2da493b82ca24ea63dc2db18f631f2649c2db055932461f1844898c7134c6314c8f85b232360fd82b299170cfc1ac4c8983ae188c1f44c8783760a22642c0d501e1320e2978c81895a0fea63fc56f0946157263ec2db0af531ee26082b298f30b2c4324c738c6218bc5cb868718e519f627c867c88eb066c23a4c7785a218ea63ac4b5054131ce165856f0ada12bc29882a098e30b4c6364c6f8572196a636c4ed0add31ae2a2848096bb13fc5ae4c69824a0a7a633c19b04dd1f8626884d90fc131961d983fc98c70be423b4c61835209f22f4cb69098914de2f4853698bf15745a3856c98bb0e741a18c2789f2309a62dc4b107f5316626c855c98af09646284c5589ae2ff2629c10f01dd314623785410cc1313e2438482989b049415084b517152e560f682bb17291296252855c98970c4415645c98b9205fa30fc61f07993126072854316d70ec45b54b7d81ca150c5be4c47822a03d20edc1db0349311615484c4988712ac2b44c4196820ffa61fc05f075d30f608880ee98772f945a0866c8b7704c42dd4c3982622c7261bc1ed04b60a7a61ac501098930ce1f185610ce21122618c2b103f60b9a617c681185b162c2ae4c2b89a2157260dc3b3183530a61a28406984f0c3c1c24c2589f20c3c240854b07ad308e29d83e30c6a1122610c2f906a92c1658283fb094e12b42ae8b470ad1306e3338b0507f61a0460d46358c6e18d42c58aff183f15742518568983b2bfc1fd8c1b895a15a260ccb470abd305e30b867885370ae42af8b910535187e30f8598982b06142354c1383ba06f2608c6790ab926661dc8998981f2d6c1fd4c0d86060e12605c07f071130262c5861a980f197c3404b8d85f22e32602c07d0139300e1f18b938cce2e4a600c1e505292ffe0fd82aa968b134c5a24b8d971a19b25fecb410abd2fee26c855e8ccf2d6c2c5866697f30be45fbc3e317eb0ec41dd4bf38b6616225f8c39d06860e125f7c33f0c852fb627f857897d7096c1504be988e62f9e1dd86170c8d2f9626b855c97b3135c5db8bcf968215725dbc3b517630cfc1fd4ba389fa10c42bc4ba19282056c4964b9f83be00d25c6c3bb0c2618aa5b7c0d501dd177e19f83fe848f16442ef824696a7109c2034b4585f211ca58dc4fd0af12c2e30e83c8870f12fc1c3467f85de0702339c62f07f5020604085888cdb0cfc581466b8ab62e8203fc04100fd0076009801c8cd32f3c5cf46678aaa2dba332c4cb16a5198e2ad8b1a8cbb155c5d8465b8ab62c2a32cc03b176d11ee237847a8cab0794336464d8ab62e8a321c559171919062738b448c77155c31d463d817a095a239c46d08e5037601580dc833b00b40ce40878052021a044c029011103ae01d80ea81d300ec07440e78076039a049c0390125025601c8094812f00e404b41ad807a06b20d5c03d0355037e01580de860b00fc182456d8aae15b230cc6730c81165e33f85968c1f19fc30c45bf8cfe16fa2e6c6550b99167e32a859e8b4f19542d346038caa183a2ffc6550c0516de33385b68bd317fc2f445d78bfe175a30fc63d0c3d185e31e86168c1318f430444b78cb6)) (q (ReplayFast.packedGroup 6 0xe7c1b24def826235fa5cdcb0d057a066c5cd86749b3f230c33e889e96f70e7c2798b7a986b07ec61a44b7867e12da14ec2cb0539331e20a8cc6800b0c5c002447f8a7211fa2bcc4dd1b3d11d626a84748103139c040442f885e15e26f6c39f07092e5626c8b949bd710dc58a4de9845236c26c0c0af1b01379e5ad86429bcb138c2844de3903a1f8c12087bc995f10b465745b5819216d26f0c1f30531377e1a4840c88072c3c5ad84029bbb13cc1c44ddb872613342864c7589ca14222f4c4f30bd1100e63a84029bb3156c0f684cf096d12ae12e855b082a0ecc255434b955602f41a5838a96232d6c1ff466b885a118a14ec29d162219aa344cb970d1217d431783b5083e15c425684028473130c11c4dd5861e0f7a162c25d058a32842af8dd51bad034e0698d588b3311b417c859898bb10b462e4dd799422d2a6eac66f095e2c945a14db783e6333a6d7c4f31b5d333e2f78298972b0aec2f78b94858710841614c5b89ca333a5cdc5e304dd2bce26e80370062367a186c30d090907e60fc8663899615722f9c30b05e507e633a866f0cc22dcc62d41b783f206da255cb9b1b6e1a0c255866089670c3c5798ced07bd0b0e161825d0ab60ecc09284b3080612d425885f30cc512ce161825d024a12ca6dbc5590ad21a0c6db86809ba7096c1384dd192160d92671c25b03da066c14f8ce304e1373e1658cb29b8b0aec6e28bfa96172c2c341447f89d211fa6e6c2bb17f5196e15c865a9b9713f42bd4dc9968231926e3cb2518d135066a0855c9b8b2e443264dc3830e36326e0c131162536fe50789bb02b2252a6dec4ed16952c8e591866c98e704942118c7307f936ee317866c9b73265c57883b9159d36de3308b5b18b5149e279839f0a4d36d620f8c1a9a7704c46474cd38262334a32dcd3b0cb52dde27a8b769b67108c60d4db183b209326d7cd23179536b627f8b769a330d1468c4dab886e35c26d4c437163510d621a85789b4f0a9c2624aa58aee2a926d2c4dd073e32926d1c5f718c936864ac89c902b228a26cfc39f06860da26cec32f0601366e0928d609b3313f46684d97823e061a5ffc2dd17fd13de27b84809b2b0cc41804d93890e19f25c6c3b31719364626e836b868a0daa6c7c0ed01ad32be1ce8464878b0f1433041b7836e32ba6c6c0310066051a6c5c501071536260b289649b0f0114023848486af0cfc1ab4d85835219026c1c131084d36061ca80a90a1a12b41ab40dd819603722e7c02b005e0efa005c5cf001535fe1a484290815141617c846d067e13343228607096e2d142828354997332e464545998776185c2cc4d7d85ea0e441b24d7b9556051a6bcc5db0c66087c2858c4f834e313a6bbc4f7090535d606980e08967156c31586310cc22e5c25982a09ae7041c3114d638686358a1b3c38506da0ca41b34d7189fe0b7c2be4d6f811a022c04e4d6d82c2252a59cc4dd167135ae032805f049902f605e808e9ad328644ee81691349359e0f2824c9acb24fc4d68173146928461dc8a109ac70e741c542af83f60aba646c2dd191935861d9833f08010bc617882fe9abf255c5128d5d82b2271a6adc2d917fd30c661882ac9ab3046c070430d808e0c340124d57833e08dc11e8d5583be3532605c4c10986302a6a9c11501e135461d984009a9f031412b4bb397660f7a6a6c0b904ad352e546898707722a12607cad1076a107c6078680995f13ec11b8caf09052fb62178bec988b0d24622434d869a101a620c33f188230aa6a4c1eb11c9351e2c0857a971f13ec65481bb090e2e3a69cc66f095e34e2335c423024a15bc2b684af095a14bc3354d458abe2d1c63b4c19961a2d1c6384baf867e2cd233dc2bd03d6090458688e50baf175c33d4b4b98322d2a1d5c3ab175d31be0048b9118dd34f6244847c9967096c15b8cb296af02fc5ab4c2f899630ba667c4cb1a79037e08380de851704141454181819e0602002c0a70009300e2098c02982713dc60945bd89ca333a199c3330b791a9e20e8c76821f043c3534cf788a233da6a1c11901c1326e0538c9a8b2302cc2c8427f822609fa6a0c4cb0fc1196607d865888f714e423d4075816a01d269fc03912d130be6178cce9a7b30646674d3b972e19ec2b04d39964a0a62650c4a3095232825d2c1e5174934de0ef81a09a6b0b641264d33807604042c94d3189e6149c697c4bb071534b61f683dc9a5714041c44d2981723012693c4f3068613742624d2589ae0cfc1aa4b798afe2de2691c4dd06862f54690c2311a3f02e403f4b5596aa143268ec6890add0d9e2de83669a3719dc32284768bdb13242f64d19886a101a68bc3d501e1188e0eb862307d5345617d8d0b05e20e12689c459030d344603d81c09a1f01b405080888c430cb403543e98b7217fc18240df87d2037c3104d0d85d60c122d9c5b302fd16ae2d580dc9a170bbc19482fa9a130cc41fb4d0788722e72682c3170609060607e8151030203a2681c949016e061a2dbc0a10b6d340603680a1012916ae2d585c502fd13c62bf84f08d4f034407846a58d4e1a940354cff801e00540354cfd801a004c0354cfb85e20bea03dc4f9090501e603c807b098933e61e88cf499ef0cd408a83d107ed33d608a8c8486f70dc41bd84c480eb140403a4cf388722dd2678c439163508c61138231098933be07e80cf02a2) (ReplayFast.packedGroup 6 0x1a3620884230d1a3094390468d8d1a1cfc33e84871c521cea346c68d184a2cb43a3468d86a21cdc1a884cb09ca03bc700871f0d6e1ae41c98be50cee18cc28484870d1a03bc20e8b850cfa1aea38fce1f0d1d1b1e1c98ae88c9f14ec579435192761aa44d4871f06a20af4361435183d613b45a989a90aae2f1c32786770c8a2ebc1a88b090d8d2ebe5e386770baa2d4c0f584d70426066c36144ef89de391a5c5c2bb0ad52d4e47a86fe95e710642b449a98dfe1b0c01880370dee15e436c898b8d3a1aa249dc0ef0d6523d657986d8901b0964215474b89ae2ff43364737968e198a399c4e505a230ba34ec2f90e5d19a62b0866f08172c9457f841d05963272077c6c30dee1c14354819b08da1a74077805900ae016c02e82bd178e19dc33a866f0c8a178c57f8e711612121c1db86cd081632a433443b78aae14f412c8597076e09c2397cb0d101a2c2236ac58b161a1b0a357c41f18a919a65c286fa886b323c5b881bb0cd110ae236866085872e2c25a8e3284bb135c5d740f393be24ec4d440ef8e161a7412e80ef086e2dd436940ef89fe09741618dab086e10ac14b805900ba03cc02c800f01de151c1ec42c3852e016427f825d085601745ae843501e70fdc079425d80b2015c007800d04ba2d7c09982c3087a370a161c25d16be2d743788bed0d1e1bb436686d305861b9212ec5810de215fc37f805900ae16040c3868f0dda1c1420b84cb1b92048c6c640f380b2003c07986d30d9a1b94347825d0de11a96084898a84bb039420d83e311ea097234ec05d00b2016c02b86dc8b8713642e1440b8d3a01ac205868e8bf7075c2fd429b84b6135c14d440b8d3a01ac352872f06922d4c352869d00d61cdc21283490e5e10442058def02461b5416586af1b8a1cca39cc2f916111cbe39b8425083a2c5c3974737882235c438546a58d3a01ac2088d710dda1c2c211868e8d3b10446b880430082011c34e8b2706921d143528421082e1cdc696874a8e5b011402084c3097e08f234ec0470082010c2088b2706921cb439c869b082a34b434e47398822011c0218423083a34b439c472d99761094211872c99771a6420f869a99470bac026860519460c125b2c7ff0b670b2c3f543e989b238b2074c15101fa16ca025c4d319750126024804b07d203a22e3c5c7116516d607d85b48b9b04440c343db89a22d92147c043008e0f6a0d5c0ff04f206ac14785cd0bd506ae0e38279035539ce451819b0f9139c637b84750d51333e02080450479170e0f68cce8127024c2d0c5a10b8605fa737c06700d20a5272ece5d118d346e2688d1b185539b610c81768c4b11d43128675161939ae15e87d49cd304e46474e678b8e2322732c2b3057d398e0308065030d398622f8cac851709ac14544a18672128272fc25b057209ba72ec7ff04821f5272dc26904d62942292c4bd0982149272cc0c11acd2e9e19a8ba69caf1fcc12087c89cab28e4574844315ed394e51c8af1088a2ba2697c4b91a5d0ffe20b83fe885716042154e51893a127c03544038692100a727c4fd06860e3a726cb8510c5392e2c58be4970713cc023804106862e0a724c4f309760dbc291432d865a0cd41c24e47892a1202722c043008e0f7a720c8650f0a390420d8e4382622c4c44d4e419bde22c2118c23100fd1b7636e86e100d5314e0688c528c43011c3104b439552263c1dc8ab08d131a0458786830bc61a142ea864509aa07b412d82b7033611d45a1820f04de389c13884770642074c5e444af873a118a201c4fd071d0a8620f83b50d12100c1508681095e15c26c5c3431b15389671286849c7f14ec21285709c7b14e42b84d73815a35ca327c46d09a2193c5e345ef8bde0a7a71dc4770c4a19d45e34e398c8a11d271bc4cb0abd38d60ff82b29baf14e42964d39876a107c29d8b04994313445b34c4f9942375c69c855e8c83139c265855d0cee176c1208641189e07c26f6c3431bd938ce0928c690a6a0ff264fc4d1193e30aa718c34506c937ce26e8df29c5338a45a24df1869213746f84e2f817208ac6d84e2d85960aec5a54e2b85a220fa714c80d17c9389e10980ab041d0846713844b015e02a41084e27816602b41084c1d96e630722d4c66f09da16a2712c6451689388e5a88c769c432b040af896490032004654884e9c3f10746384c97968e15ba63ec3e3192d081625a8204984f37541878c2718fa03b45b44c9d8ade15b42578c9c9c3b30ac33a86130cee181c1d982f91876349421f83ba8587150c1614e1b80ce061a6b7c39f068613cc5ea83851ade242c2bc43bf87660be41df4bb397660f5a255c53d095536d629d8db48ce313942b7461f8ce22f3a12ec3b107c6156c12e80e50a86187a70cc2b505612ede2108bb69c2f04947094dc99b92157270ac4891bc916ae06581030b550b1629e82c49c2735845a08be49c23157420b8dc89ad72d1c2b043599ad62e62102c20506b1383e3368cbd18c538360af89689c1713f41c24e0989ca109429d856899230cb40e04bcf883632425d8c4d70a5e2f3c5d84e078182095a608c58f16b215bc31784a318213816105891c9c0725ac0ac89d89c0310646ffc53b0ca537f620a8c1a8cbf096432f4dfb8ade37e633386808327064c1424df788760e12111c1d90326088c0de4df580da024a65ccb4505f232e26f9c3431be3))) (q (q (ReplayFast.packedGroup 6 0xff246dc42311b60ecc33385610d0219bc2b78b731901236e21182d105960b4c6d98db50ac214e433b866f0c8a2dcc5ac812311b61fc43fc867d0fc61eec24384750fed236e46d8c8f10c62dc442d48db907a211433e88090f7e121c23a8842900b31945a08bfa900307b45c541a18a7610642b6400d808200320c8c19103411f06083810b021a25da11dc77b0f12107c3be40838032027203ec07d010608ea089c11f07ed00c66ad8c8f05be0a04144803102261bda3d5c5011bed038e0718bcd02a2056449a479d93ea25cc13589e48eab02e4035474d8e762ed23a4c417024a368c6344747963219c2238c20d08e21f3239fc9f31402141c50446098336182239dc73b083a106c20b88da8e771cec3d584130f411cee20c84150f391cc625e84b9199d124e034806507ed06ae23883210925062e0c581aa8e430b2c20e812518210a6e091829a8e3f0b6c278470b891211d2304c3b3067e0be46318e0f0e0a191c21f860906a91c1617c8be718c51c0e0338c3e8447088c294442b899a0e4c6f2420784b610aa0bfc20704ce1ef2094c12902fd1bee0608cc08517032c145400985720022259cb13086606e425946f79a0e03c237ac87d04821fb2375c63b082a36ea36dc4150c7615b42b7862f1905197e08d8d088ae314f431d862f082a155c1d983fb095a12c42b8865f0d0118ee20a86870ada1054343856f082a1a1c33886db0c7614f442384150dd61a1c24b86710db618ec45f853b16e2226a375c4150d0e19c436d863b09da201236dc6870cf2105463f463b8db61a1c20a863a8db710543438497118118ee2b6856f0c7614ec276849517ae200236cc0e316d5125e2748e3c83bb2c7c680407980f2023a0d9c1b3092e2eea0dcc67d16c207740dc830f09f2361c36c83d71baa03b408a86c3001a0e3a368c34319aa02e433f8388896f156425b46c18afe33c22e7c6f50df61c0a23bc7030d821b6c2e786150c8a1bd4016802f09a211da1d6c3ad18291b0638186eb0d821bdc6f786d08def0ae437b85e30cea158237fc02f0de22aa211cc2391a551bee016802f1a351bde016802b0572374a378c029005e00ac48c814513251bb6016802f08ed173e1d985ce8bcb09c42f282128dcb0ecc2e786150c0e00a401784d7191500360068ba68dbb00347284621801a188236cc00d184d17a600685e8861b003418643ab801a0eaa36bc00d17491b560068bde8527003414946d3801a1f02366c00d1759195600686548d8700345b44025801a0092035c00d00d51af61a988fe8d770c546514209922a082452941db834a076c66c46b9992e38da35bcba102e2057c4d746b3899a3602358c2cd18c103a606780e88357071c0d542a18a760a82102c4a9040916ce16985b2896710cc25946a989a632e2347c42116f91a3615b8ce28d171064611465d862a343221ac2d90869100e21b84028caf02846fa45ff8232046c2a94505897a302a270c4f31a450fa62ac850485db1054582429985321e1a148c291145628ec0ba894085331dc415d875885230a44562815f12d50a460b1816112b500262c58b0f04b600242548298843338e434241f98082011c1c384110e1e0bb421d8349071234ac27984f90d2607e435e88bf05a61974340858b043107e638782ed008e01041c3843b0d260d241c484e103f21cc429d87490cae1b5c1f486b083f3011c020838705da10ec1a4822305220104023870f070e1a4c2ff8411170a1a042c586630d0e16340fc87168caf04c420645ff808e01041c382ed08760d241c484f90df907e61c981f885db0bb458b86ee85db0bb4379870f00a2013c32b81870bfd195e38886571bfa1c5a32bc0450a722d8438a45ff809e004c0478041008e0e1c2088051002a17fc070814e8bff0ad4370874b0e0d169e1a989008a27275c4b4815914710d964eb816512d10c160a9892a85db011c020834304460a461b2801700aa0bf2111c4b909760e2210cc75518561d320fcc041008627444b08159089507864838a2f06a628b203ac39d17e20e1c03a81f4835b19b465e8b4481df198c5a38e00819b03545998c0481030e0c1bf84c480bb13745e28b3f1992088c1a18512801700f400581ac800f169c2ff8095000e0c1202dc1e11996350a02cc2910501015e6e5843a806f086c10c8a688067253c4a2821712b100c615280d50511009e55e891706a62aea008cbfd1aa1003e1208d48801b00c438580ef0d660034346805d0dfd003602e86ff0e0a1b0c007893b09ce1a7c26582c109fa0174077805900ae0034008805b18de095436986f105b602743478187037a1b3412c80270dda10dc59e83910a1a30b432b40278d16139c26582c10aaa00cc0138037082e15740f88b370cee19d4243817b0bb618cc6bb850d0df606a4628848d14c2260417680cd0101003e0078d070d861c142aa805d173a2db420886ff0dca1bb436683b504b2150c0fc400f9a0e13f42bd8549001d1a860af81711349003e007805901e20a0a34fc5811745017636187050dee23d402c805700b601744c586dc8d2f29fc488820d14911a3612086a8806300c4382435184d62622018c93b0d1a0d4427286a90482132c018803706da0e4428686d50cad1a3649d868d05a61a3a346c6d90d1a392c340468d86a219c45a68b630a761b9434686970d4219f42438e290d3d) (ReplayFast.packedGroup 6 0xb1c434447188e22a0a250c4150f1111c66b68a0e814b00e44cb8aa3152a25a456e80a5159d00e601f803912bd029608280a50d750cc61988d1483bb24744cb896913ae077432c41c5938216d44c4418f831e0712177c1f505dd0f2e26186c286a716dc4b4427995ca246c1a98acc84cf12e425e8236805700ac5e4425584aa26c40ab815d134109564f089ad02d228d20c5c18b13c626bc0b48a3a846702ec602418b831605440ab89d881d700dc4b34077952601dc487408f81d62a540498a38803b2aac00e808e843b05840ae892c839726bc51d81731281064e10e8a6c832326044b940eb81d623da049c09313ad062e4d1815d140d01ce03985471635044e0e58d6880ef29ec5228471150901ce03b80d300e5038e133890480ef10c42a680e30226140c2a38073066a064427e857b00ee33e42088b57055208cc0c982150315064627e833516ae124c0c8421d84f2273a0c5ca6f14ba062c4eb41138a96044a0c5c18b120d044e24980e30a8e140c31e869681c7044c071807302430a9415f41139212053a071c5471b9501ce21880e30a8e01cc19a8cf707ee044c27e8121023608742818dcb011605245ab82a30796064a10ec073066a0fdc08d8113028d07363af87710f0e196c3b240e98b4225a2039c4370a8e124c595850301c6095c03984ff0af62d746238b5f1b2e10441f080e9070208d4250821d127503a607c8305060603a207cc3431a5501ce595849301c6151c32f8ce91b2e140c12a81cd09fa0d0c1c488ff0c420c1407c8763143627cc03989528cbf2cac6cb865f01c5259e3b18a948cbf197c1b6493b857e24ea133c99d1306099c4be493b85322ae2075c0af01d5164607e8109138907362c881cc8e7f1f2c15e88168b6f16dc48e436586ca281210ec9b70e7e054449d821d0a0e276a118c37f0461038e21880e2926f1de43c3874b0ef9038e07184931656140c12b40e381c6046c49b833508a20fda049c0fd123a024c4b449378862038c08d854707ee0ce434bcae9152a141c57c40e38862038a182c9930d2e24dc0ac89a281c7140c2498b2b04ae151c2818b2b12ee372c6cb814715562ba42a380e3188e152c5ae8c7b136e1cfc54a83050a0e054c4b340e3806e038a4bbc335075d24265958d968d2f054c0a8892c860b0b0434b421d921227ca071c77707261dfa01bc97701c60c145e64033806e00cc10e8a80936f28f450d49b1940605444ea49a9854a1b52074c29901d126964d68171127d0f2e64682be81d31de43bf87590ef61e1c3be83b3100a30cc33385910c360f241e5854301d10bbe1b6834306620bf41778384840701dc047419385c2064c101499f94fa28340ae89b8843b0874531499d920a09b41348a3e9337015402883f6845308a412a498f845a2c9a3b9c03b0ee526161988cfa92ef038c4d0494d8b9e17220e5c94d02ba05444f841c5838a072c51f81cf14e9197e32f814683cf079c3aa496f935a28a40b389e0806f00dc019476b8f0612243c045c58b8a1daa4b6c1e71a9924be67f896e92470af43e14905948229c4135898491fb0b6c141480990120af43df48f98a06093a47ac863091221823c7c02b0ec3040c2e440b3857e052200dc01b0ec102a605480b28ee700fc491476b91f225b407f8976838b072c0e240a9815e02a2059c0a9016602ac4824767805600b401488fc8ec71d7c12087588d87065436140f391ea03ca3b0c01f02651a5e34b878d0ed61dd43b187af099a31ba34bc3930ec21dcc3b3865b0f1d01ce03985a08cf71e043ac87650f0e19ec3af41c187160e1c1a381c0807b00ec01e4591815e1642079c0f30d2e24bc0b8899a839b07342c8494d933a055c4df4933808e0e1a2e2c1031299073605989328397074c0e581d1031e2932049c06d02b22a5c04985c50482336a0e2c1cd031f070c0c781c4839b07340ea8a46807b00fc01e89b6931b263452581cf154126360e681d514b525fe02281d900d5256e4c6897f04ce263a49ec26904d626c2490c0b70b99243648689e902e22672486c16b02ca26ea484ca1b02a22702481c443088a2a3a35bc6b712b628ac0ac89ca8d4b1f0435248fb815a02c448448f9820a040c07d89a68eab01043aa48f58d2e23d40af815b12410c5e18b8aeb06362b5a18bc325062e2b7a054c8f9015202c448648f9920602b450948f791f224e405089028147028c47d80ad014e23da47dc905014224f2051c0a90162028c47d499393c625040b289ae9317262c495815b12b1262e0af8159139126064de815902ba25424b7ccfd0265253608480fd12dd164664d8591129925ce49c89a502e6286247cc0a9014623e24b5c43b0e9a2bda4a2c183030a01aa37ac6f50f851ab635a82410d5924ee5008a3102a2274a499c0a5127924a618b8ad88653011c194806a924f2b9c2228aee924700e449440eb814a02ac47b40c9819203aa48cc7cd04821fda2d0c5a10129000e0618002922f1f2c12087f4922b02fc1d7491187aa03da483ca9f0aee2a8a0e3c1c714e607260e58a4a838f07340e88a44838b071c0e481d3038a299a0e4c1c714be072453a41c7838e07540e88a649203329c04748ff822a188247ac99f13be056449946978d2e05ac0aa816712451a5e079815302a2249a2c3cae9123a0d4c56742098d2e161c10440e797e6039a1fec3b50842)) (q (ReplayFast.packedGroup 6 0x13405f8b9f1b2a01ac10b83f107c222440c980f9044a03240e581dd87a2153414141cb8126079c52c88bc81930a9406483d10a9a0a147178036819328d4501825502a61be46bd8964814f25940a98a0280d7026c15f804d07e20fbc15a83e117ae029c20880bf019208bc035888f1076222444582d1194101ae035826711b60772064c8911602072a05fc54b16f5029e026809b09c236545cf80a715ee2b3c52e84151ce63392053c891032603e457b404d962e0afc04d804d19e6093a026c2bf000a0ad41f0804c80d70924125862100d613bc38386ef017e1bf204dc54719e22c5c04d821b014e22144438415111e2f5c064888b01d221c2053c09b014e086c11488a1056a1df4133c41d115215843378aff0d4e387c5c2883f0fe610d445242298136086c15a82670452236c5eb80c91182029443f4229882a0324117421b91220ad410d40a7856a029c114828b10da233c14e8792851722143bc88590e42223a114c09b014e08a4450827b856a099e45988db0efd08a615a82290efa217433488a884530ad420a80c9045e236c11486eb10fd08be49b877684531e1c113c2cb10cd029e0538890844b1e445c687b281f3105c2bd876d0eba03e43d9421b8f1222d446488ab082e1d2c064888083bb2124454887f0ffa0b3c37540a7814e22d20e5c84b1156208444088c3117a09641d985410b31029e04d83e1014d064e47688cb0fb620bc34e88e8814f232405388aa82b3155c29c8c071709029620a84e9014903e626d860881d32d445c240c99796153c062c4dd0a4d029e15a85610cea184c1d983bb05ea22f470e8df31101026e00282b507c2026c58b804c81372c5c00282b5114e231c432829d0f090136462888d118e01343d688e30fba20c42118db31832201429e88030246323c428404d8ac219bc5b988a7082a01346328b9302aa1e12026c4150cce1a0436d403d89a21f32006c0bd028d001e68785a30cad001605383cf07a2001c68385030b0a003410b80c50782001447c8227013608ac074813b027a00f402085031aaa35344b687670386079418b8ae90b8a23ec02681d7032a0afc30285b9025a00941748aa31a0a064c4ca80c9139d03a60068005000e23e41138e64800b029c1e783d1000e341c2818585001a085c06283c1000a093a053c0071a0e140c2c2800d042e031407480a7027a34a41778b170a020cc451c8ac315ee161c0b1857a814f03a40038d070a0616140068217018a03e4053822b1caa2ba451c8a6f140a2b0c4eb80b104f633ba07cc0e90a06003410b80c507a6093c280838506861be46bd40e9800e341c2818585001a085c06283c1070e0f4c074813d02760772074c0c50a06001c6838585001a085c05385011b160e2c07484c30565029e47c800c800f003410b80c50a060f040e583d1079e10e42c2824f045a001669580f9130a25a457489d714722b3c56e80a702b20c7400380050b7233820e5c0c50a8e003410b8503056a0f041278501045a2cf41c583871b160cf41e981cb1caa25a44eb8a3904521e4c3d187af0c5213340084217823e2e62074cb1719e20ad41c383d301d2395457482290f621ebc3c987a30eea0e5451c89d7058a33bc709418b89962d3a090c225045e1312062ccad0a0600340628d070b0a0a2c1c882b5024210441bc86b7047e0f8410d87868243140c006833517a632b4062828b0722099c68385030b0a0d0c00682b50d6e048410b823f05221e1a090c30f09f20e3a062c547018902ae6b280ab13aa05644b240c5851632b4281800d19e22c5c062818b16c20b041c8823f056a0f8415382c306f204841b242c384ce072a153c217052208743dc87470f5d0a462658b551c6d0a2e281800d066a0a2c062811512fe010c36b83d307a22f4c1a18cad049e1404593809b044e240437c828119da051a145c3d307a2140c006833517a60d0c4c7824e83bb0a440ee426786ee0f7a10dc4cb0abe19dc33c86330b1a143422384e50f61085e27284e30f6903ae53582170436251a04ac90d01d5000669f8593000216242d28601012a19744ae421d8f521ee20e5c21d039508a672a878c843b087470141c589ca1ae20c5c1d9045103ee08186a4819303ec064418189e637b20b0c3470be505762738d78828b105c161412b9546265c502828b14b903ae4a5892502ce24c2074c0931aca058c0ae89c8817f105429c8c1a811f023c6df40ab82ba058449540939c4228d2047c6a1129d00362a68547012600340a2854719e202fc0068547028204ec047818b015502fe37c800c8157023c0068547028204ec1e086f9123a28e45028af7152a275c055806f0b220604250812a811f00340a0854707a20de404740b382ae058449a400d801a151c04940a58a722c8a049c54b0d2d00361f883ef0a060ad46558547001a02fc1b0891506ba04f41b1808b016630d404e80e91c8a01ac0e1809307a61bfc05240938782024c1ef81a306ea07fc26240e987a203aa049c18b186a1d8c0e2406d806e1a4a006c54707e232ac1f78503001a0ebc04f80bb123a265c54a8a3912d2040c049806d01d20f440b08af6801b0fc465581470a8e0e8415f812d025e0a9c1528351001a0de41bb837b013a2ecc0d7826686a30d3c1a8829106a50d461e8808e838b29240e2835114ed15ee3c58791082a1e3225ccb650b66) (q (ReplayFast.packedGroup 6 0x2f8c54a438b8a06381a130c2610b8616dc1d4838b0a4e203a1c5c823105615ac3b642618d3e0982132c037054a357a130c3a91102170c2db838b04c2159433b86750cde19143098b730b32318c13283be8b33237c5db87b284c316dc130823b1c1e22f21c5c5c31cd61b942db843d0e96159433a838b08421cd42cc88de8717184c2aa87b30f4211b417c838b17e9171643984210f21170e34f88aa8643160c19045bd856604e415545b787da160c2db45b991ae125c46a45b7874a19aa2dac03705860aa449745b38e7a1d0438e8e25092d06b63a787290e8606b438b449f8e321cac3a281ad0ea10ea62db85b3093a127c1d485830b6a11aa2dbc5b70b66127c5c1808d0da516de1d484dd194916d65c189448b67160c5bd45a39c9e1c0a107c4d917f6175c10745a180862f422ccc6750c2619dc30386450766135c17c8c63168a0efc6928c8b0776073c1928d7288f72e1423d841118190b3e167853d1b79164620e82cb0572102c004866f0d022c1a2c4c14b029233a462980368af307b412d82b70e91150e2a184630f6d14a629d8ad1083e0ed4585433990ba0aec3e4423b8a5208ea19ac4d906690cb619c83170659150663887f08a5314a42bc88aa88c71504231457b884615e621288928a8715042a1879e8ad7108461d4543884a107c3d345418846109446c41c189e60702294c4230842227a090c1210a51126e1da849a84bb315412e812510d5149e2938b788a6f108c7114527882230ea291c2d30fe5034601283d901a2363a260c4c10cd91446092825b0572157c008866f096a371a262c2d30fd9130631786870ce1126e2a1849a897f039442444bb824a2cd2250c1f317d5126e23785370d61126662e8862890737fc4494481897a1304291446391d6108447043f185a216f21b1c42306c50fbe340833f16210f7e211818a87b70b44424433386661f1a1e9c2cb10b101662768058862b0c541c3435b883631220d8c4fb03610ba61ad82e8835700b40d543a187421b421e7c4d910010f160a3801901790f0e15d85c280030fb400042398a0208e21d7c055009e0eba1cac767131a164a145c7630f0904261928323125103fe084828b01fe28721c7c00500e50c861d28462863f265c551826b14b90c7625e8bc0859313cc6978528821b288c1c782c8821710fc50a4105820a0c7c5718321158d0416191831c81f703ec3e081048213042c0864105943a04140848978863b0c741928aca863f0c7c1938ac8871f110421f8a2087170f0c1e2437b8336135410942c9955e11145134059859201646f041a9917e06a43fd43778cb61fca1bace57114d0d8e3328bb10ca50d761da83b311050d4e12087ee84a7094c291435188de13ac25b43478a86203219ac4d70f850cce12087f082b311bc0ac430989f20c2424c8480836306c424d8482866313540cd8b7b1796121c11f8bc308e90a8612d82a083ff245c458419583fe065218bc4bb097e148a18ace491bb9059e50f897b04d6282a07cc0f912b227240b289f881f303e449a81671255086e10d888e85df1d643c382bd0ec90bae0628181066615e2174c32f19f50b1655c8e05152908a61148abe8587262c4d28da0854f32dc2a9429189a238ea086c101021a269a145c10901fa270a133c26712c509ee57889d7078e2b72133c961088a24fa125ca91151a110450b424986362b4a123c927146d08a64b1815f146503fe07f89aa807b136401e4207957e2af42228a28815f156c1034029805216ec0578585043b2acc55c421b8f8a0aec42c40af805216ec05742178d02162c6e640af815e171c45988b510be1dfc1658aa705ca0b8c5ed87cb115e13640f684e90ad502be01485bb015d082e5588a25088a2ab2057cab315622894085844508822ab455a8ab90a42147c53d8ab7015e074c193839f074e0dcc1bc86d512ae00e40878d5d1299079e10581e70882110c570420b946628d421f8a2e8357073c0d541e795ca1114576407994722bc42208af6805300a42c281e714722bc4220821c805300a421d874d156900a6117821b0e76085c21d8aed146a2bdc085844515ca148428f85110a322a4457a80af03a60c9c28183a700f2246c014820b0d56091a10bc74d042e08a4117c73f116508a63a6843b15da28d4222839f15c9089640a82bd0f91087621d8af684372ac45128441042f10ec55a41e7912a228445a8d39116507764c88a9d04d629520c9c5110325026e279839f01362f2a0e4c1d10391072e4ea8d891405064e28c84c481f305ac0b889a0819313640f685ee817f25bc05f815b02a227e205fc9a102aa2722026c433080d000600088870002013415f8c3900d722cc3e5881710ee1a74456404d8002221c02686c1000222841f08001009a09ec035409b9a420e22035c2b511ce23c43ef83b317f619d430983bb05ea23bc17c8df3119901665cb8d1c809301044994001962e013436085470136085c02683f107de0ad403580bf01f2000402c81dd0092107404940598eaa38bc02c4049845e10543be400181f20afc02680bf1b2a1bc404d8b9f17ae01ac10b82b507820b0415280c90396064c1e883cf0a9a152c14289d715ba281451c8acf131a38bc07e80cf062a0bac024800083971e543cb83db0f31032620e80c883272bdc10e84150af61e943b4869d0eb503e615f809b07de) (ReplayFast.packedGroup 6 0x1a243eb40db8666226a067c383019d03662b3823881a30c6406840cf817208c2058c8f3000223b2057c99704d22a8a027c0fd009d0226699860c80fb14845c4406f962a1d32027c0cf0076054405880e680970764027402f916a0b4c16582d10fea217c647884080470b2c1e7400b873e1374005400180020bd441088c90e5e1f52000c04b1be60002007c39f09e613741298bca8017242c5c0400190421f540008891076615641278e5d033629140cf81a3199a00d40f18a630046007c0c4818f14e601a40328a9305fa03845428987005e0bdc06c826904be23242368b0d0ac619dc2cb85d508f223940f581ef00150006007800110d100466478d5b02460ad400840019192156444883b3104200043ea8b0d0cea19dc322806f0c4a121c42583471b3d01be3858c5710a5000602582e5098e20844488c8f1ab6048c15a88c90abe004433b866f096a19142ea8b7318ca00043ae84110246105c1fe87df0fb20e74015c3ed02721192000c4111ab60ad421a82d9191e14040fd83f90e5e239417a823f046e01f40da802b0f6e118c000816107b203b4012402b8e16230a007c821118e012c14b88911cce1f5412d83b3069e11b42ac806f164a165c65988c90992096c2af8625173600ac33b8487091209dc36787530baa32a400786be80df07b40cd84c904b618fc2e885e10ac61bb423a8e2704e21d5c247849101b601ba043c585088500ae264855f0cea178c33b85d504b6066c0f6862517360f0c7138271091e12440154071818a349c11f81e9041d01be0f682b704b6066c26a83b30b261674038806f0426174c2e885e3015e2c941378cb3005709dc015406f80de0222038c1ed056e096c0cd84d50d1a1794093808880df0adc037834106a1012e440889100961f5434e88c88097208c36586c9104e0cfc17c83b306a610f40ce841100e21aa45a28be9009602b431f864707c20c8c1c88b730c2e35841df810700de03742d686030b3e075c04381c3033200d41cd81c30a06090c2328e07148e32dc521407190460d4c0ce843d104e0ecc17c80710c2a18b41df83bb020e358419380dd0b6217f41f584210ed901c641384d305f20cfc322860718c60d5464581cf015a0c941068071040a172c0c6420d904e0be4269860719160cfc1aa80ad0c8a318c21e86c90d960fa41cd8ba90c1620d42cd81070c22184c5b986751aa2157c1068ce6820f0ecc17c83bf020e0eea0cec8270cda18bc33c8c2b106906360c6820503390d4e41188271066387441a4351876607b412d829f0bea18bc200431594f215dc53e43058a06093c54a82fb86a61f12172c34318690a4e20a84230efd0a3e1f1885884f7187c331414d882206e43a6414b8296053408b8caa84a319cc31d423989722eac3c44223822232aa0fccc730a6a0b2c6264193885a3092099c24f15290346191832715a9004e00980d08217004c1e540f380262512075c0130db901b600985e880ab004c1d5405380260a4a028c0130da5013e00986cc8093004c32a402580260092023c903150d01164818a8a800f2474003896880872fbc1c98626808319f4187854f07ad005e50c810b142500562648e14802701140208043002a005c00986e9008e391422c83050d25011e22e84570b41004e02380130e0e1b846da86ee808f005c00a8d7e802f005402280510082010c655806c802b1a4c00a804500a2013c68980150822004c2b380450722011c0208043002e04c416182e305820b9457e80490de61bf424b86870b1a111c1f08053051e1ba2029c3e30dc101260208043002a01240224017802a005c02280410086012622b8512802f014c027804300a2010402a85b50026159c022836f0a26064c2c240158082010c34980ab0d26004c0228051009e011c00b804300aa04d4730818707ba118400a839d05f636e438d4015808e010c21289d515b60f1c57640138e1e03ac02485810afe01440278047002a004c0208043075e100c2bb8133030e03ca075c04903f215fc02980eb009e09441d785770082014402181870446023c349422380a2013c0c386ad0b3107e62c0804980921a7c38740eb85ba03aa079c0f30d2501263878cf103f2012434c41f98782266c023804304f50126020804500a2010c6558512808b07e40248701009e011c022804100a6095c54a82390d5903ae39687311b59012602481f9008e010427c804f008a010402986b501d6093454a41ad83d60d42024c047008201242088386809307e40d68041008e37741a48315090e2e0c24f8041008e07e43838ddd069213cc11180490a060144021843108722e6428985c30d322f6434d41ad9706011c27782c103f2010418a8ddd090e0d240d684850e2a1c4c38884e91bf512162d98b5118762e1439141f9890a07e40248577090a014402781870082010c16186928b33010402182c30d4513e63968ddc890b0124242859909f1170e3518b830d2916663838411170a1a0421486ef0cce1b8227cc04908621c3a242c6fd008e011427c848481a7052c069814e8887093c72e8a94887f10fc548410b8886042a285c2bb0fa10ebe02080470092393c1d744fb97f220ea186c6770bb6361214ac4ed1c7d07f608e829483ab106c59041d183a2075428541bb941e252c0a989e8836f2e3c0dd84fb036e07f418680ed190d15ae06a8c3c8a4f))))) (q (q (q (ReplayFast.packedGroup 6 0x324c1008375024e0ad45f185610cde2dcc33c858d05b6151c145823701b60f8c0f28abe847f2f8c34f81ff024604c41ba82370c5e19e46a0423785b6337c06dcd0701b508d647e8549043908c650b89bd02b62a02115c91706662f8c1ba8bfd19bd087616d8dca80e316dc235807108cd084e4e886bd139908464048848841f16ec5594167973e059a106c55518ad081642d828f10bd08065bf82b283f30c94193824883df160467841e98cc630241ad41e582aa2f3a057c0af12b5011e13282c2808b27fc2d389fc801f13742798bcb0742003a00bc017008a1104023404387c6104c021409d965602720d6c4db0359078e544843f151907462bc8004839b105c20e88aa802b12245a286190029070e2ab8aff1886165a0d5c11507a206aa0dfc2cb000906d600088bc824313d409041b1849e0dd454a41ab990a043c0a341a9886a222a0cec2cb024a0a820cccb1710b9065e27f8b4882c7057c0aa893082b311c40ac817502c624e20acc95102be2862094c16902da24aa093c2fb111904760d48846820704ec0144045808a286207cc955123e09ac4a140d9856604f415540cb89b6194205dc4bf113902d61b880bb16ee0382038c3a508750096036820100490166075852a80a314e41764005800a1ddc3bc87810f0e1d9434e8758800f0b7427f8d46800b001c0028cd300a21dfc02c87890f0e1de4003841108661dec07c853b02022fdc17a8df080b3001c00287870eb213f421b8b790afa2dd43c282c10ebe139c3b186410ed607c2003c00500a21de400380590872341c27e8cf316f233443c382c1184a1d643af87850ede1e0c1868c5880b31df43c4877f0f0e37f429c853d0f061dbc5b88bd70f0a16141278966800f1de40288005000e1e143bf877d0ef6104c1f183b3052e1d6426787870cc6300c3338dc90cea19bc31b861316e6111c1de8b030732040c06583410251001e028877f0ef61df469381e90eb21e1c66387890afe1d9417783310f0100160028785000e15fc0038da90ef2014400280590f0e1dec3c284dd0efe1df420986670c3618dc59083910686026c1818b29199214fc3c14059800e00143608784800f00143c2877100a21dfc3bc8789000e1e1c58b877d052637f433384ab0a721a043b787830db62f6c06c40078ef201443bf877b07c61e2420c853b000a1e1426e8007068a1e1c31a810117ee35f422340078ef61e243bf877d0876049c1818180800b01443bf80710f1200143bd80ef0f0d0016038878900a21dc43bf87790eca096c002877d07660a4c25581590ede1e0c3ac82b700b22dc43af400580a201c43c485030ee21dfc1a787870b0a0a642658ab9170e30a458e8139027a00147298379000d01c6028877900e234643be87870cc619d41d984391a0e0b0461287830eca1dc42ad8c57039a35c43b740718efe1dec1f187710d221e1c26586630cee19d433786790baa18cc30985e316e6163463e8759053207b4038877d0826337c5c98643164208442d584ad072e1e3c0e881971cbd01c61a18437080d0146028869f0f1101463c380510efa34e43bd878109a230ac33b866f18ba192c57f8343073a1e0c5b3807101b2140423d876b07521e12038c7870f0211b43bc8765016a1d641778b0d0e5e066c31286750cde121c2f18071076e1e143b78d5b0cf502d61ce87870f020ad45e386750bc619bc3b2846d0eb21cbc0cd82f5076e37cc1b6876f0f0a04f4647867a80a317742148075073a103c1a6890b1c6234bc1b6813719d202d423280510362324208cc6750d06307a080c6110c262bfc33a8c1e8077160c01d855281f31e243c387850e6e37fa079c93502e62682074c97113da0ee44f540dd8076160c2a8852a815f396c525826d153102b60578ab880b7016c2e288ca814339042a140899b72161c438405b90e6109420f878a8077160c0da811d030a03ac1d485b7074a14ac18b8199009200ec6ee833b045608b417f8021198a0a24737403b836a04740c280eb0b060e942958199090216dc01d827f0b7a0afc0568ab88077160c0da811d030a03ac1d2852b00920c2423b831309e606642408b2d0d3e0ea42db843d0a06016c050803b10e22214190838101d2022416080f31122097406e4089847a03e40cf81370272022201dc0a1036a04740c280eb0b060e9429581e5065200ec4cc805b036a04740c280eb0b060e9429581e50652066401d838101d22d0c09c80f9057e03ce0f28d35180103a608e80ad856a30046ad8ab281432cb434f85b70475016e2c181b5023a061407583a50a560794194804906122cb434f803b07520c842088db90f2e1e64438879b01d2221201dc583033a04d41d4813f0b061be408c8503075a05040758d4300b6008417f80ad01422acc01d89c681430ac429281fb1cb100ee01d8a51156e2ac44898aa912ae040405081aa815b160c1d28321070214ac0f280f2811329445568ab71562271c48980ad0736073c04441b58b060672079c46b067603ca0cec3a508d5066672c852a831f08d40df41458576105c0928b31028a18bc33c8dcc831b2cc43378b730289062636d8681161e18ec31781f882c314ec1da8c1d0cde157c25184a7181d049e1f1853b082a2ca4294861b095a379a083c24f0a4d03f615f821c81cf0e7c6ce40e189e601fa06ec8d10b722094393872510de) (ReplayFast.packedGroup 6 0x160410a81ff17c61f242aa8e370cde2dcc21c87c7076a190c25880310f7e330c3de4017800a0b0c10a8b9d00a2000c1208031002e38d45f187bd0f7e155412c8437070210e43e48c130f8e126c3e74017806204cc2b9821500a2000c1208581180a0e041bf843900c2005c66b8c13037a1f1c3df89b50f9d005e098812300a20ad46d384c70455000e09985810062005c0018c9518a630f42e682230782008406385470a8a018c17e8105130e2a346a580de800704cc0198577000a000c1528a91137a05a44f74003826600140198017042a16042bb85471cc60194117801f1956000c08b85bb006a038c03f8417152101fe112882c80cb15dc16085811372076c18a817302d2017c4a48c0513cd007e0f1822e802f04cc0198577000a160410a801f02260644152823319d2267c11780d3002d007e018821518a6007c67480cd028d007e002803118a604cc01985750aee1604028807f071e0a94151801f00ca005c1c38887121603a404181111429020e0a9815712a1019662983d706562d5c0a3401f8b02085407a80f70a8a019c0328021003e06f468885a3070d01fe0188c53029200c40198ced0622314c09985770b020f5c485824b1a96221a019c031000a04cc03f808302b2023c06d857306222dbc1ea8065042a31ac0d28032810701fc10a8005006208c468380f501ee017c041407f842a025428e80b709fa01fc25e82b2812b00c40028171012a341c64a4171806200142b5894f137a05c454041db94fa26e44cf81731a0504ce34f81331b960b6c10a8051000a093c6788107152a090419987bf03af07a40934133842a07fc10a813283130b2c0c441c389e60cb204dc3430135057e2c0815e832f0b740cb416f85a60a520b1c581085d032e19f84ed0ade1a045ad83fb0a6614bc065411d89ae12ea04dc4dd01350146028888c814304642aa81c30cc219bc25240859ad61a9a028c005118a02840288865010a05bc4534085810a2c5c44d4051823a1fec042889b0142231467988c71b82229c1d9805105da22fc29e8162823b02840eb88a7082e2314333868118e2231c2ec83b3042a021444d855509fa10e46838cd1058230943e888bf108e047462c81eb09d619d410f8c571bc5075e721808583ae02841f1841b118a231c04288a70cce186c3478847006221940b7c1450fa102160eb88c50142231c1f1841b02de158433b86750cf21754309861d0b1a2fdc1ad844705ea211c1c8803110ca076c1b687d1010a07b445c837b1039076e05083e3118a158433c858d088e0e4433a861d10fa135c21b8349173a382c6b882c106061fec59485311b6d05be15a88c50b7605ba0ebc0a107c6106c1d888c50d1614ec08c861d079a056c3f08c5e8143076c46381f90a76001405088c51b66229a050c1db03ae00141008297014207bc46388c5026216ec15a87d109b235144238c8f0ff5080643281db118e07e429d8005084a0b2c46287d1042e15b20f7c1db118e001445882d303de07e414a8681161e2314214840f024619343e841f983ae226a0f7c1db118e00140eb80a1118a207460c87d083cb049428882b904b612a4253829f0bee35420ebc1d7000a22c446288c7103a07944538d830bba109c4328c79053621f20f2c81d03ae231c00288c511b60af43e841db8d3e22c20ebc1ef1161072e21c8c24838f0c44646418f831e076a0ddc5df19ba21ca0d7c53b109d063e24981a481630e942168468800322ac00088d304c202c20c3c1b5115505d601e855c8187207c3e9819b1175030606180c082df142c43240c1818202dc164416d8b062bda064c2bb0191040e09a810282430e7c09040538a0210b46b18bf101320c0c183847f034e014c14040d9965603620b3c9d51582056c51a4163886a211a0b0c56f1bf62d4443841218afe13c426e83430241057e21884ae80e3160c03841298fa61f0c3e48c410f9903ce079893502de2562079c17502da27e2059c1cb025203ca053c0b3014d04260c7828482030f6c1698c8f0ff903ee3f88c8f10790366249824c8153107c0b0409f82020ef2004c0090d020ae464e8b91160d01de19f83fe807f0b34072841b1cda09f201cc58b0ac100c603b8b5d0062152447e403180ee323c0188b5d1ab60b6c0cf81af027204ec0fd80d91ae208541398cf90a9200e46758379070202a407d82970ace071c2a280d1013e00fc3628a56813f1d9c1ca85950bf20b5454d403980ee323c6ad813b02722d7434f81fb1ae2152467c80fb025a00c416d80d9033e1d9c0d784ff042a09cc14b856717ba095c57d8d4f013e03c468b85450782058c0688039131a08a40eb86230bd6099c103815f02ce0a3450f40d1821207e40688ae282c71dfc10382470072263416b81f90bf501de03b821c822328444ba40db8376058c06d89dc80ef01dc0f240db8376058c0b5893880ef044406d8d990ae608d416d824f0d3e061c37c8cf9049e01dc6a58c9906c20ba4197814f1b4e0d7c180418785b604b4100877f030e01dc50b420185b6301402f86f68223036c6cc82350d3e04440f241879502057c4a7411199f2093c16d8887150201dc64c8a1706f2253c0af800480ef398c0888137044604e40c382ab00c6151401a850f060201da0f2c0db046a0b6c127869f000a2a044f7816b02aa253c4908a1681b70b6c34f81ff047e)) (q (ReplayFast.packedGroup 6 0x228400281e30d02162c40a81bf1151078e20e8c77170a20fc06a88a4837f2c343e4415f81aa06fc69d815f191e076445487a902c2048c1f741bf81aa230443381e3037e2d8a0f1c681161e373c00241d99166230465888a88087055461b4041919237ac0b080410d3e22cc454889d0086223a03bc89d07c6223a020c69f162e00140b08cf10872219c02088b3115201dc460416190fe001440781611102076442b887103ca37ac43a41db899638420ecc1d902c2220443a8003024d07660ec81db185621e20edc1611102000c41c85550cde03a421c887910e611b41da8cc3101d07660b08881000604ca0b0c1d902c2001443f88770f861fb420e8c19101d07660b0800510fe076443b87c310721a9c340858b161a203a0ecc1e3191e048c0988161000a21fc43b833510ea10745a7416182c207640ed8d3910fd07660c0887282c300140b08b2d10fe132c43b841d03b220e40588d4483b307b426281d882c3001443f84e510ea108c0f7883903da13140b041ef90fe1ccc00241ed90fe132c27281e31ab610d415a8dd710f5076643f81d9038907a62118dfa83c7078c0f48b2d000a108c43a41e990ae21fc00281e9024a0b2c59d87c283d3076c0f1c857037e078a050c53b0762106405041e383c621fc42b8009101d078e43b81dd883a00120edcb2d10e906b60d687d483b3203c491887e83af1f8c3fe82bd0f7506f62a58547000d04a6104812880af015c16d843a8337398c1c5416d83ea0d9a0b5c4c3097a3744282405b800a1ea40de405982d6215416688068097028c55c401d88be1154596869f030203ac1f9816d00b2016c025806500f6345400e85868113050c044416b85a60b443f440db83360a42007c06101b6003a090c09702220dcc003405d81d210e404a805d0242003a03bc4e308de0494266833f072601dc31686070c6612dc6ec83571bb614240f981f7091a09120b2c9c713ee05944ab4127886e03a205ac67f070a049c67d4081810202d2037c41100dd03e63ce81dd02d603e20e3c80d1175070e2bb80a283830aa419b414f9ab2053a0dec8f1082e23b2083c10716ba1f4c46484e5103e03f464784350262001446088a90a72108c2b486850c8a06ce38588ba8363217c077885a834b198c60b8c7c81cb04c45bf80e482bf018417240738b0210c407f807302bd02c615a820e8007140c001405181620142005c00b00a10306060805082db05b4028400180020142090c12100a101c60388050820f140c083400f801e01420d1c5030361037606e8050804b0094028405980b2014201dc03b00a102d605a805081cf039c02840e181c201420cbc48100a1021e281808683230ea402841818b6e01420bbc1c100a105ce0e1805082e30e3402841699b2201420acc2c900a1055e18e805082a70bac02841499bba014204dc09b00a103160628050827737cc02841338e3e0142093c18100a1045e0d9805080bb017402841138a4a0142075c0eb00a10446277805080db01b402841059ade014207fcdaf00a103de6d2805081eb2ce4028405580aa0142074cb7900a10396693805081c7138402840df9a62014206dccbf00a103565ed805081a32f5c02840cf977e0142066c4f100a1031e5de8050816f2f5402840a38a06161204bc49500a102562bf80508123160c028408f8a3e0142041c51b00a1020628c805080ff145c028407d8a2a0142032c4f300a1018626e8050807f12740284033874e0142018c3a300a1007e1cf8050802f0e9402840078a560142001c033049e0b74683800716ea00cc57d8b5f006203d45cc801f00fa014416e8017071e0ad40fd84ff0006300407f803f047a07640cf863d0146137c61a837d0ee632342a2813b01a20e5402385a50efe025c133403f89be033a019c00300661eec00180330ffa007c3f687e30fde1a743fb403396ea007c0cb81fb09be020200fc005006633cc01984ff0062014416e8017056a2dd42088c3903f60d0c0e38dad098e355c01f8123027a04e4161837907020db417a801f1c6e19dc337864516e6018445183fd112d018623985ed090e13dc44c8cdd114900fe64680338066001400187fd00061fcc3f7869f00061fd401887e700a20ecc33181e90cea1fc421c8c250fc608343fc4033886e334a00bcbff002d007e05d80c31365005e01880030f761ff400b82bd0fc5005e0288003055a13f42be87fd0fce1eec66b87e304b22c3433b86750c8a178c0d187f703361c2c6338a4f04e21fe413a893d182603544884003842a093c02880030482007c3e481330b0208545f181ff002e05e400280310f7e00cc3de82590cc619d43378b9d0872179c2df803f0f8d00ce028800504821efc16682150b0207fc20b81790aee00cc2e086370c92112c1c88507072611f437a87cf0442072c04887c701ca05da019cbe30cce049a00fc01f02662db42bb8408803f048c0288003042a2f8c26581330b0207fc12080050262018200bc051000609040998581042a005c2bb82db0aea00140ff8be30996007c019812300ca334c030c0610f91019609180650f92137c622406597c601442658061882e372409340338b12001200fc05104820b6c3df821517c604cc2c081ff000a0ad448c8bc70cee192c69e87cf0396075c3e34017973a005c001801f0062341c625401f96da0ad402881330482) (ReplayFast.packedGroup 6 0x10d4452870b1145005607e8023002a2cb40514023802a010c0208013115613943e48023000900560268013008237ac4428043002200ac00288a10f920ce45ca8663107e19bc6b88b250872224c13d80151029013600980411bd6010c26587f309ce07cc3e48e571b9a19dc0f884fd000a228c163848902ba2292021c04110ba37ac021804110ba004c4348b2d0361010e0cc804180220104021804d10be01bc015886880df010c020804d10be0044009800500de216c42c8db30a721262026c0050026013427284cb084601cc46d81e903160ad41608123055901ce40887c5057a30642968d450fde14e40d4883a80df004c2728db515a21a04025c58b0f8a2c344084043800a010402584ad09ca138c037804310d2218c3378b730c86072c42d406f80961394026c3f90006061a025c013009a01bc043843d0006028c0398417099628e4731819b152a01d40fe80350aba2a8c0e48a5d0cde05fc57f804b036a0504353812a80eb048c09b8139169e0b143ea4073991e356c09c8a3880df10f403780a301f901be0208417009a010c33c858d089210f455982bf156a10e4102404d802601040bc806f0722111402680430cde2bfc03a886910b2076c0aa80fd0a8e2acc15f8aa502190136009800300e601343378aff112201d61ef81550db501be0be817b082e004c21e83f9099601bc00181e508760f04039804d0cee19e4319858d0a121434223832703a6173c36f8c8880e7004c001841703b6199c0aa86810db606d2037c417002610f402084cb008619dc33c86330b1a14242238487040a19f447a40438082010c009404d8cc6004a021cc2b10c101060028125052e00440098ab30086010412d804d00560a7406487d4809b001400982971566010c0208013000a010c12d812501921f2a020c041102d010e20b818c8083004400987bd005620842728022805713f40b18072802b010c65940118082058400980150056228433186770c6600443f984e71cae376a008c011008200ac4428013002a22843318161072619e42c6800503aa224c683800310ba0b7c41f8b950f9100ae00a80110006058400980050056105c4438e1710bd00ae0b08c3b10b2221c0a287c4802b1a7c008c00500260054008804102c20d8c4424015912200460b080130996157433b86070022005419f8c211876001421188bc802b004c265855d0cde2bfc02088ab00de004c26581610aba19dc00880410056229400a88a2805718cc00984cb008222ac6c98c748023004c265855d0cde2bfc0268041002222ac0158411085a120a015c041002222ac00984cb0aba19bc57f804d0056064c037c8931c120012015c041002222ac1c88013099615743378aff009a22945b38b850476001416585231c5621746ad802b191d00460b08013099615743378b730cea19dc2aa8c3b067e0ecc0378075118600146cd88691042315c4258011035a1ffa03ac04d0082064c11d406f82c2004c0808c3a809b004c0b08041009a228445a8293187501360098041009a0734002404d8146058436383930996157433c858d0cde2bfc61d8af7089622ac1bc86711c1a0012020c041165a05840098deb116a1c2438688910cc60d2433b86750c66184c03788c3085612342458075009a227a03ac6630cf2163433b86330c0e0e4c0ea81a507c6113c359876080df224445a84b3113e2fe445e404180262cb40208887162e03bc4414041962e05842b38b2d00de004c5f286790b1a19bc57f86770c66181c2728dff0ad22e1444a86e30dce14f444c8393196a376c223844b107a121c0e983e707ca1acc65485410b91004e009889d0082232403d88b31c021a0c30e84190a76223c5b580750176001203dc1ed00822324009889d09ca07bc04580411192004c44e881f0fa600140ce886709ca1a1432285db020e230421a87fd17c20b4c0f5821f034e01ec24384751175041e3428645103e06cc3e9408b903e0014009889d076a010446481f50a7613942ab8849165e071c341401380822324009808b11662cb4454810188460012045c013008207744644013800a070c03a801310ce2cb4454804111922acc14e40758082028c08340138386223c080804111920fb459688a909820584216839d068632bc03a816d0616022c09b81430b5e004a0e1c849103e070c45480411192139459786830a7a155c44783b3038d070e0208101165a028c6e082e308662b12080c041119204044548b2d0146001408383da8203010446484e5020215a45c2853d11822124002822705a610d43fe4101808223243408b5b038622cc1f6842d111e19b40b0839d068632bc0b68137000a040411341c38d0601044648557087a028c44781070766212429e81c7103d010640f888f008222a400188670fa61a7c0e888b280832cb42b38003008236a45b681c3185107d620f81ec83df2b440f6cb2d1151079621e80a315ed021e0028003082e10f405183051bf210f40518087060a387c0eb88da83c707340f28721007231dc0f180d5106d00e63408ab30071079643481450fa90636092818d0ac1078e3908e4c815300140f182c105a207945c280a902462d6431786790ac20ad46ad8210815308541578c8f056a21140548111061e03ea0f2c6810b1e00e409182b5055d078e0fd86db0d02163c01c81231c3106fe04a88ab0122))) (q (q (ReplayFast.packedGroup 6 0x1524180806300ce01a419782f105fe008400180f100ca0e240848282805300bc00e81311566001420e8047156a000c0238043080a00c403280291216039c09b816907120c0428e80991c35011e09882be808704c415f8131156600c40358b42807f068400e4015802a00d6021807115660afc553401598720584098802f003a00fc15a804703f60acc00282c1083a00d4042801510861efc29d806e806b0074017841d00fe00d2023c01d187205840178005083a01e403f8059006b15b434286830c8a187401a80c318c500fe0988046806b210c1ad88dc8063151c01e402f80f6000c01a8033007e058409d80e500ae00c417a80db005d00fe00e8b17007d01e600281750cde2bfc63887e30fee1fbc34e87ba80eb1a9c42187bf09f601be426869d101500f601e806f026203f2037cddf007900e601c8c6c807b000c01e801d000a01bc03c80d100f601d40b08be50cde2bfc5c288b7114a38744454075800601d201ec003007a01d604d890b009900f6001803d00ea03440b0801d006a22a446080a5111d01d601e804100b62bda022cde9008a359c142405f800600d429d801d08320ed45f7862b0c3a0f24181862f0d0e04440ec403d903e03f461c88bb003a058401e86470c2e223c5fc8dc1113900f63e98739111d00de0018090804f00dc22d80b2801f00f40018091006a00bc2438c9f05ea153c047807d004e38a40b0800f06860da404680ea807b000c04b848700ea000c048801d082a017c01e855d0cde2bfc5c288b7103618943e740759152228c40a86250f91017e45d87d3103e08640ec400f801e2c5c03d404d800604ea007c0870006003c02f8065003e01340b580f4809b003c00180410209003e001801d006a021c03082e5003e01340028089001e01d2044c00300c20dac09b8b1c809b000c043801f00c201341b58b1d027a00a2026c003010e0d0c00f800b0099021e0b0801d007f009c01a84d70aba19d4309803f17f200ba040c43d089a05e4014407f8a7a06ba007c00f03c50166007805880b7003c02d407b801e061a03cc00f12d501d600788aa80e7003c11c4071801e2ee2037c00f039901ae007810280bb003c0a64057801e399a014c00f0051014e007873a809b003c3d54047801e30c2022c00f05cd010e00782e28083003c21d403f801e227a01ac00f119100ce00788208063003c3ea402f801e22f2013c00f1121009600781e30039008e05581390165007600e800f116a001401182cb005e04c442f40238006221c011802501ca01aa011c00f116a008c001853d0a72210406a88ae804b003c40b885f04b6171c4598c4f1169008e40b800f0fea22d40028023112a05bc340858b11662c343e54023962e0076443801d1166001411788db1141007645a800f800603a421c800e802b135c62f400f819a000c04a800f16be03f2007c00f0006025434f812705c200341ac8015028204d409f82b10296055a00ac00f00061a7c04a812705c2003473181fd00ba000401a835901d204840c782a70aa6104400a8123026e04e40944015832a325400180d7021600540ab8089056100561b9807f05e60092007c003024e0b0416d82df000a02540748411001e058400a800301d21044093886710ba216c5598c54802b058400a8125037618c45cb801d103e12843fe401d867e2acc08e401591520ddc40a400d8002000c006869f00e1003600e800300020034074802302c200a415a8014803b00344438003087604cc02e806a801b0004001801d01d20034014402380c202dc07182e519d2054a006c00d003b00140008003087604cc04a80cd16be0174729837906de00cc00e82b50546011c0b8827f0aa500762c486d5038217fc6ba400d800603a43a68001146a0014001807903ce020405382a5012500060028003001a033400e8e61121206440488455000205840118d950af609e200ec005001a000c00e8cf50062064400b816105863654555821303c2056c013403199ea0014066843b0e9a059a00ec00d0006007462385470566152c64784bd0226033c06c401d817e001200cc225115100362a38005000600740068017006200cc00f801906f2015c62383f7006e046c4d440198006003400f80330062005c00e800507ee046c08a89a904a9003600e8003001a03a407f817302c211a43a6801904f2008e0328aab0696056200cc0651a16044405a400d800600740028023032205846ca800d0356078410980d302a20a94022400d9556003409780bd0a96001a006c005006e354c0878019001a06f2011c003003a10ec02b805d00462aac02b8c47000a00dc59582028047015c21d8c4716be0074011812d054a053a011c005028e356401b80190139007600e845512110076001811f01fe030400e8d96802b22d445988950d5e2282009c03f07e600ea008c3b3082a0942001c0150006010400880130996001401180a30086013445587c9102a139458686770cde192c3198aff1c12224c03782c10a4606dc02988a480df01040268013000a005400188ab0f922054586866f15fe38244498043005607145b1841103722292026c01518720042021c0150006008c0518b2d0026010400a800300560014455883f1c56316a015c0b10449008e00a80111872001400a80030082004c45587c9102a068c58686770cde191457f83f1107e) (ReplayFast.packedGroup 5 0x2bc0cf8d370df6031c00d40158012000c0c1801708b2015401180b303be005200cc003002e2e7c0068197003204e41b24019815e04d40b282b11565005e0048003001a005c00c845908b6001a00cc0090006003400b8023016604d4056846101bd005e05580090006003400b845308a2001a00bc0090006003401d40018012000c0068181007600d45968000802b04d405740118006005c004400f80060644004400d801e002c0048003001a060c0c280ea801b00240018b2d00a20032007c0fd001700dc004c003005e0054005803d037e1fcc27680090f921364010881500322c345a582cf0cde14e441f8aff114a0174636400b80120084017801d082a1b6c3408667009500260018021007a00540078009005e007402d8029004a18ec317888f18ca1bac00880650246058419e8c8f00c2007c0628d1f00160522014c81f003a00bc4248021002a22a42b8888e80430014001802f00421f4c40f82d307b6057c3fe4021800600f4004802f002a0074002841d05a6008405481d711b61fba010c003037e148a004c0051566000c0048029003a00bc20e80850ac220dc3378aff170a31c443180d50fd500260148021003a00bc20e82cb156617c4004840b024619bc2b28161163a2052014c021004b22a400acb170029008600183f9003a00bc20e8021004a1c8403980390fd5008600e802f0312219a00ac015005e007401081610052014c016835d17622c12016c003003a0054029802900420584017803d112606fc3f98be50a7616a2014c015003a00840b0889d00ee017c4544021800600f400a800f018a01040714015800600840b080e5000600f40108161068a005400e8547003e03dc10d840d027a04dc10540218052008400a802f000a0f4c10d801d0aca19bc57f840b007e21aa014c021005234ec00e802f000a107403c40298042001400e802f02ea19d4337861315fe01d2010c88f002b00f42a4802f003a0054010802d02c200a402180311a76011c341864f09da1ff2023c043003a184c5fc88ba808700bc00e84190a76135c62f81190582187436c828280630afc010402d98720afa014c897113a00b40148015008e0012016c029006100860148031007a00540148021009a058402182f9003a09cc01780570a760f8c1d88bf917d21c143088613039e00b430786390a8e0f245b58449010227ec18d804e80af0014021801500522274023c00304e600bc615866f15fe31c45c280470fca03544144047803a00bc2c880fb10b5010e01e8549005200c42a38897003a00bc29d83e3076222ec050809f04c62062018c411081100860148b1d002a000c6858111007a)) (q (ReplayFast.packedGroup 3 0xc00a81850026006415f8001002e050412681df063e020c070845b027203cc07c400b8012000c005801500320afc15181850002005c6d8824d03be065408b80690106116c070801b01da05da00dc00300d900660098019173e02ba00cc0090006002c0c0810e802f39a46ad4015801a002c00180090302064401d83f5021e32141e28d528027000c004800d0a9a00ea005c009002a005c008800b0026153423540138012000c0098048802f000c00480150022037200ac003001a002c00a8011000d00560008015017238bc143822d0089005600a800b0a2500560048003002e000400a801908b6009c5968023026a) (q (ReplayFast.packedGroup 2 0x240c88003001200040028033103e05840c088130d5e2cb440a400580021ef40198005103e0ad4559802b001e058400387e31ab614dc108400780020014019842305a6032a000c00500220024001800d000202440034001801200040098015030a00640a082bf002e09340ef831f00361184005401b8012) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17581 : (runProg 6 (evenMask 217) (s17581,get4 s17581 0) p17581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5283 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R Z7387 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2320 u46 46),Z3642⟩,⟨⟨(R u65 Z214 65),(R (R Z5597 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z7656 u46 46) u110 110),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R (R Z2660 u113 113) u123 123),Z3882⟩,⟨⟨(R u4 Z555 4),(R (R Z6775 u46 46) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R Z1764 u106 106) u114 114),(R u117 (R u103 Z2848 103) 117),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R Z780 u14 14),Z7095,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u103 Z2021 103),(R u124 Z3296 124),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z7447,Z1154,Z1154⟩,Z2414,Z3726⟩,⟨⟨(R u4 Z335 4),(R (R Z5625 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R (R Z7728 u46 46) u110 110),Z1473,Z1473⟩,(R Z2715 u114 114),(R Z4102 u79 79)⟩,⟨⟨(R u68 Z592 68),Z6901,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1834 4),Z2905,(R Z4570 u106 106)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z7184 u46 46) u110 110),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R u103 Z2060 103),Z3382,(R Z5028 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5436 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,Z7502,Z1186,Z1186⟩,Z2461,Z3776⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1553,(R (R Z7791 u46 46) u110 110),Z1553,Z1553⟩,(R u117 Z2745 117),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R u78 Z690 78),(R Z6945 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u53 Z1891 53),(R u57 Z3014 57),Z4632⟩,⟨⟨Z968,(R Z7237 u64 64),Z968,Z968⟩,Z2189,Z3462,(R (R (R Z5102 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1293,Z7570,Z1293,Z1293⟩,Z2500,Z3837⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5813,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7833 u46 46) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2806,(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨Z714,(R (R Z7023 u46 46) u110 110),Z714,Z714⟩,Z1963,(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4925 u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7303 u46 46) u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2242,Z3563,(R (R Z5179 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z7397 u64 64),Z1088,Z1088⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3677⟩,⟨⟨(R Z250 u14 14),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z7674 u46 46) u110 110),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2667,Z3886⟩,⟨⟨(R u4 Z563 4),(R Z6792 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u103 Z1797 103),(R Z2880 u64 64),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z811,(R Z7117 u64 64),Z811,Z811⟩,(R u103 Z2026 103),Z3325,(R (R (R Z4990 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5385 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,(R (R Z7457 u46 46) u110 110),Z1160,Z1160⟩,(R u103 Z2429 103),Z3735⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5630 u32 32) u96 96) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1487,(R (R Z7744 u46 46) u110 110),Z1487,Z1487⟩,(R u53 Z2725 53),(R (R (R Z4138 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z620 u14 14),Z6910,(R Z620 u14 14),(R Z620 u14 14)⟩,(R u68 Z1848 68),Z2909,(R (R Z4584 u106 106) u126 126)⟩,⟨⟨Z935,Z7193,Z935,Z935⟩,Z2070,Z3390,(R (R Z5034 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5441 u32 32) u96 96) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1215,(R Z7511 u64 64),Z1215,Z1215⟩,(R (R Z2477 u46 46) u64 64),Z3786⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1568,Z7806,Z1568,Z1568⟩,(R u53 Z2754 53),(R Z4309 u90 90)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6972,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u117 (R u103 Z1911 103) 117),(R u124 (R u122 Z3091 122) 124),(R Z4668 u126 126)⟩,⟨⟨(R u4 Z980 4),(R (R Z7261 u46 46) u110 110),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2210,Z3472,(R (R (R Z5119 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5520 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1300,(R (R Z7601 u46 46) u110 110),Z1300,Z1300⟩,(R Z2504 u110 110),Z3861⟩,⟨⟨Z515,(R Z5827 u114 114),Z515,Z515⟩,⟨Z1659,(R (R (R Z7839 u46 46) u64 64) u110 110),Z1659,Z1659⟩,(R u53 Z2817 53),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z718,(R (R (R Z7033 u46 46) u64 64) u110 110),Z718,Z718⟩,Z1973,(R Z3232 u64 64),(R (R Z4944 u79 79) u90 90)⟩,⟨⟨Z1023,Z7334,Z1023,Z1023⟩,(R Z2266 u60 60),Z3579,(R Z5220 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,Z7426,Z1100,Z1100⟩,Z2401,Z3707⟩,⟨⟨Z281,(R (R (R Z5616 u32 32) u96 96) u106 106),Z281,Z281⟩,⟨(R u124 Z1429 124),(R (R Z7682 u46 46) u110 110),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2679,(R (R (R Z4071 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z577 68),(R Z6828 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1815,Z2893,(R Z4476 u106 106)⟩,⟨⟨(R u65 Z843 65),Z7142,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2030,Z3351,(R Z5001 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5399 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,(R Z7478 u64 64),Z1165,Z1165⟩,(R u103 Z2435 103),Z3741⟩,⟨⟨(R u4 Z352 4),(R (R Z5634 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7759 u46 46) u110 110),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2731 53),(R Z4164 u86 86)⟩,⟨⟨(R u78 Z635 78),Z6920,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1859 68),(R u57 Z2922 57),Z4596⟩,⟨⟨Z950,Z7205,Z950,Z950⟩,(R u57 Z2086 57),Z3420,(R Z5041 u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5490,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1231 u86 86),(R (R Z7527 u46 46) u110 110),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2485,Z3803⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5777 u106 106) u114 114) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1572,(R Z7816 u64 64),Z1572,Z1572⟩,(R u53 Z2758 53),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z706,Z6979,Z706,Z706⟩,Z1931,(R u124 Z3098 124),(R Z4692 u114 114)⟩,⟨⟨(R u4 Z987 4),(R (R Z7279 u46 46) u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2222,Z3527,(R (R (R Z5123 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1313 u58 58),Z7633,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2576,Z3874⟩,⟨⟨(R Z541 u79 79),(R Z5852 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2834 117),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z722,Z7056,Z722,Z722⟩,(R u103 Z2007 103),Z3237,(R (R (R Z4966 u32 32) u79 79) u96 96)⟩,⟨⟨(R u53 Z1036 53),Z7340,(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u124 Z2278 124),Z3591,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,Z7431,Z1135,Z1135⟩,Z2407,Z3716⟩,⟨⟨(R u103 Z317 103),(R (R Z5620 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1469,(R (R Z7693 u46 46) u110 110),Z1469,Z1469⟩,(R u124 Z2700 124),(R Z4088 u79 79)⟩,⟨⟨(R u68 Z586 68),(R (R Z6859 u46 46) u110 110),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1827 4),Z2899,Z4512⟩,⟨⟨Z877,(R Z7171 u64 64),Z877,Z877⟩,Z2050,Z3359,(R (R (R Z5019 u79 79) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5431 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,(R (R (R Z7485 u46 46) u64 64) u110 110),Z1178,Z1178⟩,(R u103 Z2444 103),Z3760⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1507,(R (R (R Z7765 u46 46) u64 64) u110 110),Z1507,Z1507⟩,(R u117 Z2737 117),Z4218⟩,⟨⟨(R u78 Z681 78),Z6934,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u68 Z1864 68),(R u57 Z3010 57),Z4624⟩,⟨⟨Z958,Z7228,Z958,Z958⟩,Z2151,Z3427,(R (R Z5056 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R (R Z7561 u46 46) u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2489,Z3829⟩,⟨⟨Z450,Z5792,Z450,Z450⟩,⟨Z1590,Z7825,Z1590,Z1590⟩,(R u53 Z2762 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z710,(R (R Z7005 u46 46) u110 110),Z710,Z710⟩,(R Z1949 u46 46),(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z4908 u32 32) u79 79) u86 86) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z7291 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2238 u105 105) u123 123),Z3538,(R Z5164 u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1349,Z7643,Z1349,Z1349⟩,Z2622,Z3878⟩,⟨⟨Z546,Z6719,Z546,Z546⟩,⟨Z1729,(R (R (R Z7851 u46 46) u64 64) u110 110),Z1729,Z1729⟩,(R u117 (R u103 Z2844 103) 117),(R (R (R Z4447 u32 32) u96 96) u114 114)⟩,⟨⟨Z758,Z7077,Z758,Z758⟩,(R u103 Z2012 103),(R (R Z3258 u123 123) u125 125),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7366 u46 46) u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2295,Z3609,(R (R Z5242 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5294,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R (R Z7392 u46 46) u110 110),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2321,Z3647⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1390 u89 89) u123 123),Z7657,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R (R Z2661 u113 113) u123 123),Z3883⟩,⟨⟨(R u4 Z557 4),Z6781,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1765,Z2859,(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨(R u78 Z797 78),Z7107,(R u78 Z797 78),(R u78 Z797 78)⟩,(R u103 Z2023 103),(R u124 Z3307 124),(R (R (R Z4986 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5362 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,Z7448,Z1156,Z1156⟩,Z2417,Z3729⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1475,(R (R (R Z7729 u46 46) u64 64) u110 110),Z1475,Z1475⟩,(R u53 Z2721 53),(R Z4108 u79 79)⟩,⟨⟨Z599,Z6902,Z599,Z599⟩,(R u4 Z1836 4),Z2906,(R Z4572 u106 106)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z7187 u64 64),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,(R u103 Z2062 103),Z3384,(R Z5029 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1195,Z7504,Z1195,Z1195⟩,Z2463,Z3778⟩,⟨⟨(R u68 Z378 68),(R (R Z5646 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1565,(R (R (R Z7793 u46 46) u64 64) u110 110),Z1565,Z1565⟩,(R u117 Z2751 117),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u78 Z692 78),Z6956,(R u78 Z692 78),(R u78 Z692 78)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 Z3015 57),(R Z4644 u126 126)⟩,⟨⟨Z970,Z7243,Z970,Z970⟩,Z2190,Z3469,(R (R (R Z5115 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5516 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1294,(R (R Z7574 u46 46) u110 110),Z1294,Z1294⟩,(R Z2501 u110 110),Z3840⟩,⟨⟨Z493,Z5819,Z493,Z493⟩,⟨(R (R Z1602 u79 79) u96 96),Z7835,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2807 53),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z715,(R (R Z7027 u46 46) u110 110),Z715,Z715⟩,Z1966,(R (R Z3183 u46 46) u58 58),(R Z4930 u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z7306 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2243,Z3566,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5318 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R (R Z7407 u46 46) u110 110),Z1090,Z1090⟩,(R (R Z2345 u110 110) u125 125),Z3690⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1415 u32 32),Z7675,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2672,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R Z6805 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u103 Z1802 103),(R Z2881 u64 64),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z7123,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u103 Z2027 103),Z3331,(R Z4994 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5389 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,(R Z7460 u64 64),Z1161,Z1161⟩,Z2430,Z3737⟩,⟨⟨(R u4 Z346 4),(R (R Z5631 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7754,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2726 53),(R (R (R Z4139 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z621 u14 14),(R (R Z6913 u46 46) u110 110),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u68 Z1851 68),Z2910,(R Z4588 u106 106)⟩,⟨⟨Z938,Z7197,Z938,Z938⟩,Z2073,Z3413,(R Z5035 u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5442 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1218,(R (R Z7518 u46 46) u110 110),Z1218,Z1218⟩,(R (R Z2478 u46 46) u64 64),Z3789⟩,⟨⟨(R u1 Z392 1),Z5686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1569,Z7810,Z1569,Z1569⟩,(R u53 Z2755 53),(R Z4311 u90 90)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6973,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u117 (R u103 Z1913 103) 117),(R u124 (R u122 Z3092 122) 124),Z4672⟩,⟨⟨(R u4 Z982 4),(R Z7264 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2211,Z3491,(R (R (R Z5120 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5542 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,(R Z7604 u64 64),Z1302,Z1302⟩,(R Z2506 u110 110),Z3866⟩,⟨⟨Z517,Z5834,Z517,Z517⟩,⟨(R u1 Z1663 1),(R Z7842 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2819 53),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z719,(R Z7035 u64 64),Z719,Z719⟩,(R Z1974 u110 110),(R Z3233 u64 64),(R (R Z4945 u79 79) u90 90)⟩,⟨⟨(R u53 Z1027 53),Z7335,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2267 u60 60),Z3585,(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z7428,Z1101,Z1101⟩,Z2402,Z3710⟩,⟨⟨Z302,(R (R Z5617 u32 32) u96 96),Z302,Z302⟩,⟨(R u124 Z1430 124),(R (R Z7683 u46 46) u110 110),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R Z2692 u60 60),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z580 68),(R (R Z6844 u46 46) u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1818,Z2895,Z4484⟩,⟨⟨(R u65 Z849 65),(R (R Z7148 u46 46) u110 110),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2044,Z3353,(R (R Z5014 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5402 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1166,(R (R Z7479 u46 46) u110 110),Z1166,Z1166⟩,(R u103 Z2438 103),Z3756⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5636 u32 32) u96 96) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7760,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2732 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z651 u79 79),Z6923,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1860 68),(R u57 Z2926 57),(R Z4614 u126 126)⟩,⟨⟨Z952,(R (R Z7211 u46 46) u110 110),Z952,Z952⟩,(R u57 Z2089 57),Z3422,(R (R Z5046 u79 79) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5505,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z7530 u64 64),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2486,Z3806⟩,⟨⟨(R u65 Z418 65),(R (R Z5778 u106 106) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1573,Z7818,Z1573,Z1573⟩,(R u53 Z2759 53),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z707,(R Z6981 u64 64),Z707,Z707⟩,Z1937,(R u124 (R Z3103 u123 123) 124),Z4707⟩,⟨⟨(R u4 Z989 4),(R Z7282 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2224,Z3530,(R (R (R (R Z5125 u32 32) u86 86) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5589 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1341,(R (R Z7639 u46 46) u110 110),Z1341,Z1341⟩,(R Z2581 u58 58),Z3875⟩,⟨⟨Z543,(R (R Z5862 u114 114) u126 126),Z543,Z543⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7847 u64 64),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨Z723,Z7065,Z723,Z723⟩,(R u103 Z2008 103),Z3245,(R Z4967 u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z7342 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u124 Z2285 124),Z3593,(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R Z7433 u64 64),Z1137,Z1137⟩,Z2408,Z3718⟩,⟨⟨(R u103 Z323 103),(R (R Z5621 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1470,(R (R Z7701 u46 46) u110 110),Z1470,Z1470⟩,(R u124 Z2701 124),(R Z4092 u79 79)⟩,⟨⟨(R u68 Z587 68),(R (R Z6878 u46 46) u110 110),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1828 4),Z2900,(R Z4556 u106 106)⟩,⟨⟨Z882,Z7173,Z882,Z882⟩,(R Z2055 u39 39),Z3373,(R (R Z5020 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R Z7487 u64 64),Z1179,Z1179⟩,(R Z2450 u79 79),Z3762⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1509,(R (R Z7772 u46 46) u110 110),Z1509,Z1509⟩,(R u117 Z2740 117),Z4234⟩,⟨⟨(R u78 Z684 78),Z6937,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1865,(R u57 Z3011 57),(R Z4626 u114 114)⟩,⟨⟨Z961,Z7229,Z961,Z961⟩,(R (R Z2157 u46 46) u58 58),Z3441,(R (R (R Z5060 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5512 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R (R Z7562 u46 46) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2490,Z3830⟩,⟨⟨Z456,Z5795,Z456,Z456⟩,⟨Z1592,(R (R Z7827 u46 46) u110 110),Z1592,Z1592⟩,(R u53 Z2763 53),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩,⟨⟨Z711,(R Z7008 u64 64),Z711,Z711⟩,Z1951,(R u57 (R u53 Z3123 53) 57),(R (R Z4913 u79 79) u86 86)⟩,⟨⟨(R u68 Z1004 68),(R Z7292 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2239 u105 105) u123 123),Z3540,(R Z5171 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5593 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1358,(R (R Z7648 u46 46) u110 110),Z1358,Z1358⟩,Z2634,Z3879⟩,⟨⟨(R u4 Z548 4),Z6725,(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1760 u106 106),(R u117 Z2845 117),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z765,(R (R Z7078 u46 46) u110 110),Z765,Z765⟩,(R u103 Z2013 103),(R (R Z3259 u123 123) u125 125),(R (R (R Z4982 u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z7372,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2316 u46 46),Z3610,(R (R Z5243 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5308 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R (R Z7394 u46 46) u64 64) u110 110),Z1082,Z1082⟩,Z2336,Z3651⟩,⟨⟨Z228,(R (R (R Z5609 u32 32) u96 96) u106 106),Z228,Z228⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z7663 u46 46) u110 110),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R (R Z2665 u113 113) u123 123),Z3884⟩,⟨⟨(R u4 Z560 4),Z6787,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1787 u39 39),Z2865,(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u78 Z799 78),Z7108,(R u78 Z799 78),(R u78 Z799 78)⟩,(R u103 Z2024 103),(R (R Z3314 u96 96) u126 126),(R (R (R Z4987 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1157,(R (R Z7449 u46 46) u110 110),Z1157,Z1157⟩,Z2420,Z3732⟩,⟨⟨(R u4 Z340 4),(R (R Z5627 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1476,Z7736,Z1476,Z1476⟩,(R u53 Z2722 53),(R Z4118 u79 79)⟩,⟨⟨Z615,Z6905,Z615,Z615⟩,(R u4 Z1837 4),Z2907,(R (R Z4581 u106 106) u126 126)⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z7190,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,(R u103 Z2064 103),Z3385,(R (R Z5030 u79 79) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5438 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1203 u32 32),(R (R Z7508 u46 46) u110 110),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2472,Z3780⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1566,(R Z7795 u64 64),Z1566,Z1566⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R u78 Z695 78),(R (R Z6967 u46 46) u110 110),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u117 Z1905 117),(R u124 (R u122 Z3089 122) 124),Z4648⟩,⟨⟨(R u4 Z976 4),(R Z7247 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2195,Z3470,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5517 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1296,Z7576,Z1296,Z1296⟩,(R Z2502 u110 110),Z3841⟩,⟨⟨Z512,(R Z5821 u126 126),Z512,Z512⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z7837 u46 46) u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2808 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z716,(R (R Z7031 u46 46) u110 110),Z716,Z716⟩,(R Z1971 u110 110),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z7317,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2253,Z3568,(R Z5199 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z7424,Z1093,Z1093⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3691⟩,⟨⟨(R u78 Z269 78),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1418 u60 60),(R (R Z7678 u46 46) u110 110),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2673,(R Z4054 u79 79)⟩,⟨⟨(R u4 Z566 4),Z6823,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1805,(R Z2883 u64 64),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z7124 u46 46) u110 110),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u103 Z2028 103),Z3337,(R Z4995 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5395 u90 90) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,(R (R Z7464 u46 46) u110 110),Z1163,Z1163⟩,(R u103 Z2432 103),Z3738⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7755 u46 46) u110 110),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2728 53),(R (R (R Z4140 u32 32) u86 86) u96 96)⟩,⟨⟨(R u78 Z631 78),(R Z6916 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1853 68),Z2911,Z4592⟩,⟨⟨Z940,(R (R Z7198 u46 46) u110 110),Z940,Z940⟩,Z2076,Z3417,(R Z5038 u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5464 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z7520,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R Z2479 u64 64),Z3799⟩,⟨⟨(R u1 Z396 1),Z5692,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1570,(R (R Z7812 u46 46) u110 110),Z1570,Z1570⟩,(R u53 Z2756 53),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6976,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u117 Z1914 117),(R u124 (R u122 Z3094 122) 124),(R Z4680 u114 114)⟩,⟨⟨(R u4 Z984 4),(R (R Z7268 u46 46) u110 110),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2212,Z3503,(R (R (R (R Z5121 u32 32) u86 86) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5544 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,(R Z7617 u64 64),Z1305,Z1305⟩,(R u57 (R u53 Z2512 53) 57),Z3868⟩,⟨⟨Z535,(R Z5837 u126 126),Z535,Z535⟩,⟨(R u1 Z1668 1),(R (R Z7843 u46 46) u110 110),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u53 Z2821 53),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z720,Z7038,Z720,Z720⟩,(R Z1976 u110 110),(R Z3234 u64 64),(R (R Z4951 u79 79) u90 90)⟩,⟨⟨(R u53 Z1032 53),Z7338,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u124 Z2274 124),Z3586,(R (R Z5235 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z7429,Z1129,Z1129⟩,Z2404,Z3712⟩,⟨⟨(R Z303 u39 39),(R (R Z5618 u32 32) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R (R Z7684 u46 46) u64 64) u110 110),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,(R u124 Z2697 124),(R Z4076 u79 79)⟩,⟨⟨(R u68 Z581 68),(R Z6847 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1822 4),Z2896,Z4496⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z7157 u64 64),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2046,Z3355,(R (R (R Z5015 u79 79) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5417 u90 90) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,(R (R Z7483 u46 46) u110 110),Z1172,Z1172⟩,Z2439,Z3758⟩,⟨⟨(R u68 Z361 68),(R (R Z5637 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1500,(R (R Z7763 u46 46) u110 110),Z1500,Z1500⟩,(R u53 Z2735 53),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u78 Z679 78),(R (R Z6928 u46 46) u110 110),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u68 Z1862 68),(R u57 Z2928 57),Z4619⟩,⟨⟨Z954,Z7218,Z954,Z954⟩,(R u57 Z2095 57),Z3424,(R Z5050 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5508 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1233 u96 96),Z7536,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2487,Z3823⟩,⟨⟨(R u65 Z424 65),(R (R Z5781 u106 106) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1575 u32 32),Z7821,(R Z1575 u32 32),(R Z1575 u32 32)⟩,(R u53 Z2760 53),Z4386⟩,⟨⟨Z708,Z6989,Z708,Z708⟩,(R Z1945 u46 46),(R u57 (R u53 Z3110 53) 57),(R Z4716 u126 126)⟩,⟨⟨(R u4 Z990 4),(R (R Z7287 u46 46) u110 110),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2233,Z3531,(R (R (R Z5126 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5590 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,Z7641,Z1347,Z1347⟩,(R Z2582 u58 58),Z3876⟩,⟨⟨(R Z544 u79 79),Z6213,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1712,(R (R Z7849 u46 46) u110 110),Z1712,Z1712⟩,(R u117 Z2836 117),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩,⟨⟨Z725,Z7070,Z725,Z725⟩,(R u103 Z2009 103),Z3246,(R Z4972 u79 79)⟩,⟨⟨(R u53 Z1039 53),Z7350,(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R u124 Z2287 124),Z3595,(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z7439,Z1146,Z1146⟩,Z2411,Z3719⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5623 u32 32) u96 96) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1471,Z7702,Z1471,Z1471⟩,(R u124 Z2709 124),(R Z4096 u79 79)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1831 4),Z2901,(R Z4560 u106 106)⟩,⟨⟨Z885,Z7176,Z885,Z885⟩,(R u103 Z2058 103),Z3375,(R Z5021 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5434 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z7488 u64 64),Z1181,Z1181⟩,Z2454,Z3763⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1518,(R (R Z7783 u46 46) u110 110),Z1518,Z1518⟩,(R u117 Z2741 117),Z4240⟩,⟨⟨(R u78 Z686 78),Z6940,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1871,(R u57 Z3012 57),(R Z4628 u114 114)⟩,⟨⟨Z964,(R (R Z7234 u46 46) u110 110),Z964,Z964⟩,(R (R Z2159 u46 46) u58 58),Z3445,(R (R (R (R Z5075 u32 32) u86 86) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5513 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2497,Z3833⟩,⟨⟨(R Z461 u14 14),(R (R Z5805 u114 114) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1594,(R (R (R Z7829 u46 46) u64 64) u110 110),Z1594,Z1594⟩,(R u117 Z2782 117),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨Z712,(R Z7015 u64 64),Z712,Z712⟩,Z1954,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4920 u79 79) u86 86)⟩,⟨⟨(R u68 Z1006 68),Z7295,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2240 u123 123),Z3546,(R Z5174 u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5594 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1367,Z7649,Z1367,Z1367⟩,Z2635,Z3880⟩,⟨⟨(R u4 Z551 4),Z6734,(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1762 u106 106) u114 114),(R u117 (R u103 Z2846 103) 117),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨Z767,Z7083,Z767,Z767⟩,(R u103 Z2014 103),(R (R Z3263 u123 123) u125 125),(R (R (R Z4983 u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7373 u46 46) u110 110),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2318 u46 46),Z3613,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5312 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R Z7396 u64 64),Z1087,Z1087⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3675⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1392 u123 123),Z7673,(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2666,Z3885⟩,⟨⟨(R u4 Z561 4),(R (R Z6789 u46 46) u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u103 Z1796 103),Z2878,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z7114 u46 46) u110 110),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u103 Z2025 103),Z3317,(R (R (R (R Z4989 u32 32) u79 79) u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5381 u90 90) u106 106),Z35,Z35⟩,⟨Z1158,Z7450,Z1158,Z1158⟩,Z2428,Z3733⟩,⟨⟨(R u4 Z341 4),(R (R Z5628 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1481,(R (R Z7737 u46 46) u110 110),Z1481,Z1481⟩,(R u53 Z2724 53),(R Z4120 u79 79)⟩,⟨⟨Z619,Z6908,Z619,Z619⟩,(R u4 Z1838 4),Z2908,(R (R Z4583 u106 106) u126 126)⟩,⟨⟨Z917,Z7191,Z917,Z917⟩,(R u103 Z2066 103),Z3386,(R Z5032 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5439 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1208 u32 32),Z7510,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2475 u46 46) u64 64),Z3782⟩,⟨⟨Z387,(R (R Z5649 u32 32) u96 96),Z387,Z387⟩,⟨Z1567,Z7803,Z1567,Z1567⟩,Z2753,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z6970 u64 64),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u117 (R u103 Z1909 103) 117),(R u124 (R u122 Z3090 122) 124),Z4654⟩,⟨⟨(R u4 Z978 4),(R (R Z7253 u46 46) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2198,Z3471,(R (R (R Z5118 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1299,Z7586,Z1299,Z1299⟩,(R Z2503 u110 110),Z3854⟩,⟨⟨Z514,Z5822,Z514,Z514⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z7838 u46 46) u110 110),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2810 53),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z717,(R (R Z7032 u46 46) u110 110),Z717,Z717⟩,(R Z1972 u110 110),Z3211,(R (R Z4940 u79 79) u90 90)⟩,⟨⟨(R u68 Z1015 68),Z7333,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2255,Z3575,(R (R Z5209 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,Z7425,Z1098,Z1098⟩,(R (R Z2347 u105 105) u125 125),Z3692⟩,⟨⟨(R Z277 u86 86),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1419 u32 32) u60 60),Z7679,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2678,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z574 68),(R (R Z6825 u46 46) u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u103 Z1808 103),Z2891,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z7133 u46 46) u110 110),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u103 Z2029 103),Z3341,(R (R Z5000 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5396 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1164,(R (R Z7475 u46 46) u110 110),Z1164,Z1164⟩,Z2433,Z3739⟩,⟨⟨(R u4 Z351 4),(R (R Z5633 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1497 u125 125),Z7756,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u53 Z2729 53),(R Z4154 u86 86)⟩,⟨⟨(R u78 Z633 78),Z6917,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1857 68),(R u57 Z2921 57),Z4594⟩,⟨⟨Z948,(R Z7201 u64 64),Z948,Z948⟩,Z2082,Z3418,(R (R Z5040 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5479 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z7522,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,(R (R Z2480 u46 46) u64 64),Z3801⟩,⟨⟨(R u1 Z398 1),(R Z5761 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,(R (R (R Z7814 u46 46) u64 64) u110 110),Z1571,Z1571⟩,(R u53 Z2757 53),Z4367⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z6978 u46 46) u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1924,(R u124 Z3095 124),(R (R Z4688 u114 114) u126 126)⟩,⟨⟨(R u4 Z986 4),(R Z7277 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2220,Z3505,(R (R (R Z5122 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5549 u106 106) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1310 u58 58),(R (R (R Z7629 u46 46) u64 64) u110 110),(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u57 (R u53 Z2518 53) 57),Z3873⟩,⟨⟨(R Z540 u79 79),(R Z5842 u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z7844 u46 46) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2833 117),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z721,Z7042,Z721,Z721⟩,(R u103 Z2005 103),(R Z3235 u64 64),(R (R (R Z4953 u32 32) u79 79) u96 96)⟩,⟨⟨(R u53 Z1033 53),(R (R Z7339 u46 46) u110 110),(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R u124 Z2276 124),Z3589,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,(R (R Z7430 u46 46) u110 110),Z1134,Z1134⟩,Z2405,Z3713⟩,⟨⟨(R Z306 u39 39),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1447,Z7692,Z1447,Z1447⟩,Z2699,(R (R Z4082 u79 79) u106 106)⟩,⟨⟨(R u68 Z583 68),(R (R Z6852 u46 46) u110 110),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1825 4),Z2897,(R Z4508 u126 126)⟩,⟨⟨Z875,(R (R (R Z7169 u46 46) u64 64) u110 110),Z875,Z875⟩,Z2047,Z3357,(R (R Z5016 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5418 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,(R (R Z7484 u46 46) u110 110),Z1177,Z1177⟩,(R u103 Z2441 103),Z3759⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1505,(R (R Z7764 u46 46) u110 110),Z1505,Z1505⟩,(R u53 Z2736 53),Z4206⟩,⟨⟨(R u78 Z680 78),(R Z6931 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u68 Z1863 68),(R (R u57 Z2929 57) u58 58),Z4620⟩,⟨⟨Z956,Z7220,Z956,Z956⟩,Z2145,Z3425,(R Z5053 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5509 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z7548 u46 46) u110 110),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2488,Z3827⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5788 u106 106) u126 126),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1579,(R Z7822 u64 64),Z1579,Z1579⟩,(R u53 Z2761 53),Z4396⟩,⟨⟨Z709,(R (R Z6997 u46 46) u110 110),Z709,Z709⟩,(R Z1948 u46 46),(R u57 (R u53 Z3116 53) 57),(R Z4731 u126 126)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2236 u105 105) u123 123),Z3534,(R (R (R Z5155 u86 86) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5591 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1348,(R Z7642 u64 64),Z1348,Z1348⟩,(R Z2585 u58 58),Z3877⟩,⟨⟨(R Z545 u79 79),Z6716,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1720,(R (R (R Z7850 u46 46) u64 64) u110 110),Z1720,Z1720⟩,(R u117 Z2843 117),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨Z730,Z7071,Z730,Z730⟩,(R u103 Z2010 103),Z3247,(R (R (R Z4979 u32 32) u79 79) u96 96)⟩,⟨⟨(R u53 Z1043 53),(R (R Z7358 u46 46) u110 110),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2290 u106 106),Z3596,(R (R (R Z5241 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z7440 u46 46) u110 110),Z1151,Z1151⟩,Z2413,Z3722⟩,⟨⟨Z334,(R (R Z5624 u32 32) u96 96),Z334,Z334⟩,⟨Z1472,(R (R Z7727 u46 46) u110 110),Z1472,Z1472⟩,(R u124 Z2710 124),(R (R Z4098 u79 79) u114 114)⟩,⟨⟨(R u68 Z590 68),Z6898,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1833 4),Z2902,(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z7179,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,(R u103 Z2059 103),Z3376,(R Z5025 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5435 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z7501,Z1182,Z1182⟩,Z2459,Z3775⟩,⟨⟨(R u68 Z373 68),(R (R Z5643 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R Z7787 u46 46) u110 110),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126)⟩,(R u117 Z2744 117),Z4251⟩,⟨⟨(R u78 Z689 78),(R (R Z6942 u46 46) u110 110),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u53 Z1879 53),(R u57 Z3013 57),Z4630⟩,⟨⟨Z966,Z7235,Z966,Z966⟩,(R (R Z2161 u46 46) u58 58),Z3460,(R (R (R Z5089 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5514 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1291,Z7567,Z1291,Z1291⟩,Z2498,Z3835⟩,⟨⟨(R Z462 u14 14),(R Z5806 u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1597,(R Z7832 u64 64),Z1597,Z1597⟩,(R (R (R Z2805 u86 86) u114 114) u126 126),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩,⟨⟨Z713,(R (R Z7018 u46 46) u110 110),Z713,Z713⟩,Z1962,(R (R Z3180 u58 58) u64 64),(R (R (R Z4924 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z7298,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2241 u105 105) u123 123),Z3550,(R Z5177 u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5596 u32 32) u96 96) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1373,(R Z7651 u64 64),Z1373,Z1373⟩,Z2639,Z3881⟩,⟨⟨(R u4 Z554 4),(R (R Z6760 u46 46) u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1763 u106 106) u114 114),(R u117 Z2847 117),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z7091 u46 46) u110 110),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R u103 Z2018 103),(R u124 Z3295 124),(R (R (R Z4984 u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7384 u46 46) u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2319 u46 46),Z3620,(R (R Z5246 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17581 ok17581)
