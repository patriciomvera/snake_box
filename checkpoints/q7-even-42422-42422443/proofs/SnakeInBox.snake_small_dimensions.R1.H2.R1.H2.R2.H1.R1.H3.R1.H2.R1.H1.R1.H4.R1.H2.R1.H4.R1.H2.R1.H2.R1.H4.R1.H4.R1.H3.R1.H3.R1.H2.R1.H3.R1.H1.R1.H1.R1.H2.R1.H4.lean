import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 13288128572) (lf 90117)) (node (lf 6715398561535624495238) (lf 14630821966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12349472928) (lf 9372026949020989390894) (lf 12349472928) (lf 12349472928)) (node (lf 136904835899593) (lf 1022435873809694758) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1384593) (lf 100064618266629) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907620) (lf 98967589650476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 9372062982216054931510) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 81373255860236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 119858311241772) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 15436709990) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 136354475212878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693419988264353848) (lf 7674566191972782178324) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 981886983751221386) (lf 1144013270325116980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 123158993928236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709958062240) (lf 1044959917650018318) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277083) (lf 8560118000500578123808) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3506533) (lf 122058944790596) (lf 1204363)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 119858847662132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164704931299370) (lf 882806688678707256) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403045515) (lf 12214919222) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 13691633710) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 9150548933142830039098) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 8560172032700990390284) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 136353804124246) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1144039664308437092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 999880487445430292) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 1026920779524898870) (lf 158331889188880) (lf 158331889188880)) (node (lf 16711622809) (lf 1035951071141085228) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644005) (lf 1022405086409916438) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 127554087092256) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 126458870685798) (lf 12550774955) (lf 12550774955)) (node (lf 1035945575395639430) (lf 9372026952319524274228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194661) (lf 811068) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758734477) (lf 1785863) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 15033860148) (lf 1450033) (lf 1450033)) (node (lf 1080978823225868432) (lf 14631403598) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 84671925010446) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1080959575597105157) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930329) (lf 1022395190134030348) (lf 136904298930329) (lf 136904298930329)) (node (lf 9408965512754617893054) (lf 96767089967126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 123157785034757) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1126002723126591642) (lf 981884786002280494) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805189808295) (lf 16845586458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522871) (lf 11140562982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 59927477723173) (lf 1117018060974129252) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399365) (lf 123159933534262) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 1022439175163199568) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 16643981319) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 139650191573046) (lf 11879686313) (lf 11879686313)) (node (lf 679957) (lf 131956429389936) (lf 679957) (lf 679957)) (node (lf 7986798647) (lf 9529950222) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 963869282075574277) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322647) (lf 1008905284120641580) (lf 135802505322647) (lf 135802505322647)) (node (lf 192420910907470) (lf 16845471756) (lf 192420910907470) (lf 192420910907470)) (node (lf 3211535) (lf 114359544709146) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 117661435486294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 1144009971320078382) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642313) (lf 1022418281489170468) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 122057602613296) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 14898937916) (lf 286731)) (node (lf 8486322024707295297670) (lf 125353386082382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 9150666052579048063176) (lf 16845684774) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1646761) (lf 131950455947269) (lf 1646761) (lf 1646761)) (node (lf 1062946280693858444) (lf 11543363628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697860) (lf 1026932877709574202) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192074417) (lf 87970325725196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5570224147) (lf 123156846125100) (lf 5570224147) (lf 5570224147)) (node (lf 6863008549520194945170) (lf 14362001486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 1080987070233444438) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775325369) (lf 7231862348601457147924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805747853) (lf 112162400935990) (lf 10805747853) (lf 10805747853)) (node (lf 101717107974297) (lf 119858310791212) (lf 101717107974297) (lf 101717107974297)) (node (lf 827491) (lf 1022405086275698708) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 104464342564896) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3457383) (lf 118760544075846) (lf 1597587)) (node (lf 11879653541) (lf 15034171527) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 8855401024664405458996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941707) (lf 1130525564609478712) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 12483354682) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 15033810990) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010252492816) (lf 1080983769819512890) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056437) (lf 108861046964236) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 837765197128482862) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 15436824678) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 1035953273654001764) (lf 8120901719) (lf 8120901719)) (node (lf 69826438225983) (lf 108861583835156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319057) (lf 1080963973643681797) (lf 1319057) (lf 1319057)) (node (lf 34638710399019) (lf 8486529189186280128556) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003074085041039229092) (lf 1130500273559961622) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 96768029491236) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 136354475319416) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 981886985562439734) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 15235268670) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 1835143) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 136351522422836) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1026938376475672662) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 720654009731645454) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 136355548954736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962432152) (lf 1022407284762116108) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 1035930177802911802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094124077) (lf 918836590242381870) (lf 4094124077) (lf 4094124077)) (node (lf 9076843046387410583718) (lf 1022418281220735008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277113) (lf 114360350015526) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1080990363332509798) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638077641) (lf 1144034164334379062) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 1022439175700070488) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 14631256122) (lf 16174686377) (lf 16174686377)) (node (lf 5973254165) (lf 1080989268585611364) (lf 5973254165) (lf 5973254165)) (node (lf 16712130775) (lf 108861181181966) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 123157382332421) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 6863008545114027376684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 1022405085873045518) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 738678303845810208) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 15034056839) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 8855401021365870575662) (lf 140200551866543) (lf 140200551866543)) (node (lf 108807751488355205353373736) (lf 1022425978070679588) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260743) (lf 107764488110136) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 118760007204926) (lf 1138821)) (node (lf 3825541159) (lf 131950455947342) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 8412553066105004310580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579047833768) (lf 1022435874480783408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812045835) (lf 11543830572) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 125355869110316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 119859250315322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 91268860657676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 1035922481221517356) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 16107044942) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 9371981935014948159574) (lf 122609976631447) (lf 122609976631447)) (node (lf 136904835801273) (lf 91269397528596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10738679948) (lf 963870384741597238) (lf 10738679948) (lf 10738679948)) (node (lf 16711622839) (lf 1008923975818592300) (lf 16711622839) (lf 16711622839)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 8560172043696106668064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3359083) (lf 127557308317776) (lf 106501)) (node (lf 15637815465) (lf 131956026171504) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1035951071677956148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 16845832248) (lf 1958091) (lf 1958091))) (node (node (lf 1206973497100812292) (lf 638981) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015105872015) (lf 136351119769646) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 1035951072080609338) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 127552744914956) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238889312262) (lf 95666571952174) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002839869819446395028) (lf 15302656100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901657) (lf 1117019166458445926) (lf 8120901657) (lf 8120901657)) (node (lf 1720444884026638398) (lf 84672461881366) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15100813457) (lf 1144014369970962486) (lf 15100813457) (lf 15100813457)) (node (lf 11584834534455803985946) (lf 9371981911925203976236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 11006345252) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 139653010145287) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 119860459126838) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 1022431477910601798) (lf 16175177901) (lf 16175177901))) (node (node (lf 783705509597364358) (lf 15436128358) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 12214452278) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 15034171596) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 6125057700878335901710) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 837768490630152199) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091735) (lf 981880387821486124) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 124803965485068) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 122055857782806) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 1116994971095728186) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 9371783754641110941742) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 1022425977802244128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 101166881374256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 1144040758115811430) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 1117015865104990262) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 16846094424) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 819749699107340332) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1144040762880540774) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 127552879132686) (lf 17114783927) (lf 17114783927))) (node (node (lf 155032951603210) (lf 1026919680147488820) (lf 155032951603210) (lf 155032951603210)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 139653010940118) (lf 1022413881966198798) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211543) (lf 7969741125347505913888) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120682653817520134) (lf 126457528508518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819308705) (lf 1117012566033236014) (lf 12819308705) (lf 12819308705)) (node (lf 136905372803303) (lf 16845668388) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244369) (lf 122058139484216) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 8560181070686570725444) (lf 1138823)) (node (lf 7046766629) (lf 119861129830486) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 119860459110452) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 15235153968) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 12080685108) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 139649520484396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232238784583) (lf 981902378993893434) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085498367919390896) (lf 101164465455116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1116987274514333740) (lf 12013756563) (lf 12013756563)) (node (lf 11363464596172608782356) (lf 15034138710) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804116066455) (lf 136354476015736) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 7969822183543728963604) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 158331889188880) (lf 119858982346806) (lf 158331889188880) (lf 158331889188880)) (node (lf 16711622837) (lf 1035947772606201900) (lf 16711622837) (lf 16711622837)) (node (lf 13134568226422340206660) (lf 1022435872601735188) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260711) (lf 8560226086891635212320) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3539307) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 139652607565950) (lf 3959791659) (lf 3959791659)) (node (lf 963880284776317062) (lf 8855464075059188760628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 124808529051708) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 14362386518) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 13691682868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 8486529196882861523002) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 5903633721598635327502) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 119858445459502) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930803) (lf 17047486590) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 9372026978707803340900) (lf 123709622509721) (lf 123709622509721)) (node (lf 1148555360443678942) (lf 87970996813846) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476967587) (lf 102263641718842) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 7896017207143898185774) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563297027211302) (lf 1044959918186889238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 127554355527716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598023) (lf 3424633) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 1080989263820882020) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 123157516763190) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 13288366150) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 16107044871) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (node (lf 729171) (lf 136354073247864) (lf 729171) (lf 729171)) (node (lf 8523800679) (lf 7674638246268285353998) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 112162266734644) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 6862999537914772619308) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 1022435872064864268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 91269800181786) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 1144016568994218042) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 1026932876904267822) (lf 12819325111) (lf 12819325111)) (node (lf 66527500754985) (lf 1044959918857977888) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244349) (lf 107763951239216) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 981896882577490058) (lf 9371972910223507357750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114718383) (lf 7231763265011608305676) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 112161729863724) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 14362968150) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1144031961552699470) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 84672327663636) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1116991672560844852) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136281) (lf 9150422824656682041388) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025113761) (lf 1130512367651176462) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 96767761055776) (lf 3326231) (lf 3326231))) (node (node (lf 100617059360931) (lf 139651667968005) (lf 100617059360931) (lf 100617059360931)) (node (lf 12752191664) (lf 8486529190285791756334) (lf 12752191664) (lf 12752191664)) (node (lf 136904835915945) (lf 1022421580158320678) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375445) (lf 972885277557686332) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 13959299132) (lf 155653)) (node (lf 8486285992611741450374) (lf 14630838350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 9372062977818008420398) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 1130525563401519142) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1646737) (lf 100064484048903) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 963882482926272570) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 7969669056758351577100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 119858310512647) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 16107798640) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 123159933796438) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419987324829752) (lf 87970862596116) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10805797013) (lf 1144013270459334708) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 1026932876770050092) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709957996704) (lf 15234875406) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178785) (lf 101165807632416) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3359079) (lf 127556503011396) (lf 1335435)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 123157382545460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958125) (lf 1022424879901212728) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 12482723845) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 11677581358) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 9371909862027747311674) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 107761535320076) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 810743599364210734) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1117019166055792742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 9932603412) (lf 2056379) (lf 2056379))) (node (node (lf 158331889188880) (lf 1026920779659116598) (lf 158331889188880) (lf 158331889188880)) (node (lf 9150418326558640242840) (lf 1080987067414872108) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 128108474179749) (lf 1022407285433204758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 747687702123823140) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 131956428636165) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 925805) (lf 1859644) (lf 925805) (lf 925805))) (node (node (lf 7527046280383705464964) (lf 1785991) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 125356405981236) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080987069898653840) (lf 15034056782) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 6125039686479826386958) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1080959577141149742) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 131956831289446) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 1022398488668962828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3416479) (lf 101165136543766) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 123157785649210) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 1008906383766503470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178809) (lf 104464745218086) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 59927477723149) (lf 1144039658134208517) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270277) (lf 1026940574022533174) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 13691732026) (lf 132503030833321) (lf 132503030833321)) (node (lf 5570600981) (lf 136354475901048) (lf 5570600981) (lf 5570600981)) (node (lf 7986667575) (lf 104463134605326) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 963869285229969460) (lf 14563877013) (lf 14563877013)) (node (lf 135801968320663) (lf 8412526040109193527340) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 1022398488803180558) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 118757591285786) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 14631403653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 981902378188587054) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 124805576097828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 127555160834096) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 15570108476) (lf 548875)) (node (lf 1384489) (lf 126452763508814) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 9371765743541136310324) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579048063144) (lf 124806381404208) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767374980) (lf 136348368306183) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1080976073238118458) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191877809) (lf 90169349013516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 123156846141484) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1785934) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1144037465016746070) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238745) (lf 7305649324896429572116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87971266199692) (lf 100060793061381) (lf 87971266199692) (lf 87971266199692)) (node (lf 136901614297269) (lf 123156845674540) (lf 136901614297269) (lf 136901614297269)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875)) (node (lf 3326241) (lf 7305793446681575456800) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3539303) (lf 122059079008326) (lf 1597603)) (node (lf 12416524453) (lf 125358956404836) (lf 12416524453) (lf 12416524453)) (node (lf 56630151028807) (lf 123159933517876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 1044959920468590648) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 1671173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 125356003328046) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226540187664) (lf 1117012566838542394) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007267) (lf 114358605185036) (lf 2007267) (lf 2007267))) (node (node (lf 10256632912558071889926) (lf 112161864065070) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 828761849185206420) (lf 16107913328) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401625) (lf 1080989269927788644) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884563640414) (lf 114359142055956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15100813457) (lf 1080963975053443126) (lf 15100813457) (lf 15100813457)) (node (lf 34638710399003) (lf 8855464070661142249516) (lf 34638710399003) (lf 34638710399003)) (node (lf 8707908163813707907236) (lf 1022418280549646358) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 828752495416639524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 136354475335800) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9150422830154240180278) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 1022425980218163268) (lf 892973) (lf 892973))) (node (node (lf 9961593089371192508422) (lf 15301640197) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695672361) (lf 139650057355316) (lf 62125695672361) (lf 62125695672361)) (node (lf 712787) (lf 1035945575730430038) (lf 712787) (lf 712787)) (node (lf 16443547829) (lf 7674566188674247294990) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1144009971924451374) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 139654083887216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843141784) (lf 1022408384273760268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1035930177937129530) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 837765193437495342) (lf 4094074925) (lf 4094074925)) (node (lf 9076870067985174806694) (lf 124805307662368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309881) (lf 118758396592166) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1080990363466727526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 1026943872557416502) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 15033909306) (lf 16174686353) (lf 16174686353)) (node (lf 565269) (lf 1117018065604640868) (lf 565269) (lf 565269)) (node (lf 16712130743) (lf 114358739402766) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161576596) (lf 123157383012404) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 981884785868062764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479638) (lf 1022407284896333838) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 90170691190816) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 125358016864356) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833775) (lf 9150548926545760272430) (lf 140200551833775) (lf 140200551833775)) (node (lf 132506789404901) (lf 1044959919126413348) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 108863999754296) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 122058542137406) (lf 1204357)) (node (lf 7046766631) (lf 136348368306254) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 1130525564072607792) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885787659) (lf 11677319173) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 126455380754476) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027648652) (lf 123157785198650) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789224625) (lf 96766418878476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 1035922481355735084) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 16643981390) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 125359359737956) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 792714902304587796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10335977612) (lf 963870384875814966) (lf 10335977612) (lf 10335977612)) (node (lf 136901614297257) (lf 9371909854331165917228) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859747) (lf 124804502355988) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 107762877497376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3391851) (lf 127558247841886) (lf 172037)) (node (lf 15637881001) (lf 136354072666232) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 1080987067951743028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 104460248924220) (lf 1958059) (lf 1958059))) (node (node (lf 1206988890263601156) (lf 1089614) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 139649654702126) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 1080987068354396218) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 6051198666989325418510) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 963865983540641797) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098977826827436180) (lf 15436873830) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900403601495359512) (lf 1144040764222718054) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884494345342271550) (lf 6789122477532624715798) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1335331) (lf 112162669371450) (lf 1335331) (lf 1335331)) (node (lf 11584825526706189451290) (lf 9372026947921477763116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 104464611000356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3252619) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 139653010219134) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 123158994010166) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 1022435875957178438) (lf 15906676941) (lf 15906676941))) (node (node (lf 95667176464518) (lf 15436144742) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914660876304) (lf 117659958689846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 125358956970084) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 112162266054661) (lf 5972959257) (lf 5972959257)) (node (lf 101717107859607) (lf 1008901985585709100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868874) (lf 1022421578413490188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 127553416003606) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 1116994971229945914) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 963882482120966190) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 1022431475360464928) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473723) (lf 882802288551755824) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1144040758250029158) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1144037462869262390) (lf 13758980235) (lf 13758980235)) (node (lf 16175194287) (lf 16846143582) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 819749699241558060) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1117024662674407536) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 5903633724897170210836) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 1008908582655574060) (lf 31339772813353) (lf 31339772813353)) (node (lf 139652943790294) (lf 1022418280012775438) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227927) (lf 8560036935707285307424) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952419553286) (lf 131955086647408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12819243169) (lf 1144034163797508142) (lf 12819243169) (lf 12819243169)) (node (lf 132506789404873) (lf 1022413883576811558) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260753) (lf 127555697705016) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 108864805060676) (lf 1204359)) (node (lf 3825606697) (lf 123159664312325) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 123158993993780) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 16845766704) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 12080701492) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 1008923976758116410) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367650955440) (lf 999876089398919180) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 1116987274648551468) (lf 14161240211) (lf 14161240211)) (node (lf 11363464594523139899412) (lf 125358687682646) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571270) (lf 139653010899070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531562716496056) (lf 101165002326036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 158331889188880) (lf 123157516566533) (lf 158331889188880) (lf 158331889188880)) (node (lf 136901614280873) (lf 1080983768879988780) (lf 136901614280873) (lf 136901614280873)) (node (lf 13134568226422340206628) (lf 1044959918052671508) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309863) (lf 114359947362336) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 125359358771205) (lf 3959808043) (lf 3959808043)) (node (lf 1035937878814244998) (lf 9371972909123995729972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 118753900298300) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 14362402902) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 12080234548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 9371972912422530613306) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 6124994650483552600078) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 1026916381478387758) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 126459138850916) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 9372063007504822370404) (lf 136903762043081) (lf 136903762043081)) (node (lf 1148555360443678910) (lf 738672806287671318) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013838499) (lf 963872580610506757) (lf 12013838499) (lf 12013838499)) (node (lf 1126004372998078634) (lf 981883686490636334) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777095) (lf 15234940950) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 96768163708966) (lf 3408183) (lf 3408183)))) (node (node (node (lf 139269) (lf 3449251) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 1080989263955099748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 981902378725457974) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 15235334214) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 16107233392) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 126456051843126) (lf 11879702697) (lf 11879702697)) (node (lf 5973368901) (lf 139652608131198) (lf 5973368901) (lf 5973368901)) (node (lf 8523800663) (lf 96766553096206) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 98961281417221) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 810742496161595436) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1022439170599796748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685))) (node (node (lf 125906229469349) (lf 13691297870) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 123156979892270) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 15235022880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 108863462883376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 1105925) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1144050653720461432) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9150620988537844842550) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 7969633027961332547596) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14027071633) (lf 94567060324396) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1786060) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 15034171470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 6051252713483388846100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 1116991671687872519) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 9371783753541599313964) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622460577) (lf 1022435872199081998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162395) (lf 828750296393383968) (lf 3162395) (lf 3162395))) (node (node (lf 127005338427555) (lf 139651668025470) (lf 127005338427555) (lf 127005338427555)) (node (lf 12752191648) (lf 8855464071760653877294) (lf 12752191648) (lf 12752191648)) (node (lf 136905372803301) (lf 1022424878693253158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 999906875724562492) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 999917870841004092) (lf 155655)) (node (lf 8486322021408760414342) (lf 15033491534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277955) (lf 6863008549512073887796) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 1044959919260631078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384601) (lf 14630838277) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907596) (lf 102266124582956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 119860459159610) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 82472767504396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 119858311258156) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 16644669560) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1144034166481862742) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 6125057704176870785044) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805797005) (lf 837769595174993974) (lf 10805797005) (lf 10805797005)) (node (lf 12416639157) (lf 1117004869317623852) (lf 12416639157) (lf 12416639157)) (node (lf 1013431976446263456) (lf 16845488142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211553) (lf 999887084515196960) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3408231) (lf 8560226107782356140102) (lf 1597579)) (node (lf 12416524455) (lf 15034171397) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 981902378591240244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941731) (lf 1022425979412856888) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 12483338298) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 123159933567034) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 7969885229540465754124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147957909) (lf 819750798618968110) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 1835226) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1144040763820064870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 7305793440084505690132) (lf 25502253116) (lf 25502253116))) (node (node (lf 1319065) (lf 1035927978779656246) (lf 1319065) (lf 1319065)) (node (lf 1531963) (lf 1117015864433901612) (lf 1531963) (lf 1531963)) (node (lf 134705543946405) (lf 1022408384944848918) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 7305658340891777351716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 131956428808304) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 918836590779252790) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 2056252) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 1835141) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 126455917625396) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898621072) (lf 139651667968078) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224480056518695862450) (lf 6493974567954688507918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1116988374025961518) (lf 2214797335) (lf 2214797335)) (node (lf 30239992635415) (lf 136354877866086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905540248) (lf 1022399588180606988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 999881586957058070) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338083) (lf 1026922978548154426) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504365) (lf 8412535048407959912494) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211577) (lf 107763280150566) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 90671650296583557193433100) (lf 1144039658604183652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 1035947773277290550) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 15235416144) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 17046683653) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 12482887738) (lf 11879686289) (lf 11879686289)) (node (lf 729157) (lf 139653010784382) (lf 729157) (lf 729157)) (node (lf 17114800375) (lf 107761669537806) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 963869285364187188) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 8855247897879028072492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862875) (lf 1022399588314824718) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 127553684439066) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113556504708) (lf 14631403655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309487) (lf 1008923975952810030) (lf 105015911309487) (lf 105015911309487)) (node (lf 108807456308923179341512744) (lf 1022421580024102948) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342661) (lf 12348522552) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 108864402407486) (lf 286739)) (node (lf 2751782949) (lf 126452897726542) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 837768491972378676) (lf 14161600707) (lf 14161600707)) (node (lf 8855486620552901755048) (lf 1130512369932877872) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 139647037456389) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 14631141420) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1117004870257147962) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 747674507984289804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 1026915281966759980) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 1835086) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 8486529212276024311894) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 90169885884436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87971266199692) (lf 100064618463286) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416639145) (lf 1026915279751987244) (lf 12416639145) (lf 12416639145)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 126458468032614) (lf 15637749925) (lf 15637749925)) (node (lf 56630687899719) (lf 1035947773143072820) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 12348842040) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 1671301) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 126455514972206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271052884049936) (lf 1144034164602814522) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2007251) (lf 8560262104693537964044) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 112161864081454) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098979476296319140) (lf 16644784248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 1144039664711090276) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 118757188632596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1843361) (lf 1116992772072472630) (lf 1843361) (lf 1843361)) (node (lf 11584834534455804051498) (lf 9371972904725949218860) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9003056068993060733092) (lf 124804636573718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 101166076067876) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 139653010145285) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 9371783759039157452854) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 15235317828) (lf 16175177957) (lf 16175177957))) (node (node (lf 783705509597364358) (lf 15301910628) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 102266795671606) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 1080981572004216918) (lf 14698602707) (lf 14698602707)) (node (lf 136355885383860) (lf 7969714093854136991758) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3825410069) (lf 819754097153851444) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 139654620758136) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454455960) (lf 1022413881831981068) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 1080966174076698682) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423171021246464044) (lf 981886985025568814) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1908841) (lf 1022421579755667488) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 122056931524646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1117019160351539302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1035951071812173878) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 14496325720) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 783720902222528556) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 125356808634426) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257321074708) (lf 1080990368097239142) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17114783975) (lf 118756785979406) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1026919680013271092) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1008906383632285740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373654) (lf 1022408384407977998) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293461) (lf 6789149504627947126816) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 125358016880740) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 1035947772740419630) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 136904835916005) (lf 11006664740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 114361557975096) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 127556100358206) (lf 1335429)) (node (lf 3288670245) (lf 136348502523982) (lf 3288670245) (lf 3288670245)) (node (lf 6778593349) (lf 9371783757939645825076) (lf 6778593349) (lf 6778593349)) (node (lf 909421) (lf 1044959919931719728) (lf 909421) (lf 909421))) (node (node (lf 5033271307) (lf 11678031918) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 131952938975276) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 1026922976333381690) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587536) (lf 7231952416195958210572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1080958477495304236) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 17046683726) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 126458871365734) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 96766955749396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10738630796) (lf 119858981683205) (lf 10738630796) (lf 10738630796)) (node (lf 12416622761) (lf 123159933452332) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 1022421578950361108) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8560181050895361425440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 136354072682616) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 1144037462735044660) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 124807320944700) (lf 1859787) (lf 1859787))) (node (node (lf 1206988890464952324) (lf 1105998) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7010555477762724118670) (lf 100067638165556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 1117015865373425722) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 8559955861018387841038) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 963865986829303854) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296204436) (lf 16107962480) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509769) (lf 1144046261780856944) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310257855) (lf 7231844335302459260950) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 112162669387834) (lf 2617548835) (lf 2617548835)) (node (lf 11584834533905444192282) (lf 9372062976718496792620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 108203214782563847118798918) (lf 1022439171270885398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 108862657576996) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3375481) (lf 204807) (lf 204807)) (node (lf 33538124898341) (lf 1035953267547095140) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047094345) (lf 1026932877441138742) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 1022439174492110918) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 16107044869) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 14631223350) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 126458468597862) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 90169483231246) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 112162266718260) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 9371729710346070769708) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868826) (lf 1022425976460066828) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 87971265249306) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436579) (lf 1144016568389681157) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 119860459061294) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642343) (lf 1022435873407041568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 11811651632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3441023) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 1144046255204073477) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 8486529194683838267446) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 15571116136) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 837764097616855084) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1144046260438679664) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 6789077440436839301140) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 8412553061706957799468) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025179345) (lf 124804099702798) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 91270202834976) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 136353133142136) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416589985) (lf 1117015864568119342) (lf 12416589985) (lf 12416589985)) (node (lf 132506789404841) (lf 1022418281623388198) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293521) (lf 999903577189630012) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 8560226106682844512324) (lf 1335431)) (node (lf 7046832169) (lf 123159664713814) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 1035940076561678388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 124806918275128) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 12214255621) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 100067235512366) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784527) (lf 8412679170193105797178) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085497268139327664) (lf 9395732492) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7748434236364146507923) (lf 1144008871808172037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 126458199326806) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1035953273251348580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121530463204868280) (lf 882786895388966932) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 19327623192) (lf 123157517213750) (lf 19327623192) (lf 19327623192)) (node (lf 136901614280857) (lf 1144034163663290412) (lf 136901614280857) (lf 136901614280857)) (node (lf 13134568224772871192612) (lf 15234924564) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375405) (lf 118757993938976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 125359359058020) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 8855473082258443518004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 124809065988156) (lf 1663147) (lf 1663147))) (node (node (lf 11611021453) (lf 1785861) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898653896) (lf 9372026955618059157562) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056371) (lf 7305586271203111387150) (lf 2056371) (lf 2056371))) (node (node (lf 963870386017198214) (lf 1035923580733145134) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772796951) (lf 131956697071716) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043033) (lf 9372026979807314968678) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555360443547838) (lf 90170020102166) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11476983971) (lf 963872583899070522) (lf 11476983971) (lf 11476983971)) (node (lf 1126004372998078618) (lf 9371756733043346669614) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777063) (lf 16845553686) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 101166210285606) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204805) (lf 3473785) (lf 204805) (lf 204805)) (node (lf 33538393350157) (lf 1117018060839911524) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 1008923976489680950) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 16845946950) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 16643981317) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 131953610063926) (lf 11879702673) (lf 11879702673)) (node (lf 5973368853) (lf 125359359623268) (lf 5973368853) (lf 5973368853)) (node (lf 8523800631) (lf 101164599672846) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 98964972617780) (lf 14563877015) (lf 14563877015)) (node (lf 105015642742935) (lf 7896017206044386557996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1044959917515800588) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 101165404979226) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 13691314254) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 1026916379263615022) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 16845635616) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 114361021104176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 95666571689989) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 1144050653854679160) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9371981917422762115126) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1835212) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 126458467762254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264484952) (lf 6789122476433113088020) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073868947) (lf 1116991672695062580) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511025036863824265240) (lf 963882481986748460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709958062288) (lf 1022439170734014478) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195163) (lf 7231952427191074488352) (lf 3195163) (lf 3195163))) (node (node (lf 127005875298467) (lf 139651668041854) (lf 127005875298467) (lf 127005875298467)) (node (lf 12752126112) (lf 9371972905825460846638) (lf 12752126112) (lf 12752126112)) (node (lf 132506789388489) (lf 1022425978204897318) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 13153894460) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 14496235580) (lf 155659)) (node (lf 8486322024707362447494) (lf 125353251864654) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624713411) (lf 1008906384169156660) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803241) (lf 15235072038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646745) (lf 125353386082309) (lf 1646745) (lf 1646745)) (node (lf 1062944631225090188) (lf 13691617324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 123158994042938) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074449) (lf 84671790792716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812127763) (lf 123156845395973) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 17047322750) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1035951073959657558) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775456441) (lf 6493992585651732906004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094669) (lf 112162400288773) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974313) (lf 1144026467081895980) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709555343520) (lf 1022399588717477908) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244321) (lf 10737909792) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3424615) (lf 114362497499206) (lf 1335443)) (node (lf 15637749927) (lf 15034171525) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8486466143189543338036) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 1130512370469748792) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 12482723847) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 14631157806) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 1026940574290968634) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023669) (lf 8560181039900245147660) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 819750798753185838) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 15302606948) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1144046261378203760) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 107762072190996) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 1035927978913873974) (lf 15100813465) (lf 15100813465)) (node (lf 34638710399027) (lf 1144037462198173740) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003074085041039229124) (lf 1130494776001740822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 91270471270436) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 131956428824688) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 7896044233139708969014) (lf 5436416071) (lf 5436416071)) (node (lf 893029) (lf 12751495230) (lf 893029) (lf 893029))) (node (node (lf 43433863553039) (lf 1835015) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688745) (lf 131953475846196) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609772716176) (lf 123159665279062) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114405) (lf 6789122473134578204686) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 1116988374160179246) (lf 3825410071) (lf 3825410071)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570648) (lf 1022401787203895308) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3383707) (lf 10066821142) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094124085) (lf 9371765740242601426990) (lf 4094124085) (lf 4094124085)) (node (lf 8781695141208057757862) (lf 1022413883174158368) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227961) (lf 108862791794726) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1144039658738401380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 1117012566570106934) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 16846028880) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 17046741118) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 117660227125306) (lf 16174686381) (lf 16174686381)) (node (lf 729109) (lf 1035953272311824484) (lf 729109) (lf 729109)) (node (lf 16712130791) (lf 8560181040999756775438) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 119858848112692) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862871) (lf 1130485979371716622) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 6789140497428692369440) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855876) (lf 15034056709) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866551) (lf 8412679163596036030510) (lf 140200551866551) (lf 140200551866551)) (node (lf 108807751456828358694338600) (lf 1022424878559035428) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 7969876246530466807864) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3293529) (lf 114361960628286) (lf 548899)) (node (lf 3288670247) (lf 131950321729614) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 1008908583192444980) (lf 14161633475) (lf 14161633475)) (node (lf 9150634525732254580904) (lf 972874283179769904) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 11543814188) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 15033794604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 1144026468021420090) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057856689) (lf 7969741114352389636108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 1026915282100977708) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 15435874382) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 9150621006130030886998) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 747678906030800916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10738679956) (lf 963870381587218437) (lf 10738679956) (lf 10738679956)) (node (lf 12416639129) (lf 1144008871808450604) (lf 12416639129) (lf 12416639129)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 7969876233336327274528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3309929) (lf 122059750096976) (lf 1089541)) (node (lf 12416589993) (lf 131956026155120) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1080983769416859700) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 15235219512) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 1671303) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 131953073193006) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 1026943872825851962) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 118756651761676) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 95662746484741) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098979476296319124) (lf 17047437438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901705) (lf 1080990369439416422) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884563509310) (lf 127553281785876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15100813465) (lf 1144014369836744758) (lf 15100813465) (lf 15100813465)) (node (lf 11584834534455804051482) (lf 8855473077860397006892) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9003074083391570215076) (lf 1022425977131155478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 855774093315112996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 139653010202750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 963882482657837110) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 16845930564) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174434898054) (lf 15435874309) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 13691699254) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 1144031966787518550) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 87970459942926) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 837768495663366196) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091751) (lf 6641611587432091074604) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 1022418279878557708) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 118757322850326) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608580) (lf 1080966174210916410) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 8412553062806469427246) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 1022424878290599968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 1117019160485757030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 1080987068085960758) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 15235481688) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1117019165116268646) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 122055320911886) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270046982567772170) (lf 1026919677798285319) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653868811560468630) (lf 8412535047308448284716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940122) (lf 1130494775464869902) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162391) (lf 7231871362397781671968) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 126457528492134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819308721) (lf 1080983769014206510) (lf 12819308721) (lf 12819308721)) (node (lf 128108608659625) (lf 15235055652) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211601) (lf 118759604551736) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 7674737355146901635140) (lf 1597573)) (node (lf 3825541157) (lf 139647037456462) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 963882482523619380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893027) (lf 11811971120) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 11678048302) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 136350985551916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 1144016568389845050) (lf 44535523139599) (lf 44535523139599)) (node (lf 1085498367919587504) (lf 7969822179145682452492) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 1080958477629521964) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782372) (lf 14631485526) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804653068439) (lf 131956429504624) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521802424) (lf 7231952420594004721684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1318945) (lf 119858982330422) (lf 1318945) (lf 1318945)) (node (lf 12416622745) (lf 1026940573351444524) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 108862389141536) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 139652607549566) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044291) (lf 8486529193584326639668) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 124807857881148) (lf 1859755) (lf 1859755))) (node (node (lf 11610988683) (lf 14362001413) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1144037463137697850) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 81373390077966) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 119858444746757) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 16644833400) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 9371981942711529554020) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203773386943) (lf 7969714098252183502870) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 102259816349701) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276699) (lf 918833291707449390) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 1130525562327777302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335879) (lf 3408249) (lf 335879) (lf 335879)) (node (lf 33538124898317) (lf 1035953267681312868) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047159881) (lf 119858981879862) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 1044959921408114758) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 16107217008) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 15033876534) (lf 97318524526737) (lf 97318524526737)) (node (lf 981902380672499858) (lf 131956026736752) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 91268994875406) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 112162266054663) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 6715425585324827770924) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331803290) (lf 1022431474018287628) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 90170288537626) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 1144016568860000314) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 123158993944622) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500755017) (lf 1022439171941974048) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195197) (lf 104465416306736) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1187973) (lf 3473791) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 9150611981338590085174) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 16846225512) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 112161729847340) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 1671246) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 123159664312398) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 82473304375316) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1080962875541815348) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 8855274919476792344620) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025179297) (lf 1022425976594284558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 7674638256163890004000) (lf 3293463) (lf 3293463))) (node (node (lf 127005875314855) (lf 136353133158520) (lf 127005875314855) (lf 127005875314855)) (node (lf 104465954111648) (lf 1144037462332391470) (lf 104465954111648) (lf 104465954111648)) (node (lf 136904835915977) (lf 124805710315558) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 12751192124) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 118760409858116) (lf 1597575)) (node (lf 7046897705) (lf 1026938369496236039) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 1144026467618766900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 1022421581366280248) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 12214902838) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 102266258800686) (lf 105015240155307) (lf 105015240155307)) (node (lf 43435743043599) (lf 8855401027962940342330) (lf 43435743043599) (lf 43435743043599)) (node (lf 974947) (lf 7969876222341210996748) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1144008872278605868) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1080989269525135460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 972858889278554132) (lf 2089211) (lf 2089211))) (node (node (lf 19327623184) (lf 123157517230134) (lf 19327623184) (lf 19327623184)) (node (lf 16711622825) (lf 1026943871886327852) (lf 16711622825) (lf 16711622825)) (node (lf 134705812644037) (lf 16845537300) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440941) (lf 122056528871456) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 126458870669414) (lf 11611234467) (lf 11611234467)) (node (lf 1035945575462789254) (lf 9371981916323250487348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 127558583386172) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758505101) (lf 1785989) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 14631206964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 9372062984415078187066) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 82472901722126) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 1035923580867362862) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930791) (lf 136354743648356) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930377) (lf 9372063008604333998182) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148555359906676926) (lf 91269531746326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013854883) (lf 119859250765882) (lf 12013854883) (lf 12013854883)) (node (lf 1126004372998013082) (lf 918834391219093550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108608413863) (lf 124804905009178) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 882796790993616934) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335877) (lf 3187075) (lf 335877) (lf 335877)) (node (lf 33538124849165) (lf 1117018059967332359) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9150548930943806783542) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 1022435876628267088) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 16644087928) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 136351656640566) (lf 16174686383) (lf 16174686383)) (node (lf 680005) (lf 126458871251046) (lf 680005) (lf 680005)) (node (lf 7986798679) (lf 1044913185855340558) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 98965106835508) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322663) (lf 981883686356418604) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364418639) (lf 15234859020) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 10335256602) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 117661435469910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 1035923578652573742) (lf 12819292335) (lf 12819292335)) (node (lf 66527500738633) (lf 1022408385884373028) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 118759067680816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 98965106622469) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 95669054717996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 9372026953419035902006) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 119858310512645) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 15302492260) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 139652607492174) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264484920) (lf 720657308266528788) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 120409073868939) (lf 1144013269854748677) (lf 120409073868939) (lf 120409073868939)) (node (lf 94300641405253634983526424) (lf 119860459044908) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1013431976446263456) (lf 1130525561790906382) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244315) (lf 7969822190140798730272) (lf 3244315) (lf 3244315))) (node (node (lf 127005875364007) (lf 117656804573262) (lf 127005875364007) (lf 127005875364007)) (node (lf 104465954111648) (lf 9371981913024715604014) (lf 104465954111648) (lf 104465954111648)) (node (lf 132506789388457) (lf 1130512369261789222) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359063) (lf 999907975236206652) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p32805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21843ab4b7582ce272e07c808a8d73243c5b1862f0d2e1a5435c803d007e39dc6f885971c9d25c61e483c711dd1ae607e86a90d621c5411791570e3e1ae431787230116424c00e80510b8a0e641c882e707de25c45ba89cb14e625d44d38913038e0f1c1e98fae96eb39dc70485b31cb9243e5b186b90d6218bc3548d9f121e17ec34b86950b4e1c542d4822f01fa00fc045801d12e308bc1cc82e703bd243e5b1862f121e25c411786070d2d2d8e358862f0d52181434a89c788ce1c4a4b8c90f138e1c8c72282eb12e1271e4878d9f0c7618bc39186991c8a25c407b82850732271c5ba8c10938f0f1c5b14971873225c483689c5078e25b24b8c9c7078e25c28acc0fb0115243e6cf86b10d521c543038605121d454e0cb8400921f39148a983c7121d454e3178723138e27148a991590115243e35e863b0d522d8c487832ea2b31a6407d8400921f0f2401d9159121e022c8a481a90801456631d82e7080206241424b6392e225b41e4808b22922d8c05e82849b3f1af435887230d52455c2fd8e4507421c5c718816702c60cbc6cf8311182210041e482e716c5455e35886a90e2605a438a4b7587962dd28aac75710c21dc28a9c9c7138a45228a8d04d0f75453e3a688530fe11e3e429878e94cf2994533808aa29b03c4045514b82d2022a8a4c2eb05d2022a1d8c23907920ec28a3c2d9228b19cc15d5143a25e156431f84d509a6090c8a0c23f005944fe183830521e143fe38f867921fd44f638f86ed0cea1cea85ac3d32169447688e873a9007216c401513b82d208bc89cc0fd01151f563ee87d49053211441450c987a64322437c86f0f9a1cb435083aca26f419443151358d060b0415b5133885e396a889c17b2225434e2c590d2a2631b64331872aa25f18d435f8558a25b10bc2da512b81de033a87bc465011540ee3919039078240ec182830721ed44a63c1877b90be1dea893c7890e9f1d3c03550398e4618f4125824d20711f1e42987c6a24b190c34247cb902a1f2a891c1ad0b0144862df860ea23f193c34a511d8d6e0eea88dc65d0e5544663398698906f20dc31051178ce21ce288ac6ef0e7143ce39186c3060a0c1c879855a90cb1c8c2aa86c307851d0e3a188648e8f1d1c4318724a2271c8c12383db077d4446123863ea21f195c885510d8482442e0608284a0c71c8c0bf847720c64426391824d02fe0f02883c6690e614416338873ea16b1b74397454780d642d41c14543822604fa291c543010e151a28ec5230d6a1472881c66b0dba0f5c39651018db2198c39645b98b1616e287fc3e90e7543f61f5873aa1f7089c11085a8a1f3163c2c9820290631d1c41886209067188414b883310ce1e9a87bc47721e543d6054817d21e711d401650f188e611bc01650ef8b9e16da876c82710e943ae2c88593005943a636d855f0e55439e4328867107d439681e883ca1c7195c84a50e18cba1cb286fc58d0caa425286ed0c110dd1f3e2c5862110661d0c3d3882510e60a6c2dc84a10e651d162c587cf0fa61d0c3a287a7104a20dc14d85b9093e188286dc7a9104f216c41350d984760a5a86bc237058a0a5a86ac6330c5e0eea821d0430c41434e21785b8a1a320a44228804a19f1ccc85fd0bf052d43361738280a197030414350c985ea0eb2863c23b218b0bd41da50c3899613ea860c87110c51eae42287aaa17f1eac4228876a17b080433b8204a177042c09350b9809e080433b907ca16f0e0403590b58f921d3e41d874ea1670c0c362811706d116f6202843a854f013c2de82a704050cd601e8221036e078a195c32b0d5e0cd2858c04f04460a8c10050af90c21e12856c4cd0aa9044606f8198821f044408786c4a1570be41dd50a9826e1bdc09c50a785ee0da281ac6f52069429622d84c08a13140c28486c4a147046c2a784d6a14300ec0b0808aa11316fc22f9088a13f06dc0f081df213b1b2c197509b836e078284cc05121353e661e483ae9f2b425431f872103013e4684c8f91089a3e627c5cf8b1f2a11147c84f8b889611447c5509b881610e284cc45508a23e3284bc45908b6122284ac723048218fa844c04f2111424e02782250115424610d837ca11f061c77f40018012000410b81c8a11b11c431f508b810602040379089840a00ac21e508788b61312842c05108be022a841cfa10cfe3e6a840c3ef1ef141fe1f883f51fad1e36430878ca0f3013c83c507d8442013c0db8204a0f70a8c83b5079840a00540455077809e088c10347e790be1f9a83ac71f0dca41ba839c5810afa069c0d59071895e022a837c67907c61cea836c39f0742022a835c469011541a6425885b0fa1419e03f8544a0cb21c43e644c385ea1b741da904f0e5912f625e80830985418e361855aa06f40dc2ad50618e4609041df50498b121924824505f85f20cca82ec58d0b4d416e37b86c4a0b31c842388558a0af0e64197505588c61c4a829c419005941460d281d70115411e32583cb0e490ebe1d7874710c6411c3e7874310e61cc430a8724a09f21cc826c8670f9d0ebe3e6886f075e1a84397504b85e60eb2824c1c70b39411e1d886190e49411639183baa087219c419504185fe0c14102503f880a11643638420a07b21c4437503b8ab21b0c1e050398ab240de26984d5005940d62c7867703fe172a305c6f10e81182630480890c15) (ReplayFast.packedGroup 6 0x3ece35586b30e253b4605280ce9ccf012c02782b89cbb1b1c2fd87129bff19240e3826693b73b8c1478fc28e3b453c81145a78d8e41542d3471b8e361a9c38e416b8e1a1c2c0b549c991de161a493c45d08c61042477c53f124d1ac60ae815b0e2d0e4e375860707261c521ddc073003a078a068c04d009e0dba036c56b00f600f4036803b01a2369c2f883bb0d6239c447746b1807600f473889c901a2369c2e6803f0c72233432585891132071c35849c981a23b4444743bb85be19cc12383db056e41041dd40d1807600f473880d092bb23c447583d111e91f3e2c586670dc24612161c91111e223ac47a858b0cce1b840f6823b1cb903462b58dff007e18e447780d122ee0b0c491896d129e2604323874584761f32161c56b01a245dc6ff88ef007e18e43a2864b058624ec4e28a65046e1f361ea9172858715ac6ff88ef01a21d1444a856b22ee1f3416188a48f9b00f40e38fb28e8b00e401e918722ee37fc82f918305870f5447340d19bfe23bc01f863900da005403d83cf05860cdc100916b01a2248c4b6894f12e6191c11d82f5075a07b437086670e8a2572068c06d00f600546ff88ef05860cdc100916b079e00fc31c91790c96034449d89c514aa08dc82581ed0dc2199c3a28a0681a337fc47782c322f20bc41e781c701a245f449440d19bfe23bc1619179038e0054008864b00da01ec19b820122d60f3c03b8039002e00f401f807d046e272482587cd10e245d4318867101a210ec24889ef13b61f3c4fd49c9838e45ac01e8e671391461e83488eaa30b07b42db5183807200f483488f491df00e401e906912e2253c1e588f485870f3c6ff88ef0c960b0c491894d129e08dc1f0898122e719ac43742c38c960f3c01f8639005e1be48b989851342220c492823b05e6412c2c481c70f9a21c440c879d0f6a166c2ce8267062e0c6c10e8451058646060a690b6a2fb08e41d687cd10e245fa8b9c39122e523be01c803d22f241a44775179879e417e6ff8039007a41a401f863911d623d4486904b0c8e1d1a6ffd05f1bfd436e86d82969bff01b403d801500fa005c6ff803d007245e444f917d111e0f2c44c517d807e18e4466807d00f6005c00a806d1bfe00f401c9179040245ac4478899038e45f28bfc6470b1220643da859d09d60c6a8bec03d112a23440f68fa2a2f7191c392516b8b1e45aa8bcc2e704820a0a6ffc6eb07220bfc1ec8dff06d243e410185f10cde1c6c2e1850d087145de3728db6a2eb162440c879d0b36099c2e682c10d2d3eae37290fe9e773eac79d83431f451ee63dc87a1908a1e828b9c03b007a45c67d88f2306263f928b7c039007e12cc249505f807600f4364905ea2db10bc7e3504b8476412a8b5c5f10dce36c28b4c2c1052d459e0e38fb0a2cb17c4860c66f0d2d21be39290c110dd458e01d803903291d1e3a387cca29f3f142d9901aa1a308ec1e883aca0d30b9c1444faf807600f47384fa5807600f482f481f862e207c42287b89da300e401e82d9047a0a0a738c3990655399e0f68fa68f3f207442d879e9cbb16dc73b83ac9c9f18cc34c4e298f561f4a6b3c4531acd389e83486a48f4b21c43d24e13838e378a706c20d1c09359e6b3806a9c0701ac6b380b49bff0e441ec83669b6f19c439d47cf846e19240e387ce9b6319bc2e24da98dd214dc3894da78ce60b7c34b47cf8db219a41eb81ed1da23e9424f87ce8fef0e4437587148c73163436385fb0b4d15ae2b58039007e18e424887f696c7211440f47f78e42278a3c5c78903411d3633185b48d77214c3a6806a8d731fdc0cd87db0f1512ae255914f00d51ac62cd87250c77207442d88688c5f056c045456b8d7218ec35d862f0d322d8c390871f0d621aa4175914920da1c5c29e85410ad535fe1518202939706848688532901320243b7c85f0edd249e2a0808a82cb05944e546bb8096014449387111afe369c35d484990ce21243524da79cce397424d8d848d771aec02680510d6214844ff8e7109ea39726bfc04d1b79249e027804d0e421af4358836b133236f449383431c61249e0278e08921f36f41a18e088c771ae45b1890f0d621aa449387170d2618ec8364a19833624d67d787728c7739c470d86bb0d6218ec317804d0096013c0288dbd1b0a382415c8e5d0a420a3c27a89348ecf21843b3490f96c6243c35c8927096e28626bcc3c716e535be5b383c716f528662ca8a191ce1359e6cf874a99f71e1c0d14a19884a139472749278e42249c25d84b719a1249e38886930c0e18ec3178cfb0a8215d429b9161210a0134025804f057235bc4938da91b6e359c6d8828f094224c2493c04b124e35e450c8d7e924f35bc02686b10d7a013c1b5862f0c76012c15c8da7143238a44938e12943313e450c4da7809a1ac435e804f06d618bc31d804b057238344938e2694331c8450c4d6f809e012c0268d6f1b4e37fc70184f9094227fa67dccfb0c5e012c31d804f0572013435886bd06d638c470d8dbd1b0a3824493c343051e249a681c101025933ee390871f011614f42b5c56b1ce61c8438f8d1b19f6157c68150af82ba04da3abd0af0ead45862a0915f8976022a8aec8750f7b216c3de484b90b6212c352480d90a620328adc7830ebf217c3af5157833643464068faf90a61e1a73bc8290fa537c636f84fb21a216d23f7c7ef1b3f)) (q (ReplayFast.packedGroup 6 0x48ae1ed9210a4531ba491152278dca488a912c52909f9488e36483990e2d488631990aaa43f055c09b521d83ba16a290dc6f30b8948662c586e11095485e17c83bca42b0cf442552138b9a1712908c2472155483e0608657047a0b54142520d8fb21da4090520b9046218a893d12703313f0e0f68fc2a0af1b2482b520982ba04f2903c225040d481635386af2407435439d485f8cf2091c42f520183ba21128ffc2f9065d47f60ac8136a3f70f8c3a051c5899647128fcc1dd23ef19542d751eb87ba47aa8fac653084147ce23891e0a3e305ec82c51ef848241128f6c2f90d8947ae12090aaa3d311c42a950fb8dce43ea8f3c4090839479637686750e71478e1ed9198a3c3195c060848ea3bf0e6438a51d38b9a109c2e150fb8bda17262e185c90c4619dc87d91d30401477629386fca1bb437439251db8796459a8ecc1bb03bd475e0bd903aa3ab03c415d51d3836e16a28e8c4050871473e33a86ed08ba473623585c2a39719d437685cb0b86089c30945f78a7e17dc38951c99f363e5c24d8ecea38f089c10047db822642a2035c7db00d5471629484faa38712bc8da51c190c246fe37e91bd902e21528ddc81d2373173437e51b79f3a3e5c27a8f388b4f18042d351b5835a161a8d9c653083641728d8c84910e546be1b8832ca35b028406651ab8e86215a8d4c15b026d469e0d8906ca34b08cc30651a38ba21bfa8d0c2410781467e1198610a33b0aec15e82450409466e10986baa333091c82251979f423e7437d8f828f671d443d982d0a32b07741965193843e084442d51918ede1d228c7c0a12255463605080cea31719e48c4c6e50e71450e36f8877228621d28b0c2dd05b6022a8a1c82910061d3427d85cd0a4e1c6a896c679222944761f190fd8cf21cfa86bc0f101a5432e11481e6a18f08c430650a385ca0b84045509f822604da169c7510f660b4a268c51d0a36134409b508f8ac613342a9508184621842834c0ef01a5417e7e585b320514106202843c92bb14a437e42c392ba0b0a701c0311c0540de3909142814b012c0524df185ae41026bfc58b1be1340e25c916090e31c8481b4867807a427a2d3c58d0b4d218636f912c90bf1c7c88e44c387a6130a42dc58b20bd216638f90fc90a70114681474d8b161d32428c65120d1213e0278d7e82cb08bc0b2484d8cc2435a422c6572195210e1e890c69077061484748358a06428a416c3f1210116662c48598824300cc09045b58b1616d20e5c0350395073601a81cc839300d40e44417806e105a059c031016502be01880ae816300c405840b5806202d2097c045025d04b6022812c82630114098412b808a04aa064c0430191032e02180ca83e3011c0f841ef808e07ba0e7c035039d07ce02381f2886701242194431809210c22dbc58b0b6d206e433881a904721c441a481790e2208a3ffc8710ffd1f8e41d87e28f3320ec3cc479190761e423adc83b0eb51ec641d87b08ecb20ec3b247f390761fca3f4c83b0fd11f86429882c8fbb214c3f0479790a61e5a3b9c8530ee51da642987688f831f743e047a38fba1e8a403c817100d1ff640b87fc906f211441b482f908a210a40ec85b10b11ede42d87b68ff7216c3fd47e590b620723edc7db0fc920463ed88108fdb1f6c3f64815902a20ba3d9c8150f651e6e40a879a8f2720543c947df90c21f7a3ebc8610fad1df6430877c9027217c409479590be1e52352c8510d49211e42786a4907321343524835908e1a92310c8390c411d4e41a862080d71d4c03547518ea201aa3a5c74b00d51d263a4806aa30f070c2ce50ef8cb6162c877459b8b12166a2cec5890b39408e02890229da3012c76849278b22249a857c04d215d45de38f91769b6f1c7c6db512b809644aa6d8c58f1b61443632b910ca2df193c8b75147847a451a882c71f2209445e38f9116a22b1c7c88a50a9809a42a2153c223054d42e611090b8a17b013c85e50fb8b1a43ea85dc03b217516f602885bc8a8701342a150e98cd243a2856c721215942ae39190aaa137088484d5089844e4222837c71f20dd080602782008407013c1014205809e0812104c04f041110f6028843c88830144220443b80a210ea21cc051087110fe028843e8e7b1c7c39e473b8e3e1cea39fc71f0e7d1ce638f87388e831c7c3a0460b8e3e182a103c04f040d078601e81e08aaf1c842ab45558e4215521e1c7230785156e390855a8aa71c842a945598e4215620e0c593038110462c884108b97163c2e54139809a04e209dc04d027504fe026813e827b013409e40d38096034a066c04b0199033e02580ce818700e406141278076049a09bc04d026d16a62c685a88b5b16342d645c98b1e17222e3c58f0b8d17162c785c48b87163c2e141df807a077a0f3c03d03cd078e01e81e283cb00f40f2441f807e107a20ec03f0839108e01f8422884300fc2104425807e10921dec72307790efe39183be87831c8c1e045ab8b1a16aa2d7c58d0b5d41560259054877700f41dd46398c9a18e2897c721225d43e602790f8a07f00fc81f518584ba09647455183885e40b2052c0cd0146029431f517d9f9e19fc7e45179887a164420686c4a2eb18dc126824b0d8a133c268802ca2e712fc2b28478a29f06540c7809b0185417e33185b6a0ab03c47685041847a03c407b82b920fa0a0a811c40b0875) (ReplayFast.packedGroup 6 0x4b9c09b41bf8276422c2e092e680af0d8c1ad80530d8a103421c405586e200147678159008e3b5c0248ee91b0a360c02a836306b642cc029813880ab011c76b80491dd236146c18055040a009c0df80530275015677680471dae0124774804d1b0a360c2df85c126ce3bc497386fb0276222c21a808a80a7144c28c86c4800b011c76b80491dd236146c180570a26146436292e706b606fc0028205010a4a92002c0491dd2360c6c285190a261b142778eed008e3b5c002805300aa16fc9b38ef10bce1bec76e92db06160c7c75b81a183421e143b381208bcf014c02a80591395015e77680471dae0124774805300aa015c50f85b10b7e17049b38ef10bce0cdc1a98edd0df64dae1c08cfb8f8e33ea2f3cd831b0a4b9c0238ed700923ba4029805500b2015c9b58edd0df604ec04381571d6e068427487871dca1f8420285e70b2a10829b5c15b25b604ec17e81170d89287e77680471dae01247748d851b064104772936b26da41f48448ed50b5a3bc42cb8a1f0a52297a9b6c36306b61b142068440a6d74db4844936b02b61c6a9b6c36306a61c5a9b5c13b2112009c38d9369844a08129b3c5bf0b821c4a952d0a9254a04da85dc15721754d960db81de860b0c141259044a38f172c8e385c2a6c716bc116905ca6c3194c20c85aea6bf195c143535d8dca4cea9adc0fb01fa0ff29acc0f501fa12329abc6910d1618fa9aac4710aad43ce36190f2a6a718f4125824d10e14d461ee9104a69f1a6c1fa871aa69b41b404586070e354d2e36e872ca5ef4bdc42a53498456079a9a3c66f0be21a529a2c6470ba246ba9a1c6eb06d14d0686e872a8d3b452434dc69d0c461a6a99fc64f09661a52430c58b10c14cf60ac8138a0731b0c2a7903907854cee1ee873aa6730bc43718822a383197c2c585d523814cde0ad813ca66b21ac4178680a1e7156c23b90f2a667176c37e5331861e166a997c875103a1bf2996c56321594cae2b191e88f5f038416780af1b3e1eba981d3030df94ca637e91bd0b694c9e396861d07594c963db881d10960c6426e8700a6471bcc2e153218bd619bc34a531f8ce2445293cd2790e59479e8f3841d080a146a98ec5650e714c6e11681e6a6330bc44114d7f885e35fa98bc2f70d894c5611c83aca62717341608682a62306dc100530f845a18328d7c87710ea2d8c40e859b0dfe070c8d7530d8d6e0cb297dd2fb10ed4c2e0ee865505014c2640d883ea5134a2443a53078bb6166c98186fea60b176c2cc53039036215a980c2fd02460cba97fc3d31fed4bf62e78598a5f720bc34152f98d6a1c6297bd03d0e554bd61e3872497ab4394395492d925624b48eb8bd4a30f104c8c352f382da0ed290ec4cd20b120ae32a921c8f831f3c0f6882b0f820d2a978c60700da022a977c115022e4bb638587050d894bae14a81eea5d303640cc52e7822e045436252e5848a07ec971c677056d4aa60ae92a8a45b188c318848c8927183491686128917124c314848a8d73039c35c84a8a5c30c1412583c0a5bf04841be87cb0ed94b760738cfaa5b7056c112835307454b6601880e30e914b5e315863d091d1a1e34686870c7d4b561918126a5a7193430752d18d9616ba3f6c7ed0ef14b3e33a8740a59b01fc2a552cb81ee1312964c12b001a07ba963c6230c62123a962c1670a954b0e044808109894b0622586baa57f1bd433b81ff0b894af6314863d05014aee23e84850c7d0db610b8035008a051c3a7436586da1adc1b252b9836a0184031879b0f961e4c0f8837f0ba2073295bc01f01154ad64148838a51b03ac94652b38b461082958c1190d894abe0dd81e2a55b16840f152ab8242001c05752a98a1a04e2953c355069a1b12952c35b0d891d763c9875ca547145421c52a1800e02c294fc7930ed94a7620290410bda108294cc08f25311d866cf8760a4d70484935812ca5371bbc39d529981964a5c3b0477f820e05c409687730efd4a5e6cf80b0a52b05c43bd8754a527026407580ce8d471b04359836a8d3f1a7c35192918e5a413c1d6528f8452078a87bc03f21ed12ae22980e709554a3604c80c2a517133428f5289903a1bfa713ce2720954a1e4118854a50b041c0954f7781b603647bb5283812e032a762c0e701ba3b12784c033006e00d478448158cd608ec43747f5902a1fd2940ce531c0216cc735527f81ba1d4440a85e8a4fb192c392527b8db24404876874ca08311648205279903a21d293bc1b5039149d613b81e0a4e700fc01c848ca4c30bfc930527182b204f2937c0ed01a549b6090926b8ece1dc2934c66b0e65499e10c874ea4cb0bfc1ec83bca4c70f741de83bf0d6e18cc39d526187ca091c1e1525f8da21cba42fc3e910bd491e3759246a4bb0bfc1f29198a4b707fc1b75259822604e2923c6c9248d433e33590cea4af0bfc1ec9044a4ab11ac3095253838e166a84ec38505ee4272928c3c72095493e1ec924d870a0fea42cc6f10cf22162925c6d3109549261808202a48f0e2c38b524585ee0e2c19652438d961b12920c0df016948fe0e38316a4070f9c17f86f1240548f6323864b175548ee0ee8332a32b1b2c8ca52398a6e48a286ac73d0e7e1adc86a52378de61b1291ac65324671b2c82e50fb8d8e43ea918c6e50e7948be04c802ca3f719e48fd522187ba488439f522d8dce172a911c6e72445))) (q (q (ReplayFast.packedGroup 6 0x3b48c6543b899a15a42a9514585be4512a1cc385214d470636f8529238150de32782310d2643dc24440bb8c864bd2055c0bb048602aaa1ad0a9274e1b12a19c515027150c60ad8351026d50be32685a8a85b120c06152b182364ac2a15c08f2855507614a941ca857035c05854298ca616a213ac2750c7d509e0da81eea84b00dc226874ea6ef4ddc058542388ba022a9e2c097278950860a293d8a83f1c24387810ea82f00a4a0b541d8b6607ca346c4690caa1a34309541b8eda1f2c1c1541982ce1532144c46b277909fe13f862b0511505e2868438a82b04bca09c7ed0865504637a860ea77b059c9de50bd840a42f42e1540f8b7e0812a06c45f0875502e2328420a813116c21c540783be01540f1540582d21c44a01c46b0a91500622f8438a7ff03b4067524385ee490a9fec40508b210729fdc483097d4fe62318544a7ef038c05853f5828a286409653f38466022a9f8c147043e4fbe095838127db1f2c3bb53eb8bf6193434b53e9a5ce04e29f3c78503314f9622e8438a7c7042c09c53e1845a42129efc6f10e794f7647488e701154b0602492c0a7b7004c00d808a861306ec184432580220064045431d864a0c7436252ab9b3e4aaa9ecc045224d4f5e97393b88b83119c2e053d5880e107a9e9c849104a16e29e8c31d03c5027e093831f064e1b1204ec09d013e18fa9e7c50b277d4f36233815d0a1615129e5c5a3083d4f2624e80ca9d8f039c06e8ec6a567119495953c7852a03229b2c22126c94f1624d80caa787020404480c3004a10729e0c08f015d4efe0ae9258a77b00e4079808a8f031dfc0b880610f021d6c05853bb85420ab431f475d89ea04b2137c0f708fa027c06140b381661d7493b426584ca186413743358b420cd29dcc15d0a1604e29dbc047276b1d449d9c7cb06f94ec6023844b0b661d449d7c79b03e14eb60428089084200a409353ab8056009c2108087024d4ea60a28107143204aa9d3c511022e04e29d2c113215d419e0419066a74708340da81cca743131425f939f8c9e12428e8c45923a14e7607e906aa737008c0665399806e113c3a74d97812e03226c6cd8d0b66365a9cbc4f51b714e5605090eaa71f18dc9c75393809a013c35153919b16378470e83151b214e3e143937f05094e3607180b4a7170c440a68120a6fb050c080812a99e7163c9be8cf319df173c677537d8bb617446764e0da6fa38346f55389862a49da70ac0eb1c294e1e01e8039050d4e163a786fb0f920e0a9c1c0df27030244057537f8b1a164c9474d8ba6fe364c1878d8aa6ff0c441898de2a6fb08641098dde9bcf00dc01a8de69aaf037c0738d56a5571d9c955537b86464dd270ac099019937ce6f98e15041e38126f9c21d042637ca8bcc45d22f14de63af80c8a6ef1d5c0cd53758b1a164c50f53739a5634a42ed8d2e9a5717442ea8d2a9b9f165c6e75371828a04b29b7c049008a36ba169c0e505a54db635986bf0b1e164421d85209c5f39d473786fb1c5d4d9e2c68593045a078a96dc58d0b2210828bcc58f0b22141c21e51218b9e39d2171c2e304661a5a859c3431b4125be01d896ea11737ac6cd83131c5540fe23084209cd316342c7807500e61832711cde10b2e388a6dac0f7097d271e35986ab08d2271a3a4c7950e91297e2af8b0c943f08ac0f149cb9caa39a427a8db492f70b6434b496f821a026c875488b8b1a163c415c087010a18322f3c4690d26169607e84c48b3f05e40ba802c8a331974368872c886b1b2c4154005808a001475f40558caa4172029c15d0a1a04ea002c0471dae0124774800500aa0d4c76e80530d921b2c1b18eed0a32117c22c8ef1086a3b9228cc6cb0d92011c76b80491dd206fc77285191de210d621a8ed509d20ca475b436382ba143402bc45d0a91014e0238ed700aa0d4c76e800500923ba485d8eb700ae3bb40ae850d08ba152481f86c70e163b9419a80531de1015e85d8eb700923ba42748ee508b242ec75b800500923ba481f840506c606fa02ac00500923ba402a850d1dda015c2d28eb70bce3b9481f8405037e1b2c1b1c59f06c63bc22f3c5a51d6e012477480550a1a13a477645c181f612fa2d2c05700923ba402a850d1dda00140238ed721760ca419386c90d963b5476e81bf1dca10d47788519844e448221ac6fb0b2e297a0dfc4050841015e0248ee900aa1434776845909ca3b9202ac055010e04f202ac0551dda012477480471dae422477880570276055c75b84e923a23b9202bc0050052042c75b81bf06c61b2c210805686c700140238ed725b63b7437d897b09d20c4c7728ed506b7169421041bf80923ba481f805789d23b9202ac0491dd2011c76b90891de200140ae845d0276152408586c9207e1c3c3638eb71dca3b7419a80539daa0c4c2cb896e800b011c76b80491dd236146c1800502ba143422e854900a604ec01492e70b8210f2029c04d06c60d6c1a987150b7e45e2002c0471dae0124774804d1b0a360c02a8089000a0d8c1ad81f700a645e2002cd831b0a012477480051d9e056421a800524e23b3a02acd831b0a012477480471dae0014767805702b2015476e8353037e04ec01392e70b8208120dfc0471dae0d4c0ac80491dd236146c1843480af05641ae8435027901560028ecf02b2011c76b80491dd236146c180550106015c0df84358a32) (ReplayFast.packedGroup 6 0x3f9ca8f54b785f652daa92c6750dda1712a91c10d024d4b7635d92dca87b104ca1e55218aca53027f3c1a7024a540278bcfe71e2d547e32b8633258e4d7c9c381d720e152de11f94b6aa3b18a431e8286a1e743cc0c0551b807a00e413f460b830204340ca43eb8cf20fac305551983d21712a8bc56526a9544696895110b51489636a9224a9df5184a775515895e1082a89d023086a5446232841caa1f00a40c0550da5620602a85c0bf091548ee365923aa11b193c846550981ea030aa83c187050d54160e88286aa07061c191827e9fcf139c2758fe69e33075c1954f179e2e139478c5501818206528dec1ed237953fe2ea8682a9fb091c1df50538d96414a23fc47f090e18fa983c641260d53ee32085db260a53e69848682a9ef188ca7ac631091153ce2318420a9e3198434154ef83aa0cb2a76c5ed29d71b9c2e254e9832a03d48a750538ca6417482985a8a9cf07540164407880e1072a72c6c70bda43ec2d485ad08b21014329841ca9c71b542948700a9c3058c09354df80a210dc01654dd844a080aa6dc0890a9147362a4805723995366251848aa9af205c41e54d582ba04e2971c1ff25c5496e37a925aa9a7175469b440f881e135a432c8650c7a155a9e9c2b722560afa8dec6d30cb617542db91bd0dfd4d4e245848f007e43c2879c02509ad211e9a990f30785201e371858b085e4f4c4238347100e1402829c1d520a54d8e2d7936303bd534641485b8a99f0b9ca58c6510d31527e11d82f503da1efe1a482970f561efa986c6a726194bee97d949f2961166e5b1882f0b36096434154cd83fe529c1b783670052056c09c53138cee0adc98985c4a9971734341512d8ace44b2a64c67305b2194434b82810b9a070ca6154c7848a07e40e054c58c3a1cb2a61c6470b355306a5e859f0aaa155c26a94bf88ee00b2a5ec4d308ea154aa5dc4710182195c24854b980561034a4a54b783a20702a5ac2f9234152ce25980c125ae122c8c38844a0e312d4838539988ea11dc2cf802d0246063a848d3990d86154a164c32b257a09fc0c38558858f4bec28c82c7059221dc84887ab008e010c14d53998aae154c35684d3065a07442cf50918a3221dc5b1930510ea207497d85db0da252c437e815527321f2484854b18bb652be9448518a1b707b486d94a0a5f7197432085190bb64beaa56c6e50e7552ae2e887cea26b19dc95f81ff0b9a44d2a54c23d0ca218faa53d03528024afa995c4cd26554a3e32b935f251e0a12a52c6230d4e1cea436c3cb046e0b148238dff0f471e8c43650dda1ba1cb28afc4b922bd528e97a913724a152862e787cea62b0bcc1e29314a93f0b041b883f8a93b0dd436b86fea7a7162c9e952f18c0a4bc28a0c64322814ade01f92b68167083405953b184264ec204fc161013d4b7e0a692de8957054c25551758e4645d29fac10727e95076109941ca9371b449a05499828a066a3e0c15125d11a7e37087c08c37186c34f48678442219aa4bc2f5292d525633a9494a69719749a55475846251d220fc461083d45660269158a8ab0e14a2a544d845e51329e2c0dd27894f2606e93c8a4871634921475d82921d729c4c20d27110b8e32882e2a533035c94c529d88ca4a722fbc6e70bed468e36991a2a8ff118c2a4547182ba51faa07c22d28e14ab611692ac815711cc05553d184564f429e6c15727c54f2e2ba93cca71f11949e55379844e503a2e0c57b0b8149de1069276a60b190498253218c4a4e3a96ac16125a921863328860a5471934990527588b64a8a91ec22924e93dde06e8f769d8b03a476251938db2464a42dc6432479214e36c885a909f050c429474d8db21d3241ac223109d1eb6204883485a3036c16893790f594c461109310800b010c00241bf88b206fa967c46325b547e637692cea0471b2c8fc462788b6408a2b5c6270ad542e60db90b88b7b11642de509b807a426aa4bc23907a60eb2a4ac6ed238d518617e9460a27f43c489f81730781450686e934aa06f03042c68471206e124431f817502f210648a054938dca445aa48c5fd2365090e36581dd108a4d84121823f005a0bf40918332a91f4ff42e146158c2a1864948519585ee0e148ca548d8bf61b1c3fb548b8dea172aa44c46b0a99452e117914aa90f19dc2e354858452077aa41c4690d2652061188612a8ff143c09d5429883a50a4210547d88ce1522a3dc089010e0804013813aa8f301140a486baa467077c91981e0839706d40e554778d8e16a2a3ac68f04f20bb28c6c0f1231951ce29b851ca8e3168c0f152b7896612ec95b841ca8df055435d546d8eae0442a35c01f084151a631186330501107e01f80f70906022c00f841e8f631ec43c4546781e20332a16c0f728594e76118939c815302a4053863ea8cb03f4118869305d9518e24193fca8c30bec016545f80560782a2ec0f1097d516e327863ea8b321c40be802ca2b305648ac515185ea0d2c8a883aca3db1c8c8f65095a3424254a2bc17702e643aa052c0ef0149515617b832ca8a71ab435a8716a8a3116c21d544f8e3e19e439c86b30c7d5136115827ea59b1d7c3b780cb000e04aa15ec08325990ad615e86330569512e2c5865b106151262f692bea88f21e439854458aae15642668570a88717c438d544185fe0f648f7543fa3ea123aa1ecb630b394bf632092fc81db)) (q (ReplayFast.packedGroup 6 0x163c3048e74aacf426c1b5479f8f3e37fa88cc2df22311fee29484cb0ff62074ab384eca5230f54335823b2521559eab3895cabdf176c2c486d110ee21d45b1881d2ab6212aaf6d09b06c957ae8328818abd30bdc1c28366abcf19a439953e385ce0ff28cac2df0569324e49a8130892b324c1ec8c93092a46541e78b390da20f7caf4524b8c660a128cac30b19260f3c5928495066e2ce436883df15522bac335823b0e5a21dc4398b630e86579457e8a8f232a0304a5d8b310826191c163859d166a070c4284c93964a427464951598c9a4172649d3e322b2579c649924aaafb1b0ca9984750ab5492e9258b18aab355ec43a524b89962bac5608afd07aa0bcc554920f151e5794434881d24962574aac8b32992712549f191592bce2c941c282f715d655f457e83d506ce2aa49078c92abd32bac5548ac129460f1c1798614abcf456437c85232baa2c62abec38505ee1a9c986832f2b8e55f41b2804f036e15c4a6055d58a524042ae6c41908210dee298837b0e0152fea5e94bf0aa54566592909d22b156b60bc84770ab5490e2e88852a2b32c9426693e30da245645758b0d15822bf41e382f30cd211c482c855302da1574395934110e6186482683b2a2b31bdc266872105ee0e14a1c924301a204cc5988aeb161a2bf48ac86470cd211c4547855307921574a4d515988e252ec8f0803f08c2428c1fb82c903ae4562aa2c6510509451e1738651228e08f4aea55358b1654d2a94c5d124a5512e33185b88f9b0f2411c864b0f994f8e24a8b38a30f461c4284495892a427459251d3a4ba0c14101509d82f64992649c38527c512561f08494938711c4a1d4495964a4274ad584950de236dc38f86f9192619d4aab91f90aba474c4e18c8708e2195c8f090372976472e23091d12395474e59a8643163238ec43492f5158138ee36a85290996200c40e84fb23a62572649c6f11b6e57343788db718472cd43218b19192621a497a95451845324e37c852315820f1c1798e3a892b2c9484e95ab0de236dc24a91f90aba2cd43218aeb19ee21a4401881d1632132c29486d512ba13ec2e695ac892b1bc46db8b350c86324c67b886b10d2218c414882f15820bcc24a84cb2a522cca67bd2f52bca2d8224accf71722341c32f82390da61754a258681092a16d271dc4cb0a521b5471d884aabc7207436985d52496136437e509d964a1bc417b95ab070a50e46db8367025255f484e88670656075c0e895e323f215743788b19099648943ff885512ba1734acf91d1297633742ed8ce0abc756acaf18202abcb0f2493e520b85e6482c97a52e3847a0b5497155e3a41e330aaf0c18f032a026c0c055df84460bb29f1c867024a4f8ca1c55dd8d56163484d832cabb71bc41f08db6abb305ec8d04cc3998e338466191c119bd54ce1809532abaf4a4c15c54c9847a5322aead2930509574ea1d86312229574631e847508ee4e1c01655cb8c62572aae7c569263d544637786c4876344dc1d854e7aa22539aae6cc931965572e26685690ab5572631e8558ab8f00f401d8332ab8b5554434548f8cde523aae1c58b0cce07b4419548f8bd6523c82e55c183da16e2adfc66b0e5956f6110820294bf297c58c4bdb8cd62f6aaddc65d0c864372adcc5db260a56de27286fca64f1f4443a93268c37187c30d4bdb8cd22f6aadad0071ffa13a479155b3811e035c05754a98ce652a2ad8c51f0a3a133c21d55af81520602888c71f0cf24442ad6c4272b3d32c60bd92169927326c64991c1196156ae37785690e7956a69928868ab4f14a45c851158ad24452ad2c6f10e75568e5b6899f133a40dc635527380fa00fc01c8077274249caad0c2d9047a443a84ac2f90482425442281d1227d55168e08c30a38f04040a19544a32346440964bafa9be471a5d5cbab0ba22eba8ccd51d09210fa61f49198a6331b5c98c438985ee04941c4832eab3f19d42e1559d8daa4a1c4ae5511807e00f42d754e7a9ce5442acdc4b323e556662659224ab2f06dc141559588e2123aac9c17b048e55aaa95d52b10d556460bd8190ab1f1bf4ac6c4e50b31562e2f592bea497162c92555898b7a06fc2f58434ab0f09dc19555858dee45d2a8ac48f2a2a1242ac1c6e90d920be48ba956aab035184362557f8c021072abec12527c555ee2659528aaf3128c2bf55778a6e1ba494554c78602531c0fc81b90c624f4aabac1fb262555ce2cb8416aae300e401d818caadf1154893556d8d8e4d8a97cc6ad25f155ae17c83c0aad3115435d55678b9a104c82e5565975a173c5d855638dce170aab0c79703e1557e26c8700aabb12642da555b8dfa136c98255598b9a4afaaabc04f00a2172a3ccc1ef0f321dd2a7fc65b29fd555636b82f1264921360f6884caaa71fbc2545551836e080aaa7c65b0baa1b4c2db554d8caa16aaaa5c17b265955268ad819aa6ef024406f9376aa8f194c82e5545a4da04aa3f8c1030343052c0d047dd8fe21f7420b55298b1654a2aa1c47708ea518401681d1065949163649244aa8319242cc553f82460caaa9ec0c125ae443aa9dc563298154e62c58665106d219e433832aaa6f133436255358cca20c2a99c303005954c6210848aaa5f07fc1b3495d8daa2572a96c087010a184aa95c7a104d554a636f884aa4271eac41782970d0607a4909552783d20dc41b3551f8182) (q (ReplayFast.packedGroup 6 0x2cd432188c915522c64a51852915824c0c1218b3097432e5450e82e3092a0fb490782d519ca0b8c643849507da08f417a8ba126162cd417183cf269657bc66e4bdb8cba45025e1c6750dda54625cfc5db0b3528765cf86f9172a19441738a1d0a462f0c33886970b9a2f6c66384cb0a52257473688552632306a5edc2e70182443ca5d8851047e503a5e1c2e3092a0fb4ad08ce517422baa50ed5cf172a0b9c3288b9f05c612541f6823d0502070c57582f51742287461a886906ea0f1c3db831697432b0430dc3c70c352e5617183cf15d62e545474b9f85c60f3c24a86f915d60bd49828a8f15fa0b9c328847123c2030488795a1297611844288633047e0fb4ac481dd03ae52543078696972b0bd49824b8ba9be172a5a9c623258e124423084c494a701c40934a5182f615b2526c22f2141291e03f82ec948b4ff4afc91e6947f0b9c88643bf872e0e548a4808b096e1a620bec30702fa0ef2171cb2505c605ec1de86c302f657241df4a27899a48da30dc37507a60bd436893270c3655524cec3d305ea154c2ac855d02da57ec39744fdabde14621bcc1ed0fa21ef41a443398baa1b5c413881d2a9e0cfc37f42e385c62bac19c8b24833f1b5c29494e3068213f20cec19d00c2067a19cc49515ae0de44ce8338900f162c41c433985ea201c58c84cb144e21a4401881d0672538c599834123f215749124a27abca2e52403d105227a15745998b19161a132c332880686f3267424a837918ba31cc1ea8bc3144e218c81e90e918b1289eaf28b6d241e314a1bcc6f9133a148c36b82f507a6342c265852906f234d473686431096567443485cd0bb6579497a8d2d174e10d461a437987a60f445fb82df06f22876af28ba7241e33921bcc67d0a52132c1e98a51149a0f4417a86d710d621a43d08803103a212ca71895d0b12187c30b8e0f06820de41bb83750b9a34b427f8c35086a193422586cb174e1ecc2d483c901c2070c136499dab56125456b83d316712016a68880492170914aba48398baa5672350c8431cee1f3a171caeb05c620e22e4c15b02750b8e5ed86a10e421be42e4852312161b5c1718e47202214a46848d0b269621d426cc4d910950b8e513866f133a194417393e3299e0fe4a8d8697034a06a423482e30b9a17ac0458a3d143a1624ace4a279216267417383f90df2148c24a8e4920222d4c2948be5240e3f0c683499d8df2148c98295a72021242e37c8c228b932f6c350899d121617247fb83c7147e391c36b8a2719c2306c9a592fb10ea337440e884b086a13648dc4a3f99ca289ea5d91f308c24d6c26245c9944e1bcc48593051c8e1b5c266849517462e9c9a586432bde21d44398b9f103a212c3a18b8109b233dc8f490110dfa1b2c28385cd0b91289e48586d7144e3fdc1e38a531c8e29146978a3f148230c466f92fb048634a2522d10110ea207442595e309b2291c5228c3319c21bf41218d2a94a71be45278a531a6a34cc61a85d5202a18241218ce4944f4c145d18ba717424d2caf1887492171254724890b0cde1bccaab8a270ca20b9c9f194cf07f2546c8358696944f4c145c5490ba60a3924266872112160b9c9f183f91fae2d4c0d4920701a6276c554499d97b61a8424a899d133e31cc368930516da3fdc1e38c0718d612545ed8c730d424c145b686d1144d2f6e35086f92b56148c89e849520224c145ed85290ce22e4417394cf228e0fe47eb90d717ca481c4ed4c238a4612546154b8b899a1c845d38b8117164164846866902da08d42614b538ce652a411e92bd20fa0ada485c721174e242c4848ba11702198c880905910e605b40bc8175209a130c42190eb046a2d4c339908c97b74c145cac6f92b562e545478afd0dda19d4aab872108e2195ca5d91f324e640dc8e54b95ab56330c5ca80c1297647cc6118461098a03ec07e819507ee540c0c84b9597422e8c5c08b8b08e24704a1d8b90944f0b9c629920f221e2f6c3198b950e591a8624a86a105ea0bcc4ce899f180e3184ad58c731fee0f245b68a2718d731bc97d8c6b0486314a513c49505ea3184ad58a2718e5318624a82f50df2148c615d5d518b9289e24a82f505e6301c4cf899d0d421c846298a2718da163c337908d172a1cbc396855d0cd653041228bc2972b193c390887710e62d8c3a195e516da568ca5d80c10c8e461a513c495133e2674880887710e62d8c3a195e516da0304121885118d6070c2e894c2907332945138e3318c21b5c68d8d1325fe345c1e388391855289e719930518c228a45138b952b8a194417393e30ce20fe434b869920d706940d482e320d5318624a8c609c67125465282f518c1344eafe86d7194a346c9828b951a2630ac1ba83c7264e38ccaaa4d138ca20b9c5138a2919a2568488780c104862f6c31e88511a261cb424881c30c8e50f443b55fd85ea3292ae2d5fd0dae329468b86432bfe30ac1ba83c725ea38ccae255ff9072345aaadc5db2ab520e69828b95144e28a466895ff048620e468984d92c03137c981530584720f24af2913707594c0e2ed9303260920e63218a27145220e4425884916c621a442b95e5172a090c68985db2b1d57fe5138a290b1238cc68983c904862e52afec2f515d557ee82783b4abf34e9429255f783da553a19cc81d2af60ce4a7155f586821c02af9c6d122355676265959cabe3) (ReplayFast.packedGroup 6 0x90c2098b4b26062d0261ed5e5079221a4720884a986f34242004a2f810e28ba5becd090b02160c664840108ce01fc5be82e7098130c661b8c30987308a42004c378baa174461c4c31986e30c461e4d178a4e1254685c4b3236930b651681eb164528b651695d3185933561e88aae985b0b8c51681eb17374cac5834615834a18525ccc5eb0b5528c62728f26945f01fc2604a2d999a28b461182e2945b333437782f5092a159c0d691fb23ca1ce439e85830b02188c3198659079e128c2338539260a28bc3218d0b17da28b466a8b992946547c6164a2f946228bc66b8b9b2146442a689d6011861342e2ea95e310821a0266ec5d5194933360f58b2e98df0bd48684c5da0ca0eca629c65f19fd30c62c492872665308e2b3931e982f040493543ad84760eb2603c23f040125ee328867312f52eae32e86809753037c8934b5f878e2ae20afc15f024d1ec63d8819896bb0dc41ca839716bd07ae1d281ea906f18c4248461f8cd608ec41b461d85820dc4481461b8a92186632784b308d6118ca7a933e8c2b0e5c61144df872e457a261c4b319b90ed6334855f0e6508d617a83d30c2a1c9430e8c0683d707ac24a84c305ea0f4c982861b0e4e0cdc37c81ad046a137c30c8d0b080234242ae90b510ea20741da44df835a1c9c36b83370cba190c28c887710ea20bc40e83b505821a1425185870a4e1c041b883fb07da0b5454043b5835a10041fe837129c62d746188c16846b06b439386d7066e1be411a8c2306e20e5c1ca8d090aba458c85a8875103a538c38085270b0e12cc4f0915e846b06b41e982f50dae1be411a83b506e234241f7855d1c8e42d443a881d2abe212a1dac23505821be40d682f507a64c1439386d7066e0fec1f682d505b60a8c14f82ab18de11c462e855d22c642d443b887510e620bc40e904d076a137c2c385270a92015c37e807508d6314ca438bab09fa578c5d444df894641c448b865d22490ed6238872100e204940ca818f013605b40ba90eb076a18fc30f84871096138426f8f2698df0bd41e99305150d2df603c812529d108d637c81ad05ea0f4c98287270dae0cdc20083fd06e20e5c1ca8d0907da15748b190b510ee21d4417881d29c61c042938587046a483c47e9070846b0bd41e993050dae333432184fd0469130e0d684c30ac60f4c17a87270dae0cdc9968581184605b429383710e02215c42a904d207a2df2261c3370df2130c6378cc319c21002685c2e905ce308c1d1807902d205842c384b329d1342666481690b01341e0d68cc38ac6330c6374cf78c5218c434b4ce58de619dc2e24ce1810201fc1d14c5da3d233242c086ad0d86317266fc1ad07f53376327911899931604a3e8582998f09c413c863e998703f42c14c6fa656158c0d685810b0614d42604c2f83063c640454c21864606525bed4c507692d7e63786fe96a30fb41fc41eb83d62ba2481c1ad0801188620090b107f507ae36b849505ea0f4c0f5861b260a2d7c0d689030c4230ba482c10d29c1240e173840118420dc4334872d10ea207437f85cd18322406259869a91ff19bc2e341eb96fa2cac24a8cc7035a0bd41e993050e4e1b5c19b8c2307da0dc41cb83951f120ff49f18cc30582241447f890112062d44380915f0cd608ec2978531201e1efc07381eb224d331e0d682f507a64c1436b867305be10041b88397072a330c37f85cd1b4e1a6c3158651097212ec73389010115330e1e98855207a1cbc2ae8c6d15f532962c592b50f9d31be2e6915f0d3531b62598582984710045ecc3fb17770b7c1f64b7d892a0f4c32182f5260a13f436b81ad16fa17344ce8cd3086a2dfa5bec51910ee20bc32e94af0d060dc416084008c430f4c17a851910e64134982861b16be30640d6920f018218845dd499d917e230c59382431519188631081908c33186c56342358cba2df46649513086a134c23a85cd133a1a0c11a82c12615130e9958563265a423c261865d0cd22c42261c16d297a06b417a83d3260a1b5c39684c310ea186411d881d160631ac23b8629035a05d4611951318da2f62611cb8311f2308a636c6290c7a4e1c31882d5257a399c0e8939898d7176cadc93090dfa1a04293957898c302e4239848e9867194c8788c330059147e379851e98bb0e5c0b1832e98b3055c09d4c538d964c04329848f091202e420c94ef005930ce20c84889863483c1f64495892a0b8c56b4c2bab964452611c6cb29cd2f9640e858917c9301e30a90dc8c3b218c30e906521912f96aad884a944f163c5134bd78cee4c8a5d0c17b2ae240ec5d08191003201bca5a80c2974305ecab8818f2076294e00d8a52972b05ecab88191207601bc06142e385c6291659288c51192475a1dfc671077d28763c1819c90e30b9c8878633077f19441738697299e11a406084b7077e2144828840085c70b8c592462182da210a171ca1d05c60f3c24a86f9172a2e841f18aeb05ea2f943108b350c8621c4522843503ba544c81184650056134c2029495233e42041644871966216242ed959d198d188617183cf092a133437785692b5a2cd4321862110e2291655494a3158118865eb8621166121c626684352a26408c2328017003e00ac23a8a4510e11886330823b0c8615a4266858928761554236816d0c421f544214be585c60f8c36b83cf08e252eca1d803f0826))))) (q (q (q (ReplayFast.packedGroup 6 0x57a48e991e70446060c1fb487196de21c41ec86cb170626844d191d718c52e0e5fc8bc50cd61b445b783cf0e5a21dc41488710d962e54afb8b831a3e296c52c91d6972b295c52a91d71a392e0e43886cb1706094424a8b270d5e1ab488481ad23e22e525c1c8710d961abc3568bfb2bb247c45c14bfb99a628fc5cb4bf997f2330a5b7cbf90d962d045e2828b10e20c143538bfb041247e45b786a710e22fec3658ad897f757a41c291d304460fe2438cbf9178a1b2c3538c8910e234dc65c86d10cd60f54169823b0e5a31d443b95e9070a1eac0f4829705820fe2438c8710d962bb25b7c3d71f8521c6365887117f244ec644928890e32f141698bfb19121b2c1ea910110e61d0caf28495237206b44d089a316de21c41fe82e11fce41c48f94bfb99121b2c5fd849499871b2c5a04c899912125264eccfb06f932261e78bf90d961ab46908cc319762bbc368910110ea200c64e8c88998734841e78bf9178a1b2c169823b244234dc63a86d10cd61cb443b88730f561d0caf28cc2a4432fe43658b41178a199c11d8d21079e2fe4145910110ee21cc3d587432bca0fb4661c3cf0d962a441c286af0d4e06b420082c105ce330c14b81e906d64f34ac381949a430f3c5fc86cb0d561aa46538d211a3a28ac88088730e8657946698b97240f547c4a94bf98d961a9c5fc873b07ba0f848fd4bfba40e0b4c6534bf98c662fe439b90ab092a1b2c9124bf98d9618c435386ad24421cf41f08553194e0b4c6314be787ba42ac31987408ab71abc356817b078218f42ad4bdd8ce24c725e2c6cb092a48dc9358bf9178a2ff25e7c6ad0d4e1594516931c978b1a9c3658bdd178a0b4c8e58bce97bb2f741f095db0e7a2fec2b391c117cd49ae943926b251346e424a5287a4d648dc3659287242244ea943c6a724e719e439d526ba46e1b2c91583df07c644ea91bc495155648dc91583cf0da21b2c356926b220221d4439880324e632246538c9da65647a464e855d099614a427d842f192949ce3a195e505a61b2c939920f07be2dba939c3df10e149ae57782d307be31d2929c64b152148de55584950d9648ac912d1b923f5481e8dc8c62a3f72bb41698ad895571b2c55551bf8da646fc42951f98d962cea8f3d44110cd472e1ee9204a37306b4926519f90ee21d45b1881d2215461e32085db18a5458e0d686af0d4e57a41c29439224a4f340ca832b04ee219a62ad1e9160121c6644887118a9451e36892892be544ee63c82d319752f8632f866117c13496af283c92a55314e34194fb1082139440e93328267314c66d86cb1a42190c099885d10ae20bc3a186830d021c9416084a30b3654f45ce41338d963484353895d1a0a04cc37f86fd06e2139489282c129f504ce51c8a370cfa1b4c36b8d2518d257a41c2943903fa07dc0ff9125026604d4160907121e253ec8f084132a160bb2635c85518d544960d683f6a16b1b1c33886e52169442e36895b8a1a3117421e50c985ce551285ac64d0bf64fac72e85a70d2a44ec38a40a981525432846c49b1e9941ae9498ee0a0a30f849ef502388d24fca808c6db22353e261c886eb0e2d3c66368872a9cef0bc4424429d844606f414e82009c8f1dcc3cb92c89c67023c0644e2da83e049a707c13d026e1ba49734d3581b252648ad8d969a5f3f7c78a84e91fb12e4e5c9932b1739325e8f88c968c37193c30d46498c9254a2689c58d2be1342636095dc99cb1144ab94cdd8e4242321dac6db0769289e3908a26999b0f7c9714c3d8db2512a618c5632aed30a63249252984f06ec9e84c25806a4eda171c39505c5207e3249253038e207a60ec64f0d2d30662e88d3886f30bd41bc8c6e977315943118629176f4c7435a855296fb1004173914e89bf100434c839509bd28b6318855292af119c25f4953835a030432b950103220434ad748078dda567a352c4b3091e122c963846f28164cfa0fac1f519c9186e25986988c2b0f4455945d9835a12cc30a861b0b0d13262598c6d0afa069c30d42e3845a0caa169c2e3066e0bd436b8a2d10e22df42648375035a0b4a264c52909961be435242d396fa132c2648871145a07ac36b86f905ea0cdc60f8c1912ae254c2b291e5223a332460e8bb7010a0504abd8807194a0f4411d866703da081c3d485d70bb24c1414b82d31ee92df65168af90993132417146a5a9c6215c4248e2d1cda05a4a6d83a28993132426586d705ea30f42648b7d10e228b437c82f5066e06b45dc95170aca47a40b691e5223a31b466486c30d6a021403c80710e7a1ce41039521079e18cc0e093050d4a162c56246a58a52132c43886d705ea56743528c310faa074c4218b4e977321c455f44c996fa21c451684c906ea06b458b856523ca44746368b1d154a46f458f44c98dae0bd461281ad0aca479488e91e918da309c5dc84c919ba30a2616c56523d12df661684cb0dae0bd45be8c3d86ea538c42b87431092185e30b92f496fb21c40f58aca90e30b8c6668a2d0df221c45be899d8aca2bea438c6f9145a333417a86d7035a34242b291631a5e132c2948c3d11862a344ce88711a262caa697ca2d199a1be46848d2b8aca2c5a5bec1ad16f934260d6911d0b0633246848c6d096a02147f38d2985da1002666c2e303d62c1c0f58a2d199a06b48b186d705ea2c8c265852911d230f454c94bb10e2) (ReplayFast.packedGroup 6 0x7e4356892d15de2d749158bec925b21c40fb86d10e5e191c43b8b6310ea2074ac785cd1006467c5b781f9092a1c9c2c486a7125a2f4c5f4c4ef09965664a719215185d24b65f4922b17de24b45fac66f267d2fa65e68c85098632a25e9c6a717ea2f4c9958563211e18c4aab85c517d248ac0fd89b329812fa649683ec97a72fa4337933f17a6564c6414bf5955a2fa4337933f1962320a5f4cbe92456327a556c5632025067e0fb86d103f2067c43a8bf4833f2dbc0fb81f9092a21c43538bf9233e311c0cf8aac988f0f3c1eb8acd19622b520cfc3cf033e2fc45749211154d2fc6995932d02f62b8a0cfc81d100630bc5f884cb033d30be56e866f2aae38ec62d8c471322475a5fcc1f70da207e45fac72b0cd219ac3204bf195ce48ac5524aad95de48ac5564bc596ba2bba5b7cbc503ee1b44438864703f22fc4397887710ea2d8c40e958f0ba22dba5f8cbc503f20f3c5b79131149621d25b7cb6f15dd2f2e645932b193d2f160fb887103f212543688727172a2f1484e8bcb0e56467c578909d035a0c742ec8ae2979719a43358bca978b07dc24a91b903f20f645744b5d82f65724ab54a4b903a209c0fb88710d5e1a9c9219527234507e60fb81eb03f221c4323949b0cd2292c1c28ad0949707dc24a86d110e207e48bd8863207a1cbc1e78cde946b054464e4327835a240c52583fc83f307dc0f583a5092a21c41e48b5d079e0f541d381f9146a0c9c5d2cb8516550c9e0d68ba5064e0e14a808ace974b1b2489282d5154107e63538891111e2a0c5468a7f2bd207e4a9d916296bb0f240fb86d110e207ac1d284950e4e1cbc8cf8b5d152a2a1c2ec8a8c96bb06b418e8b0315ba0e1459586c98d96195c06094bb08e2545401f801f059117660d686cb0d921abc35686a70c9e416499586a5212a061c5e285d8946b57bcaf9486796ba240a166c2cd05964ed23a4c385120507ce3a481f28c832a8c9158ae483ef1b240fb91d3169913ee1e4823483ef30bc364886703ee34043648867185e07dc33484fb0c8231c451a8bf5172a44c46984a358d92219c61781f709f619a43208c71146a32d45d0c3d50e6128d6364909d1a31190636e873307ae0f4c5fa922b196913ee3648867185e07dc356855d23d234620fbcc6317420ed4364864109f619a432791d30d9606b484a8c6d22de1a9430c855d0ae6142c05f87330a721b7436c86c90d5e1a9c51a8c671a46022c1c281f706d52e865d083cf09f61ab499591d30d9247c48dc85d8974313ec36484c317e20f541eb8cab194e319a5c2c1ad063b1b2c36486ad0d561aa4353865105ce546c200831d072a0e5c7e1946922be12e434b95570c1d292e1c283ec90cf21cc3a186c910ce292c5248d1919c6475c5cb8cb52bca2e92433c6c9165a06b4439874310ee2d8c27d86c90d5a1aac35486a710ce27dc4fa8ba1191a57945c282e717f2137a433c1ad23a621c432384fb0d961b2435786ad0d4e193c8f8905923d24caca5990950d4a17649e78187070a219a8e9d1d30d922cda8e9c4fb0ce21b24353931d1659137e32882e709bd44261ee8db6a12b12cc2c34fc38ca251a434c4d1f8202050c9364d0f870632863c887c8900b20142804a2b835a160a27dc4fb14552fae2e78b4489f713ec2ae86ad17d6154a617c6c916092fae3648471160913ee51584fb10e21b243568beb22f6292c5248ce320b205ec65a83c9172e2e925f5cc2f1a3e19743648863207a44c4398872b0dba1b6c7e18d0f18be1b245ca8ca107aa2faa7e1cc2f1a3e1974431903d0e561b743988a2b079e44c436486af0d4e3f0c84a9109213a48ac0be9045060a31ec4d68633175d42563648af29f871b241ea8b4515be2e5455844fb8d9213ec5964d218d561aa45c1920694571b2459644fb985e347c27d86c90c832c849958b0489f7318c32e88710c821b2c36486a70db64d0427d842f145513ee3648c6321d221c443a880310ee2d8c320865d0db64d0426586cb0d4e13ec27285990b9e28ae5a28b0511c6237c8eb8a2b15e60f2454b4d1f8d922d22653c6af0d4e493c1c283d924ca060c6534ca1870a1b2435786a719420f64a1c95e9279a479a68ec65d0e61318e3648b12985f318c61786c9165a1b243568c2d166d336635691f099870e141f08cde9973173c4304ca7a3ce57a2644c0fd0981318e3648ce3185e1b245e78cd8985f1b245a64b9781821ab435586a90d4e52ec82c91f30652118418e8397172d2feeaae868097f3240c18e9468978b0e149df886790ce0daa438c8710d961b2459f4aab8dba08d2194c0c123e652ec2308aab032a0ca40928b97a14609fa555c1a5035230ba4f6c869103a21ac41486d30d5e1a9c2db95270dfd254e3398cdc90e312545fc86d10d9621c4431903d12a619ac881872d07aa2c9c576909d15b1254e5e28aaa90e321c436586a712a62e5c4f686cb15da1b2caf28a90972f2bfc515d1f329763f9c25784b5007e06fc210801f2a3e022c2e582270b85254e4f686cb12a6329caf28b9692a727b43658a2b19a6547c35586a912a52e0e32b8b8293db1b2c3568b2723e205ec4f689eb20752f169158871172a1b2c8fd4b95870a0f7c5ca42c9835a1ab435586a92a3e3f9ca808953065247cc16482e120e12e5635786a72a5d0ec61d895e49707547c84a4b6f8d5e1a9c1c283d924ca)) (q (ReplayFast.packedGroup 6 0x158c63541fd90e207e48bd817d19b207f416483c902fa0e144d789b1172e2dc2164c385084d07f60fb88710c8e07e424a932b0d5a20942ec917b04a605f40fe8c971946197c4ae86c910ba166c5bd41fd90e207e40fb849522f605f41e481fd135e26c41648b7083fb21c40fc917b079207dc24a88250bb2094c0be86c9171e2e4c8e0895d03fa2ec2129c17d03ee1ab453b8a7919ea349c82c91f1197a0b4c1e48c7f17660e1419441f9904a05f45a588550a6221c432385d910d62d8c0fb8869103a2574a61882f10c605f42c486830d020b04251849503f220c4129953d172507e64fe88710c8e21ac41785d90d02128c5b18599082614c4245929303ee21a440e84e50e06125434180e9298608540fc86d712ba05f4185846d092e122432b8b93173e28d40d68ec893fb07dc29885d910d220744ae817d03ee125467c817d265633fa0fcc8710c8e17644358b6303ee07e443448558cbe05f458a453190e2191c2ec886b16c6166420a94c310d220744178829104a05f40fb830b19ea0ea467886d30cb643bc8d186fd17ca1a0c340833b041a14c40748c24904b21c432388250bb205f40fb83a919e21b4c24a89fd10322154ac749fd902e07dc0be8825075233c43698a4b10e2191c2ec86ad14fe333c27fc563102e27f44fd84ff2982423c6478cc508da1994a9a85b7047207a4a5b8b8694ff21846624a4b904a05f466d48e98372093a412c1f7104a23a420989ed90361252474c1f7092a2094259932b0bb205f40fb88710d5a191c2cc87e516c621a442e917b12ba47c48f98ca307922e4a412c8250c7a18cc32785d902fa07dc4388a390c8e23a42cc8b6310ba257424a8d0509664cfc247861b017e50dc29c81a7212923a6412863d0c9e07dc209849509661222412c17d165e1aac0fb8cdd0cde12542ec817d03ee21c4995881b0826191c2cc8b6310ba257468886d31a2e1bf240dc64f0966205623884888bb3176443881f70ba205f467885d907511b2e31e84888bb317640be8b2e8bb307dc43885d10bb605f435686cb1a7a205425991f123e6176240ac87103ee17440be8d330d9705f40fb88710bb61a9c2e686cb0b8619bc5a546cb83ee21c42ed817d16961b2c0df84710c9e122425987ff892a07da3a9c33726211d3632385db0cc20b14629472991d22bd447391d6884f31344d889af23ad07f6438817d03ee217442b885516c61d0c3ff95e5092a07f42e685db17ea29e45d98a77172e349a0fec8710c8e1664a61841303860e14195803b09de05f40fb86af0d5a1a9c9e6836b009e07f4213861f9a422e72213c03b0daa47a423890590aba471421384110b3d146e8d5872487530ea40fb84950cea146c0fb86a7263a32141698c510ab70f8489e451b82fa1ab435384ff0cea4cea27fcb5d19b50ea60be8b06858f13fc2e68427100d067e2e8874c82fb187c0be81f703d60b1c0cf855d0d5a1d4a0bec61f033e146c1d482c70aba1ab4353855b079e157414583d7113e2b3483190ab02fa0c143198baf15a6157c568461f8a360ea4163909d172a187c1ea872915c5187e0cf82c70aba1ab48f48aa08a371ca457b88710c8e1ca428d82c7033e15740fb86d10b121ab4334872d092a21dc43a887316c620743a1919f2b1e154c5f88b030b9a18a423695e51b4e187c5c28a7e8e53067c2ae86ad23d20b1a28dc2c7033e15743568729058e067c2ae86ad0abe47a457b43a9858e067c0fb88710d5a0ea428d855d102a17448808875103a257439448158aba315228dc6ad03ee067c2ae82c70752146c3a983cf0d4e57a40f48c55058e067c2ae81f710e21ab455685290e5347a457c451b8aba07ac1eb91e9154248ac57143a9858e067c2ae81f70d5a0ea428d875303d61ca23a9d1e9159d1ca6623819f058e1574356855b8ab648ac8f48ae28ab70b1c0cf855d0ab62a7a28dc3a9058e067c2ae81f70a362b6c0f5855b15dd0ea6163819f0aba1ab41d48c550a37067c2ae81f70a3621c21d4c19f0e520f3c163855d03ee21c42c486ad0c8e20542e88a4b13da45ec24a855317e211b41d48752902b067c163855d0d5a315228dc5d10da21ab4353851a858f07dc43886a716fe0b1c3238aa707be2e54af48b2903d217445569243104a206cac642c796fe0b1c6538ae8858f21c4323866b16fe0cdc0fb830b04760f5440a83c9058e2a345d2849496ff2b54438864716fe07dc3688aa7220621dc43a8b6310522074a558b29092a467cac78bd315f52dfe9158ae903ee07ac56a4b6f8ba24ca2556c5d1237d146e93d9101084e21d428d881d23b909b613680e104cd279610b94c293bf04ac496d3b30eed219e817857b1f3d1cbe1f7869a833f07dc438819f063b191c36885d1226221dc43a8b6303f32074ac7419f83f21ab418e8bc5063a24b4145887103ee1b440cf872f0c8e21dc5b18875103a563c2e6919f16de07e424a87270d5a219c4ef8aad16ba0fb24efc6ad0d4e27943378bf52aae320c4ef91d693cb2d7464f486783ee1b443978875103a200c438919f16de07e42c486a717d10c760fb86d1092a067c43886470e5e467c43b8875103a24b45948b632b1e173435381ad17da335c4f289e31b620c7443381e916fe0b0411b90ce97db07dc3688495033e21c4323872f233e21dc43a881d16522d8cac78bd38b9a2fd4595492d833e) (ReplayFast.packedGroup 6 0xcb46519391079606246f18e0b04b63542654c62d0b1a18942c786990d2e11a407d822725e2183a653c58f0b260ba416f8202988f379470f83131b290fde61e8c1f0d821aac19683f70d460b9c6538c4716cd329e36086b3183e0fdc16f82e921f20d9c1e7863724ae30f464f86ab187a1b041968ca3982a0f2472143f78c6e495c3558c3d0d820cb42c6862505020fdc1e783df16aa2b2c64fc58d208e0f2c4318de320ca071c98a8cba96ab2eb45b38b5516f6191ca514c3d983e18b43128c3d26fe4d9c34b4c3d983e16342c98ca3183e18b43128c3d0d2d326635986ab0e2d2fe635585cd0fee2fe2646cdf50b663892612cddf0b2e37ea5fccbf90b1a2d025fccc250b9a307c2c78c99191a2fe469f8c9f1c5d328e11482e703c12fe66128c8d0ba2307c35986c10b1a163c2c986ab05d20b7c17381e121f2325c1b383d9197e0cb41e48e1317f1327e351815d272618b4312914908ce1a5264cca710ba229ea64bcbb50ba22ec2612cc25191b17343128c1f0c5a1a5a612c371183e16342c782c1191a0e141738bf9184a325c5d683cb1c85325e64c85d115de325c5d84c99976a32fc64bc3cb0f7129f653985d114f932362e686ab0fed31c6a2b83c08d471acc360858f0b260da441a86a298cf373c6e14c47a1764e4261ed393016f1b0416386370b1a18942c986ab065a4c0427f90eb016e0a1260fcc1f0722163c2c6860918cd307e61e8c71188e32347158d9b183e422c5654c1f8c6e16342c9937f03ca38fc8878311183d32365a58c470d561fdc62d4c8b8b1a163c6464c478b1a163c623807d00f61832623cc8b1116163c2c686090d661aac38b846b192e15140d68c46992f4e4c35f85370a1604d487595ad1a35324618992de98e31b04355832e98cf2d2c3558c668e8f18d43128746987b30f45a586ab2176322c633c7f718cd30f65a58c670d561b0419681250d6618b42c687f70e2e30f4638822d16fe11ac2494c658b2616446324c8f8cc2196c5ff4c8d9876173c61f4c8b8d661b041b486a307be320a642cdef1c32096c6af4c83844e43e2638c58d0b1e020c040860c98d7163c2c8940c98cf344c62dc58f18b531962cf912e98c716342c7956498b7316c2ed85cf1a7d316e2c6858f29a634ea62bc67f1c31315611481e098a7071c5d94c51838e37ba3dcc2f30472071c6ff87b9062d313e1428c4da60202dc8754c498ba2344a623c58f0b1a182435986ab0802311638b846b218d310e0899394987b1acc2c6858f0d5618241138717185f11ac3064c2d88ce1312612c63724ad308e234885497f3310c61d85d1187d2fc631586330d2d2fbe2b3873c97db037c5f4c14b03312f9e233915f0a992f8e233914c97a744c48768c3c97973dac744825b1ef12f2624a8b36978b54cc82d4bc18dca4c725dfc6050c0e022a5d7ceeb0942409a5d2d02f2056126c7774b9f899a47a25cec6e90a992e5e03880750a892e5637784cd16d52e4e3348f18971f173c5774b8980e201d42a44b878cea1bb4aab4b858be2558a5bfc03d27c1014e22e941700a52dbe112820096d70134028852496bb0bc41ba9324955b2c7c2af8b1094ff05243bf4a79868607c253bc10b243d292e028942282bf06440af8192947303d407e92d69403199c30f49fd845e0bb24ccd10121da214a21ec45b08790ea636f83a890e304cc390863508ee56021bcc6e106f1217682783b490af05148934747817212421d9c747076521562c7858d0c1d20961e494968fff0f4c9a5474da27a080a3a0c6430e491ca62e585c50816500230fc3d118de07b471482968bb308cc1d144ff845a07821d4c66521a50cf6113836485931c84a9b42c7826600f401d833083f344dc1d641f785de13fa099c1f903ee04cc5e7849483f3176443881f7059214a409986750752132c36a85890d4e07e44348803103a212c71d82c70aba1d041f08c5683f307dc0fc8494858f1b5438086fd067a0b1a2ecc5d90ffd18761f094388bb30ea467e81f705921b5429488710ba21bf442b874303f30ea46608a03140207e46908c912bca2e221d4c87103ee0b24294849504a604cc35683a9185a2ca489e83dd07c21b22164c1f7092a0b240fb861d05a621c42ec861f0e5204cc61186a70ace2f9c8f28855104a265c4cc8c510e9a34845b5461d90e207dc2ec861f0e5204cc61186a70ace2f9c8f288550e7219643568aef0c3a31246168c448c3b1b4c8de861d230d215656e82d317960b4c65448258da61b5c632472983f207dc24a81f70bb2209409986ad185a1ca2412cc4f05a6320a394cc9905a6316a381cae705a62b4a364cae905a62b5230fc1f7092a176409981f70d5a1a9c837861f185a15945df8be705a62f2230fcbe31782159c1698be71799176609983e10d4e04cc0fb84950e7a166e2b38d2a8a6319c488f43a987522c0227fc23b25e5109e251951d09190ca632b919885932f3c09942538daa10bc3328b6e83fb05ec93141f9a39604ca0bec2d307922dc2099c82502fa07dc43881f922f6094c09982d30e521b5c24a8cdb147228dc6568b83173a1d349158bf28267209443885d903f245ec0fb849504a605f40fe8cdb18d20b2465683d902650b260be8a3714720f2430f41fd904a21c42ec81f922f607dc323849504a605f435681fd0752331467881ad0cbe1b4c8e08ccf09fe))) (q (q (ReplayFast.packedGroup 6 0x174c3d941e38f7238744a583f70b1e164c1b981e31bee081410482b120f641f41138d751c16378c9c88e3f05a236fc4b78d5104b6023c3d742d18b1a025c16885cf1681078e3dc8e1d06160fdc2c68593068636b453e8137010a055c0f18d8a94fb0c2c3dc8e1d0b1a163c2c985910216362c9b381e31c7e02242d9843b1c6d29c606c95491b2d252e026804f14f925264a5861f07ee18b431b86250b1e2ec4990894905aa29c414049498c6e1b045de83c712922f425d8c6370d82329c8f1894992920f024a5c61f0f721b04355832d12962e3e5c787b90d820b1c5da8af4975b36946dc85b31b5d2e3e5c783c915312e3e35587b90d820cb40e186370c4a29cc14286c1058e1aac6264a738b1a163c16082d505ce2ff46008ca90c8e323c539494b87ee163c83e862d0c6e16342c980730096252c0f082d505712dee8598dc494e753e4a6147bf8b1e187c5ff87b907ee1b0435587bf1c3a29cc5bd832f1a1229dc53e4b7b8b1e2ec42c68d370b2607947098c3e94e7163c1fb862d0c6e189416a8281050a29c683e95d68f7f163c36091e315de29c453987b90c6e189435583c9078e2ec461f82d5189d187e2c7859307ee0a2c1048e070c3e07b42c78a7107ee0a2c5fb8bb48c3f187c2c7859307ee0a2c10487bf1c0d29f66d683431bed187e3dc83a507ee0a2c5a886ab0d661ee453e87150e2e11ac5bd823b074a163c360858d0582431c17384ab065a2e3c3338ca70c3d2e3e2c6858f1a6e2ec44ec8c3e94fb0a2c1fb858f14fa163c2c983f7051608247034b7b8b1e164c1fb828b0412381c35986ab0f72173438a828b07ee163c53ec2d31805260e1e887bf95de07b45e847b98f7e39d41fb8c730f7e18b431b858d0c4a163c5bd87b913061a5c60c8d3d18fe0e640f693751bbe0a0461a49838f722dec1b883f70c6e1b042c782c107de411453e89831a7a31fc65e86e10cce0f44a4f4983845e2eb40b483f707461b0431b83ef208a0b0431287bf06e218b42c6869505ce0bac03684672292299c4908c15130529f61178bad02d21efc31686c10b1a18942c786ab0732571c60c869505d6119c8a48a7d14cd1ee65bd8bad02d21efc31686c10c4a1aac5c7822f0f720e64ae38c190d2a369c17584671296022a3dcc6c10c6e0fbc822822f05822eb40b4837107ee16341d18c5b1a72300465e8c4105aa0f1c3dc8bb298b718945d687bf0c5a1a546d382eb00da119c4a5906c971f2dec31287bf0c5a18dc2c685930d2e3064600839f073231c40f18c41197a0a041e38c351bc52dee31283f718e618b431b858d0b2619f462d839f0732078c6458b8f195231c45bd82b705020f3c64f8c6296f70b545bd4b8f98b60e6464585930b1a0e7c0f186370d82163c65583ef208a390c1e38b8f197532ae31b86250502318c65583cb1c15320e7038c831c9132ae1628c62995316342c78bff1802173c5fe4bad8f7e1acc3558713175a32a2601cd3f190207b46014c718d82478a5d6c5930b1a1efc312862d0d2e0ba417381e10d8218dc1f790450d561a54359871307ee37bc73a8bad1c86097c6af8c71194e0e5c20f8a169953306473a4ca39b1a366a64bcc971ba1306662d858d0b1e2d2460c8d3c992f37142d98dd898a7314c73a4c738b1e164c9b44c71a27634ea635ce4b0b2e37a2629ce070b66396a5fbc9b114e607b44a54a179cea39342cb8dee903f319c6ec47bf903e1efc1cc93670b1a163c50b91a51cd218dc312828117ee2dea61acd3918a631025fbc07d176b18dc3608c70903f285c3df858d0b1e4694234881f0e22288e1fa8586942f1efc3888625176a285c1d082eb25e1285e35986bf0b1e01340288a730a42285c8998a22976b1efc30287110b1e0fdc2c98233040a31ac5da8bf707ee163c02689b114e6252c9b681ed144638046d284f51bf92fde3df83a1103e18b4312869909764bc25dac81f0c5a18943df8699097618dc73383a125e1207e5da862d17ee18dc2c783f70b2608cc10282b718e6163469687bf0b9a0dc4360839905aa30d48228ba705e2329c40f4bf78f7e163c1fb8593046608145da839926ce2fda641c28d1c312fde1fb86c10b1a163c6998d2d17ee31cc61a81ed1bf2377c1e881c7196e47bc5d34bb58f7e17341b883f70c6e1634312839907de4d9c1408d2d18e630d45d382f10796207a5bdcca71c8505f65da817d16f51efe2c7858d0c1208cc61183f70c1e11ac1b8862d0c6e1b0431294cf0d32446416083f507de41142c38b37174e34cc65b8bf718e61b4c17a82390cce07b41e887be93b330a4af593149307260c3dc89d8987b114c2564bf988d62fe260fc23318452fe61188854975b16342c78c97175912ae2c6859318a90fde1fb8bf90466307c33e862d0c6e1634312858f07220e143078c23187a4dd4041845f08d6379c6519257194e378c71c8e3d1c6e012488c869919060fd46fb8dcb041a12ac24d80d31ae92fe61fb8bf90c6e32a41c28e3f24ae329a654c3f7183e18dc312838505ce4dd41404ca7982a35ba651c6370c4a433260ac3cb0792305261ec58d0b1e08cc232860e929325244a594568a37146c37f4b55844e080a1fbcc1f07ee2d5435986c1194e0fcc1b34b5587ee4e4c60f86b30d8206945aa8ca906cd2d561fb8c3d0c6e1b042c686250d560f3c1ef83d9065a0a045aa86ab0d82) (ReplayFast.packedGroup 6 0x8a46b54c7f976a16342c78b7118e6360401e8a550b2e35aa631c2bb1bb530266af80e101ae038c15d8bb5082618d4312858f1812318c63e857b087a15d46d08d691b8e37446eb8c0316e213e464b8491199531f60718e6498c7399435986bf0aea31c42924c099abe038c35986bf181214846388e649813357c07080d705762ed46048c6318fa13942c78dd51af638442bc8c0316e213c49408cca98fb2ed42098c798c6a18942484c639abe038c72f8c4589ca2ed2621c45b26d930262c7859108811fb6025803b176a104c35986350d7e15e49d08c6508ce311215dc065176a037c06c82bb18c6355c6a08c0316e235746a58c711aaa100c2d98c431a8a46346a38107181231e421987ed26e131e66388d5509de13e427a8d5b1ab215d423381630a89302663180df188635140328d5701b2350415d8b711a96300c6ae8c711aaa16cc63c8bb50806012c06a86c10b1e1aac6a18c7d09ea3564233914b0f62353c19886a31a920c4c1a18c0898fb504c4274c4381be318c15d8d571806357406c8d4116e2352c6388d550b6631e40258c4318f931e65da858d0b1e00f463c8a5498fb318c06f82bb01b235045b88d4b1aae300c6ae8c711aaa16cc31b86c10b1e351c6a883c115de0eac6a982a921ad31e62cb8d4898c703646318d8298e7013c3df914b0d4531ae5da841318d616cc6124c718b1e1644a284c63813244ac15d4c0388d2300a5ffc40308611e663cc812a85772ffc94982ba98b7111c96e4c57888e1d3a628c44b0e9d313e1548e14976b39349678bb4989b16342c98df3247a38324c1c0ef13053116290856c98033114600936e989308cc87b4c478c5a18dc2c78593044a080c1029093069e03f48ea4c158b1a163c2ed85d514ad2ece0268bb2976b39342c685912816393460a8bb497ff039406f8d4c976b2ffc0cb85871769311602480471bf9310624d86b8987f39ac9cb8e56936337d44d88e1e98770c2c85d4bff97fe376a61ac23321412ffe72692cf1c9a2ffc61a81ad176b189431686951f662ed473a4c35982a3932611c04b22913066731849b1cad305e0a18c16971b2e341e48c94982b118496d4c1189f21dfa606c6b30b1a163c35584b30af618248d28716980716342c78c0298171124a374c038d26431a600c35318e52ffe2c6859128152d6e60683c916b52ff673a8c571cc9264e1a1899293972ff4730849b1ca913c64e58bff09e213cc6d74bff9ca613e46d94bfd893a128472847618ec202ba50ec76f14392fde35986bf17a301340288520978f18d43128bc6976b2ed459b4bc7831212446684bbd809648ba5dac58d0b1e4dca5d9c10b21d52ec608593b8887b163c2c8843c971f12542994b7184460a9487c4a73812203840574983855246b23d7c1030f5d25fe2ba854492df035c719494b81ce066a3dcc04704261d2a3d8c6c10d560cbc9bf47af8296048230fc25f24ed18560a882cf81ca1ec416742bb81b203946b842b1872231ca104c5d10b9e2d220f1c6c1066e0ac40f1820923c61634608858f15de18946d391211825082619b87bf18e6163484d804f057608246f743f7a2ba0d2a1e1c37516f108262c68208857718b431b86c107b60f0c3d782ba83c70cdc63981e31c39082654281c715d9078e31b83cf0d82411419b82b118e61acc3558ab706ea1c5457940b78b1a078c4a5897f168202dc1e787b907ee2b2c57a86150412260c54c81c70c3e25ba4c1c3f703c60f3c05b894b12fe2bd430a82090c6e189416a828092ff078c1e786370d8241122e9c04b009e0afa104c62d0c6e163c83e937f056d02de5b8858f0b260fdc104863703c60f3c855894b016e0cfc1a08da5009a174c5c78df68ba7252c0f183d115e902de5d881c30c6e078c1e790ab0b1e164c1fb8b7104121ee44a58df5130602dc53984aa816f2dc42c7863703c60f3c855894b0b260fdc10487b91bea260c3168625016e174c4bf40b78b1e0fdc5b8859304121ee46fa8bf7016d2ec63dc86c10d560cb25b8c1e3079e1ee41fb862d0c6e1b042c786ab16e20adc83e832c96e31ee416f89490c3e344a53ec68321ce1d024d8c3471b5525fe715833f1c0925be6f08deb067e0ac46ef494b92de0fdc0f183cf0b1e164c4a5820919062f1a4a5c7b903c60f3c1fb86b30c5a18dc31286ab056e0ac438a86971295078e0f1897f16e21acc35587b90e2a1c5c23583f71362163463c86370d8218942c7840102ce2dec53e860c96f718b4312869901f64bc25b8c97f07ee16340f18c790f7218b431b86c10c4a1aac4a586970d32308c53ec22d05020cb45b88c51181525fe0f1896f87ee26bc4d887b90d661b042c685930d5625bc38a8717129208c430282e705d6022c0f08163065a4e44605496f87ee1aac2c687b90d82164c721894b05ce0ba45b881e107960cb4605494b87ee163c63e858d18f2312464049498d6616342c786ab188a1c523dfc58f0b26088c10247b396f637223d7cc470076164c2c880a1021a00b230fc7b90d66189435585cd1b4e1c5460c45d38d2e32a2158c58f0b26089c10241e38c3e1efc4a48e350f720fdc36086ab056236b40f18a77065d0b4606c95490191078e0f18aca8563078c3dc8e1d07ee1b042c6858f0b261aac0228343028e37dc1028209056241ec83e820b044e35d4705832d1c7e036c4bf8c3b1916)) (q (ReplayFast.packedGroup 6 0x21a41e282350da200fc18c833ba3c6261218cc7b706ea0bc4992831909d23882166c4d910d220741e282350da2173437e852909b221a440e8235078a1b442e686fd0a4e1bfc431903d10d620bc19d8a071426192c03c8015059a0dd44c289a51322091c1ed85eb0de626ac32e95f3262615749bc84d0859b2264017c4d910d22074435882f140e284c32583c5046a1b4401e803f061604cc9158a0f25a216b432686530b9a1bfc37e89b302aa00bc0f58883135614bc32e82cd0d05283e4d082d313891366509864b007a00fc527433f82f6259a19dca071426192c1e282350da200ec01e858b067e21dc43a8873105220743a190470e4a0f2451b8a0f10a61bfc37e83710656253419d84d8867f284c325803d007e0cfc527d0470e4a0f2451b8a4f24564b4432989b2949f284c8238898946f25b491589c4867f0f1411a9101079e01dc03d8a0700f201f42d8907914261b44434833f0baa283c52c89a10ce60b7c16982b7048e271219fc869103a21ac41483c5046a440450386d10dfe214c19f889e941f162c01e803f0b9a17542d585ad0c9a04cc4d5897707962d72503c3c500f201dc03d807d07d628cc431903d226201ec03c807700fa0fac11a83c51466218c81e8b93141e281cac58a0a940f08d41e2807b00f201dc03e83eb1466218c81e8b93140d28ce509864b24ba2dc44eb4a0f80f601e403b807d07d60f1411a95f31726283a509cbbd111d274632e8643268108d611a8bbd123108d61e2807900ee01ec03e8a3714260fac4d686dd046a27448898a32946f0f2c1e4897924562742509c64b146e26b45198a1307960f244bc959313a1284e1e286dd268219a45094a378c960f1401c803f07be28dc392886b10c62d8c417903d226229b495f81ff0dea1734af4897918522974ac58b490cba44d4340862b0c7a128c24689f4946f0f2c5b8897893af411c39283c9129d26062ea8a548a370c54189851a918b162442548b39ece0c547bd43c5878a41d44598981078a23146218a65146e293c4eb81ad2ae1275e0e383cb02da05ec4eb82f3047231748bf4c43918a094400a803f2ada194c4fd48df8d8e47da462cbbd123d22ce7d783c580f601e403b807d118a237c45983eb13ae0f1401d8039032a310c03c803f00fa139c2758ffb1ff215dc2a64c4380f200ec01c803f00fa3c7479084e513f63c7c24585750a990f165b88bbd13020f1448f4c258dde4a2a46fc8c511be216403c807d092a44b42a488a505a600ec01f89910a52308e80f84eb1e592eb621790c2918b217c46249af932e259c1ba8a32918b49744d78a7b245626041ba807b00f20e8c01d8039007e01f478b8195035a153245cc1ad032922ce4d78a7b05a6275a3b0c08f01ae1d8471947ed887614923cfcc29078a1e7a1f5c7ed011615741f58bad27ba22cc462855f11724cac4564c098dee04cc17b82c8977b0b54a8d4bad8fda22fc0454b7182660bdcae347ed8aba0fac3f693dc9363013c025863d0c620afa3f6c7ed103f22ec2af88b48fdb0144026855d0dee149426688c28fd750ac24d95528e3303bcaef41f58b7a07d48e846a381ba509221ec5db0cba191c368911b10ee526c8a38b63266104761f08bee80c30aec5da843d00c236840c484eb1b0d018621e8061057606246ed4061887a0aec5da8061030a13ac6c440618f6610f401c82bb00c203545da84130d7e1b042c68593023a1a8c38c8d891ad2040406e80db1ba6371c233923d180631cc6e1881f1b8a372c18a8121253e4e8a38cc6bf0d8204743d9843d0072035431a85590fd6036c38c857b08ce1fb46018c73176a104c2c78d1519a21d1c8758051194613ac5da47ed976a13ac6c747eb976a1a8c2758d628f672ed462284eb1b311c6635f86350ab22ed4209862509122bea351c0390b2616445de443d9abe0384604843d188a384221ecc231812309421e8d5f01ae0aec06a8bb5082616342c78c030d461c6419b87bf07ea36846b48dd51bb2371464b8dd1068e13d46e68d0d0552319c8d6937b03151c663518d5f01ae0aec38c8b7107ea35a238cc6a31846300c6048c25087a0aec030806500c62ed438c83f51baa371464b8dd1080613d421994150fd600349d747198d460aec1fa8da08d47308c6018c09184a10f46af80d705760354359858f0d561a8c38c87bf0f66310c3f68db31b7236ac5d689b098871acc3558719188637223f6c6a30f7e1acc60186ab0e32309421e87ed1c5e16342c78c7718f6317c6358c3e9887163c6ea8dd9192e26c637d8c7a8fdb1ec435187bf0d66300c3558719184a10f42c78e2f18f6317c94084f509e21fb46bb47b38d461efc3d989b11b760d0c70349b18d461efc1f989b0984b1acc35f8c430a41308e63e8d5e9813357c0718e651812357c07080d701aa119c6318167184635c402584c52832309400880ce984b18b43128bbf0d2d308e6318c091abe035c06a8c7107ea309460186a30f7e2eb463a8c231b0235dc2d98d6c98eb1efc360858d007a00ec1638c7518d632346c5896c98eb1b04163803b007a38148458e2b06862532612cc0308ce1b042c6858f18fe0fd43518c75184600f401d8a55058e26944b9908b176a104c2cb8c251c460d0c6d14c238096059c2338b7518464b0a63ac6a3176a16342c78d651b0235b46b98343134e31d44d2859716ea) (q (ReplayFast.packedGroup 6 0x138e108834307024fb409844db8c8a08dc1628266865b04cc19643d396722b5c1e98aea89b300d493342fd82660bf419944d1829204b21f5c01120e24782161c0110116452c1188714856f004407e939d22961c5203ec677289253b49b294e480f719342fd947680ef0da441a836a807f0044026862e807b0d049be403b804a11cc630903f092100e6327866f096200be2f98694802f1cec00ac6230c660a1a008c011005e1d12008cfaf0021004e2688ef08023223c44c8017007600f416183eb227a004c00a8077002224ac49e8643007225143698f2f0a363ee200ac03d007e16b4a5285aa8023004c00a807b002e223c1f5913d040613440084013911e0fac89e8013002a00fc03d807d0c1a184415b94ad0c4655b2268d015052a3f3a03bc88f07d644f4161801309a201dc01c8a6d0b9e297201cc3eb0072223a03bc9ef0b9e27aa008c017002201dc0668899007600f47698eb5062a3b7a1f5c88f07ba2294161864311060fac0af889887d7223c1f0889e807300e401f94ad069f188c41b42b7807a00fc03d807d056e195430885aa8587004c46b41e38c86057e1e894a280f30f3ca56406da2d617c43759177069e1c52009c013113201b43278623007200f442881e300f2057c26d83cb11ea4d7448f41e382be576c4fd407980da193c4c482f100f6005c00a820122d601b4311803f0c7200e401e88510cfa057c03c891f11d6078c486935d03da0b0c7d185971f7d01e603d8017002a08040368623007e18e40af807900ee00e401e807d09b2299c1f5893b26ba07b44e28e8d1f46096c32444d9807a459a009c039007a21440af801700f2004c00a807b112a29ec4bc89192bb60f2c10083a3135a0bc426c8a5d038e04dc79d44d9802e251401d803d007e193426c85ab14da173437081ed194a3efc2718f0e915b071c79d4895805e1252447c15f11cd21be1ba8fe490db1bc41f0873a8e8b1254524464984762802268c4d1130113f60f683a889a3176c2e88a68878b3ea4749825f1fa90cfe18783111e190b36179929082bf057c16684d10c860cfc1e28b7109fa192447a44fd90de195c01c803d007e4662213c3c70e890f1600b82cd078a2dc449143c5802e134449480bb10d620bc437833f11d6195c321865d007200f401f951b0582109c342433f802e2254166886f09a2190c32e803d007e1f341628b71129e275c436886b138a20bc32994cb0b550b36268815f078a0b343e682c5067e2612166c3c502be005c49482cd12490f164378017007e0f1447594bb12710f160af886f09a2190c01e803f078a261447883d52946195c4a692d10266571c7d789a105de13f44d643c589a2197401c803d07ae0cfc8a082c104fe23d40f584db12310cfe43784d10c86197401c803f220621dc41794d90d09057e00b889509a219f4437888f115a0b1403b801700f60bb401d803f02be3c4c2758fd282bf21bc44783c5115a00e400983cb067e057a456c02f1211223e01c803d04824d7a437c86f007600e44f1817b0325220e00b889490df005c44a886f1366134432183d5294626244aa81eb1f5e27d2437c4d10c8626cc1ea94a316e22552324c9710e8914be3378b8489f70f2443744d1807a00fc46b84fb0c7201b43278faf13d613448ed895489b3193426c44fb807e22b445f881b179113761ea925089b700ec01e8e7112e1136601e803f17311346327865111ed0fae01f863922d629521e2c1331f49005e00b88be867717345d5402f807600e445c4017915a00fc01c848b0676139c275802f0cfa01dc008801700fa13149958ea3203e10e4067857520363b9481084a1253100be5de911311ae0b7c4478039007a00bc7458fa904ba3ec219dd113177a0cec447802f805e3ebc32589d710c6229481e83c5005e3ebc03c807700f601f4166889f11320fac0e39131119a5124468433b807a00ec78643198266477a166c6dd09f50b1e32e8682856f00f401f88de846b0f6c1fe41e3922a45ac488402f805e0f1411a807900ee01ec03e81e307d628cc18e8863207a2e4c15b85cd257e282a15bc3c5046a078c3688a3310d220744358b63005e284cadb954083c700bc50983c5046a078c15b89852bca21ac4348b63103a2624163910b13550b1e01f89ed132d0ade0f1802f142608d4123922b129a411c4358b631312192461489a50bb6163c33b89ab19ba265a0f1c02f0b12284c1e282350da20b3444c81e3046a0f140f5802f14261b4401d803d24560cac1b882b7139a19749838259230d0ade1e2823503d626fc4d98039007e11c49cf41e3807600f418c8371065608d41e286d1005e16248bd886906320b1c4358b6317ca284c16681eb04a2253c4bb89af048e19cc1ed82df056e078c66e8954858f08d41b8802f078a1b445098589059a07ac17782c723c6253a18cc235005e0f148bd8869103a1b445098589059a16548d1870129c60c6442582ef06760b1c366897312c6289c4b3433b80f201ec1d181332b8d0c6601d803f09ba136c79342cda08e0f2c1ba82f12b5100be50983c5046a1b4403c803f00f6281c26c8869103a00bc1d182cd134225b41ba83cb06321c02166ca07078a08d416681eb113d0b36017803d007e0b342d686af11321364434881d140e0f1411a86d109a21c041ba833a89a3284c1e58a0700f601e401783a309b2) (ReplayFast.packedGroup 6 0x19540ee9506910b0b14a78482181fa179c8d984c490370304a8e91e090330d0c9d446fb806200dc7508e950df63a7a40bc969078e27020d2c1a9034a2d723fec5fb0d29167601a80370c8e16723fccfb91f6a16cc7d347398dca1c5a36cc0f709811ac67428eaf09ea3aa22dac46109811486517857e8a031b9438944ed90c243b4874434581ea0bb211ac8dd046a0d1428088e5119e00dc5da871f0dca232c36387f70e261c54293853f0a6e0e6421f8639116e1b7c2c580370066132c27687f9104614844c582f112b51486019842f1e51140628088cb11ca180436388cf006e2ed4290843f0b6a159445e45b58dca41d438f86010d8e48c439c83e107ba18cc2da8711112619f435881ad1206160c07e946524021302358c037176a00d401986390d621b642178f0b0b463c9236cc98b12b6078c4db46b1931e25840f189ba8c73043ca7045b5a4621b9438b83f10b011486372871f0b6914062808521119617ec46a45b58a6e04742b395b10d62383a290c8cb0dca1b1c38987150a820e7c46a86390c9a19c447386948a03298c4468a750a0227e21a2c3451161140636385fb120252444d58541177d0d1611a88cb119e2374290842f0abe43a41a286c70cc61b6443b88290b6a17343fb888110ea200c26590c32286149c4c391b313110d1646788dd0a4210bc36c90e910ea157c5e98803099655ec1a28500876b0f5c1da4521916e14dc3fe852111091ff629b86e91cba1b1c38b87130b9a235430083a1073e198c04589cd0ffa440489883cf0aba4d6c2c247fd8c8621dc41786810946161a11ac8dd006e00cc3238bbd10421ff411a88ab102e149c29b84ed099622da40bc647177a206440b91c30b2a233c40d888913121c6c863860d044e08b44ca8941126e4cac4998cb9125d265638d85cd0f9e27544d489952656263c65c898a93ab00c401a80330dd6491c38b86af06d642ec73f8f051e0e38541478eb291131654467807310fa222430694a10e360e44440481b8966161c0d881af13d6007c4428421103526261d0839f139a28cc2c3491d8e221002429c399120508d645588cf046a173c26188d4846b130c83a8647177a1f944208819207a18ec11a888914ea44c42ae885305b60b74477898890a740f488083cf10a60ff41fc84af139908d683a865b0d021a0c25182c110a6483c0d6891d046a0f244ea4853902e40f4880885322620f3c0f4855d07fa0fe415a857d03620e7c02588ee8c77191c8bd863b17792efe1d0871a977b00d401b859c976715745cf4bab820e05ba5ccc343238d2e569c483150f222e2e3b588cc970b0c4496f40118022311a5c1c01117652df60088be296eb00446324b7180222f9a5aec011177d21c60088870949700445254b5380222f12423c011108d2a4e00890b48d3b004434e4a8b80222e0a26fc01109bd29ee0088b7c94e700445c543bf80220efa536c011186529a6008953294cf0044a5f4a65802255f252ec0112b092966008958294ab0044aa14a4f8022537a524c01120a528de00894e8946700448384a2780225302509c01122bd283e00890909417004489f42438022090a503c01128c12806008945893f700448a549f5802240da4f7c01123ad167e008859e93db00449ce49eb80224d324f1c0112071275e0089160939b00448d349c9802245d24e2c011229d26fe00890a2936700444e448ef802223ba4d7c01116e905960088164935b004468149ab802245224d2c0112075268600890f4932f00448784991802242124c4c01120e500b6008802c8117004404543b583da0ed212dce9d04b63ec24c2c71f2a210ed61d490ed0769260633c867504051d3642c874c92f30044233913892ef051c09549738112120c9e181d90849229602488a492e3037ca4c496d8092302a218c0490861133e96784ce8d47010c351411d8dde04723cfc2390f3d259e2348c0c8e5318c4394437987a20de2466c1431199258e081938a92ab11145ff494f85f20cb238cc2a50e3125361069426928b15a4612493d8dde2fba30ec6f10c3924ee32e8be0871304cc1c44939826647fa495c13323d924a60999454924b04cc9d6492382664c02199c13306651b3609986cc923f15a45ca491982664ab248ac6a90d561ab4353809e922304cc9a2490d826646ba352c64f0d4924263188b5291ef196c86d48f58dea5332197c133065d23c631495d091d71934a4748e789724ada46fc4052811235e008846b04622dd2468d549279123360808120917f4e9c952433582660cd245cc353235122960738c56913f1bccaab452180a20134266852091331bdc45045218dd2148244aca93151210bc545435986b21b12198c1330661223e28592088ad7455c5c7415b82b64e9c9538137027a145c97340398c9e14bc8b5858f0ad645949a38039053a42649ab45f58bea430212ec25d14e5220e008906c8147415406980cf098a12fc051867328b51fa600890228ecb13e49fa443188961362005c7650fd2032c005843090a30534189837c906f06d49d185d103e120d60b1812702664b542318549280a1c24a148409013d133e0b184630a9a151438787090e22507c04f92d5099e50a23a2c0df01ce3aaa317c083010218422f9c36524920da22d6c55f162d02ce12f80b28b2f113422a90188a3720743de86d706ea52741a485cd1785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab482c856c9b3336346cc856c9b37148c0b194e10a8a04cc23587149b334164245959509a6118c8fa4ccf999e3f8a142c6570509365e0a281511e85333e7dd85b31fb533166678cc4937726ec988828280133f747e48fed1e9a3bac06d8147001136564ce85229b1f09dcaa64d8d933a2bf26c5c39906590806100913c9b13041c04b8d5d033135fe1c883e10be535ee1e48aee9aef1c54087809e9aeb0ff41fd80f513f535ce8018fdd204e3edc6b8c259112935be1f182ec9adb0aa483442c381ea0b0a2f9c8590be535a66b48f149ad715dc9624d699e5e19fc7954d658436449a6b1cf1509d63f626aed12902e130be33e858f0b1a30bc5fe4d5ba1063de26a7c1471a9d356604d80c29aaf4b3c6a9447389160094239943e98e32dd42a88c709aab043c19081e10d8a00ac26b420187c208026a9c6250c6a122234ec32f0d3a0caa6a8ca07065d31660858c589a9f0d0c0044c7182f2153c63886c4998301146604d398b2e34e48934d4d88c6101a042c0890109352e041807f0a9135262358611010b02142a44cb582ba32d2100d1cf100e549421c802b040126060db89809a8f3e2c7014d45985a12326a1c4a5161935060b483a28a8f05442a342d78446343416b89a89a7f189431b828684f709cc13d863e9a7b189431b828499b7188c9254c8f8bb61754673432599b6323a184c45d087d09f69ed8325030106ee0dd830912b509d613e82749a770f1c5424b79878e2de269cc4510896405a69bd3a5031d22ce4598efb1dfa0c3c77f4d338c864cd43a04d3182a24daa691c0231a4534b68128445203933060248cc0991f323c77981471df92fae23c8b3b804a543a56dcbeb167e175459d479f8a0e172a2e7cab515b62b345418ad90b9e1e7a695cf0109d63e321a0c34127512fae2ed8bea9a4f093c691c02703011b2e31586ca8be71bc42f9483b830e20ea3c5c0e7008a0514a12878a808701140214d2181ce55ba2cbc0e703361e1c3c486bb114a165a68ac03701ce3452667c0e5199d346e0398a68998b3314667483b916620ea66dc14b19b5324e0a28c93033133160748cc49a33501c68bc02b087106ee0dd81e50b261b1268ac44d224d34460bb802c8087011c0218eba9a1b013c111808a916722cc18883131ed120ee41d8efd061e3bea684cfdb1a0b13bc8e84d0381c6035c7754cb1843e32c2680c0e301ce3a2267fc62d0e7533660738cd8991f05340a581431e6532366478c8c99fb3aac9e08eea980f012c6034cfb864a030a67cc76b0eb650aa1bfc34306fd33d667a90310896409a67ac455088e40b2678c229045e0caa438c6eb10e1338e0a2892e99b705440a28ef481d7012c075808a99b303647754ccf9eee3b1476c4cb988c232e2665c1a70356022a53ec64314f932e607b8cb8994710040b38ca2998b036c7654cc180863af265fc101025d32f622b9028997755240654cb9864a50b2628c04918a132d6089813a9963115c9c244c781ee131a655c515027d32a6363905c8a971174286815d0a9532960b393f8994706a40454359a17604cc1ac4c9f82660c843624c9584ee5422648cfbd041e3f42647c213043e3db2646cf7304223e022e4c1b721610d461a885c899170c441e64c83a576030a63fc63f0aa202a263ec15d149531ee10f956898ef116c2e14c75854a31ce111820094bb0bfc52e4009851e00221acc50506b1138e0a384e298e310445034c6b9db6126c7ed4c67974a127424c8ee898cb3adc24d8f2898c7085c10d8fa8878b13ac7a4425b878a461412d4c5f8aba579a62ec5cd100d21364268aee98af19946bf499787320fea04cc04b251a02644cb841100592ef607a89fc935b2ef425c84bb135a220c17483fe988f04cc2c786f5262d31164cb90e2984f163432a863e89f708e427d4bb78c7a18cc2b28bb696fb012c5be49cd88c61c243878c27139a1b12404c10708a612544044c43843e00cc0a692c08fbb03dc23093fa895311343ee84a8986703f43498469098130960db82a7009e11942d1909b198e265c9ea4c0d82024dc2605c5e70a7227b2523c1670a8921260428a46900310bc4248801218527665608aeb151e27645984c0781de022a5ffc5a326352fbe026804f06c92f9e0278227011506ee0dd81e497c708e48624bdf8cc2197c32d8bde97c333ec1c14bd38106022417645d38c56188c2e94bc58b9e276252fca5f16712f0e2229420977f02240428544855f0abc82a863e89ff13fc19649eb878e2aaa34ec2fb03c106c60d881af13d62d7429f857b0d3927ae0d881af13d62d7425c934e977b12ec25c88830e361a4c1ff487182660e2c38a447588ea21c253ac6672b81298e1ba86d70e010afe33b824707ca07fc93093d301420afa007c00f03e127e6aab8a6e918b0bcc46249e582a6449a4eac465139b102421049bb847a301a4dbc103192126a63cc832d05f608024cac1012715263e241841c931700c4070874e9313052422484f5171d20260a48533101213424c3c10702e1211e0bd884692c3013c0db8a2692b7163436386c49283087c4f249378caa51da3ccc2f7065900261078e470ec6032400380090f3124ce0b193f8925f035caa4896e91cf0f5493448e584520cb245ece7710e522de37385ed11631b1c38a48ab82aa4ed2449c2212aa1223604e80c2911352d412082f92476) (ReplayFast.packedGroup 6 0x2a40f182bd094e19f420686ca857b02a48f2867d057a119c0f185a503ca103424184a30dca4624311918b17be48c41e780f50582217c0b683dd07c20fbc06082ed28ca33c438a8ca9179e173c5538a8d0c8a1a1441f883d209a1e945f1884c857b02a415e84a70b0607948c581e301ea19f45df80c105d90af605484a70b062bf20f1c0a903ca078c25382bd0cfa222461b8c2c911302a4365c5830a45078e36580a903ca03dc23392312316129c1ee83e108020e640f1888290bf129c0c746cb894e02a48c48583080205a42a2846329ee2bf2253c47303ca02a433e9189094e188c31886cb035a329424446cb83ca02a48c481ad030a18c42ab8cd089ff319c5d78ba489af074c2d744a788ce15ec96542fd81ba03a476d400985fa002215ec2bd01ee160a23cc3dd21a907960ca81e508e706b4291440d88ce32221e2c0e101c63f721cdc21704223e9a19ec4d71f8d079633e80a923120794190819483c722a4450889703c6226a192d4f3256622c2190c6310c460c848338ca51a890c862bd92c685af0b94170827c84e70fcc0ca41e5832a079423581ad148d079605491890c6248c437283f10e2a1ab40d6855319a106ee0a581511e3502a620681bb030e02a40dd816303ca1524a3e84a683cb02a420681bb021a058c09381e512661514102c4670915079637285650aea14fc24584731aae1eb449581808153365420681bb030e07942c9858f037610340868163024e1b94054858d0d820b5c1cd820525aa1c448bc92cf04e50b5e09984ff0e2907960dd840d0e3e1b944ce8324815306ec33e80a91a7e34f49bd89488153103419081bb021a058c093867d07321c7c37283250a7e159439b810d02c6049c0998715067a02a42fc8b3b0caa1b149f281e504fe0b5c2e590c6867b1b940998715067a2224987894e864b04346cd8a510bf2027a190c1bb081a04340b181270306265a17ecf4d1f920d0c7f64273942e314c67341e5864208b495741bb864a4a4c33e81bb03ca11ac6b58325010a352ca028d49227a1b2c33e81e5037635243768675227a021492a85230aca352c206832501361c7c6ac82fd04e6309c23c872917d600ac1f390b085fb0794a0281bb08d635ac20041e5864a06ec206867d03ca15942bb895b16b62e240428d4b078a35bc17683fb1aea216442f8d4108c65784691923503c20bf21e2c40d16b606ec0f285750aee4f3c6ad8cc51ad200cc0a5819b09d61e143b383fd0e6a1cdc5cb8807239a47440b483c51ffa26547f44b9783361e24002830919ea1d3c620821d059622548164b5b92b60304192495b933a0792365c0c11ade1002253c46309150816102885904050c965cb81e58a4606ee20693cf0e3e1b940dd85650aee15d429f8541185e026c9498d29167606049f2802701fe046c08c8cc112b653cc3658325124634d46ab80bf2a024bb413e81e504163c24253883b99ea36ba253cf09064a33047c88f03107634ac090876b0e9e129c06e8b5b1d9134d638f86e50a7e150404d81810d96006c20089bf146d1b2e00d87110e1e1b2a694cc2f037615dc33e8fab1a5234d4a808bbd07ba0ff269ac99d037534a60dd857707ba0fea617c1bb172f15dc0ca4925976a449c68a84451ca106ee0dd867d20ce30b2445ce8506863a4239dc0d901be39f226bc3431e9506ee33e81bb08d61c445df9067148e135c83a8d2889af06ec206871f0cfa11ac2a2888b148e1cec38884d70e6e15b4200855104f51cee0dd846b148e06522fcc54f21e5135e38883fa867b1b94385871f25623eac1db83e725da52e426b4201a27a0cf42f941bb95fa1cec1f083dd20ce2efc83a89251c2a17e420693cf0cfa15b42a791f302ea35bc5df907504020c24660820720ce2e5c372871f1ab63314200870f0732220c0dd84631ae63c246b4814b185e358c107917c8e772e5c49285f90dca1cec57e94f708c635d2617cd43224d24962fc81948d974ac41618bfc8bf310340c28afd194a122a206cd8d185e15942bb85751b42058c69a87350e6e1034a0181630e3e19f40428d4b00ae47342a48d5708c6122c0608d6f0d961b3456d86391aaa17e2365c6530b5648d40ef802729c117e67f1900b1f7235c4816440d881a4a4c0c8440d8d96355c29f8163170e10342fc88ef017e0642206c71f100e10e4014840d024e04cc6bb46cb8cfa0c246d586cb0462064407a80c11add1b2e16093cd0df208d438f8d570a7e058c33e8da3032203d40608d0d1b4a35bc38a820b0d5e04cc492836b0d960f042e78db11b5934b62cb91271a7234b26d8ccc119ea365c6d7ccd9224d36b67c18f3906863dd26d5c71f1aae064405f84011b4b1c3ca0f809f0c72135c1cd801f11dd368e363865328ee043c96a87149a6b30bc6d081630aea15dc6c68da31a6a4a4ca3f848a9a6b19f489e8d49279a058c1fe80851a961524231848b29ee1cec35391b315b60304176828b1de23d947d08d351ea5368e2ba85770cfa52b433c92c701820ff45de83fa9b4330bc2bb818e98833b6c7ee8c411fb52f165468abf15d22c9c5e28b289b33225c46981ed114130be33e9067185a148c3729067177e2e5c6c6871f0cfa41d46cc80c105da30bc6d0870f0732220c31c8463031e0fc4a7b873a9b4319f4291907520ce2efc6cc8d8d01820bb43728401177e2e5c29182890e2a)) (q (ReplayFast.packedGroup 6 0xeb23fec64d0ff92fce6568bf318d12fee32f85d517f5123e259864f091d28e651c92d709660bb2695d4650e3534a6339861a99e3104c97e426b8b1233c2122c645058a08dc13541fb848a07ea693c8ef0e25346e2e684a31a6533c61798e2699df1b44adf4ceb811626ac2fa4c6f8996482a5f9cc6f17e5231626588c499cf535ca7f451b85e2146a488c0ad091d0cc6488833099a3535c3404cc18d6e1c5a1b7d4dd06dd32de8038f4709e64022659c5cd09d932c68bd92530e4929f62ea8a7c995f46ec43a47f58dc60bd442545e988aa17a43fa84ac9937220c2004c878ce60b64a5848e787aa239c8254c3d81b6353a616c6290c621a525f4c133065e1adc38a4bd98d5a1ad438a474d8de20f841fc836704461d325b7cb6f0c412e06108821b1f752dce39d80d71d9d278e57483c7157d17e64f185588237046c2fc4ab18456077a03fc08700fd029e0538d26953b2a7455845fd8bfe17f40454b6d83723152203c461080d2d8604880971cf9297e3758c8e8e1b0bdc197424f80320074060824f25751c1e38687070d89283e64a8277004652124bdc68b17d124de07a827b111921361e58d3a87630ec44f78b2489af090486443b1876215c4592935515f911be1e48a8e88471fcc61e43b1964a297c42684d70ae22f241cc846f02da2f24a5e8179144e281c6a8832d279a070c0ea8c2d07a6108c8f492f90b9a2db41d88b73193632dc8088cb2884752f42118bd917020f24643484d89ae15c452f8bc916c252f48028f8517b2139c0a98f2102ea061c9e681271d363d14043816101be10740d191e90f0e4be4406929d13123ffa26bc5711792135c1cc8175109a283a26bca5f0ae22f24a5e8a27047e25ec36381d309ae24dc422957e92f752f44bd842319622f667fd84e5200925ee06094bb27560652237c46f17920e649238bd908f911be2b8897b16c2297c5e4846f0c9a17eca468da707a60fb47fa446fa00a52f465791e90d5a1ad4a298713074211ba657c42309ca3fea4bdcbc90ca20b9c9f1840122ca0e441d083ed12f619cc88c8df116b924362ed890c974f456c94144d78caa135a5b9c87710e62d8c3a194c32bca32ba5b6cba716da2dca65fc3852bda1e62607caeb16722a3c3e68aa896c32d841e58d7896c3303c1e48b6099770e645e44cb195d60f1c560407f80fe1312654c27703c5329606c83110fe12fa634882e717d1304ea3692409043037c06c8e7a897b208425e47298dce1ca25f2cbe516952dde5bb83cb1825323e099931697cb2f945a44c679d2e3a0c1a18e8e98a7036465d47038e062c82620c155196130de07b8d58848f091c1ed914494ab0f1c16648e98c96295223ac32d261a1b0c23a8558813b18fc04e88e883f707ec15c4c2f8d2610025d1c38f071a022a5c8cb91156e0f2c5424b91878e0f2454046ff8da24bdc37f4b6d97462e445488b6d1a3a132c36d858905ea46c2616c2f707164914375956692a709144a94c278d5a1ad438944b1896e12c40454c0d837208a49194beb843a1d3a5f4c0f7111929463028a5088df18142374be595e207ac56e4be3969a2bd41698ae0953b2a741698a9e97bf18a4318869897ab2ed42098def1c0e4e4450b93a28be70f8489e85f306ca088c1ff40a381e2028a5e7c0f719052f167a58f530b663cfa5d7d02b206616cc7e64ba59d7e0a3c79f4b9788ce51725adc46b08ce1a6a102c46304092cee5da8451088a395a539c569292529963ea944688df193c2fd8b5d096e02fc23748e7a09e239a52ac647152129462fd946b16b9282e6298a568fdb3b449dd446f88de123a2e2c5c50fd9276e156906888df11bca98429181b24ea2146c9db051a0a4476b4935926a30324fac7830f0a1dbc6cf92a10259263e0839370930f56b4532498196ea3342468c0e711a100ee05c803a906b4b3c41a47eb888e1faa190c2f706412216322888490a3085c428495b828632fa495c461131d072e10681ca8c0711bcae641d98c060762488c221130122c63309212856f119c15b47e58fca2f92444c65513e9217e3698910906f084c41b47eb81c61faa426c13314a920fe3798a72907b18f450547a59de23ac400987608d9708b40e046238ede1e0c5f445cf812e261a291c21b1a6111ce23587050a910c8668d91d8821f323c08742c7a1c2439416341e38452078a0ecc1d9126d0af6019918083cf2f5434241e595962a0455b87cd1535078e34e81e6821f33bc67540a98152078c087852302c63324239810f815248c433e81e3057a0c848f29189030e0f741f781890c620f3c2ab810f02661b1c0f280c11789079633e80a903c60af419091890312061c3188557081a160c668410fa3ca48c48c4862301ea18b4372871f021e1c546cd81e50b0616be24185b4894f2a1c5678aa116022b8c1e4864886430af405491890c66462c91886e503c6058c8f2867d06420fbc0c8810d024e366c099853f0b061c5420690c728ca0d3c2d1884486430fcc91842bd8152462438f81e30c5a0af40c48163080211f471642bd83c6058c15e8321021a049c23ec39908010c860c882bd83c6060c05491890c6219f42ab8321035a33420f2c0f508d61c2c11890c71ade09dc2d741e3857a07940f184a7015219f42e7883d0b0611f424280c10f4a1b2a41ec2bd0a451e9687e829f289d1b2e4248cc88b9f) (ReplayFast.packedGroup 6 0x1c403b854d05850186030820902ce01dc0088275016d08263d98b7500ee01845da8413178d043e07193f70fde12b203bc1ad00c300442c78077021e013c028885500c2325c5204061821e004403b858d0b1e28f4008810f10aa014459d804d00c201bc027804100ea01dc5da8037082618d46dc8209028a4e846269126821f2dd4592807780221acc35f8077021e0a042ba828285030ac425982808563004442a8051009e2ed4359862d05760ac460a84e5250227e2158cbb509ca39aa087c01100ee215431686250d2a043a141cb6b17110a06028801110aa2fdc4f0804f0b1e27dc4f885292501043e03b8bb50826354c0878209809601445da84131aa6004442a8d811832277203bc209016e0b0c14086250c5a1a5c141846713561acc360858f0b26058c0ae87b100ee1efc15842818c6a18942c78591050210ec14085750d6600445da84130d7e13ac6ce816328fa14943a38b82850300440878d1284130a0405b410f8022163c2c6810f19d2082467640b7816e18b43128695176a104c6a9801116ea0e2c68940b7858600445fc80b6871700442c68cf319a50b0e1618bb485772fdc008885500a201342c6858f1442296c5358209187d0ac65da80371bb639d47038bd5057613a4228878d0f710a06008858d0b1e0a04304428381fa119c4fd4281983e30ba13ac4670a9902de008862d0b1a18942c786990c11004631a8283176a104c05b862500de0a04008857b04ea12444ab42758502004405b857b05620a0a05bc0b711920a0a05bcbb50826354c141804b05020144008862d0c6a1afc29b85770aa6462405b827513b90a061418011176a104c14089e918f20ac60c2912f14510a0600886ab0d661c4c1418bf700a20134140857912ce0ac2140c0110506014402587b303120a02158c4f113c10a0e15880110716059c14180fb08ce15ec35986ab056e1c545bd84c487173264158c011050603ec4e3428385060ac2161c4e51cdd0a0e0d68010807f085c2a34011850616342c980110d8200fc196923d0c6e252486484aa8503399472d8d5f0fd6360a01fc03f0502006ca70828326fe004401f939112d600fc140895f0b1e25d402885372266259201fc2830d661aac0088715180600fc158cbb50826354c4c0403f85061acc35580110e2a0a0423589490a8226aa008c28305021acc35581690e2208bc01f937b0562119c07e8011056e292c5da84130b1a163c50b8a0a85630e6401f82b1176a104c6a98a5313010ac61408711176a104c01f937b006e163c2c985910a6e434460082b107164da462c8e0d1bb601846ab8d2c85630a0429f803f02d20a0c35986ab29c2294c08682c3032100fe1cc862505020a0c117871102d22ed401b84130c6a4dfc15893591aa6292c233801118022cec01f8e0d123a376a158c283146e0a0c9bf8281045e1c440b48d3f01ea292c6008b3b0562119c008803f1c1a35546ed42b185020a0c117937f1a7e03d438882b11c1a376c26382bb02d2292c6008bb5006e14fc492803f190924760308cfa898f306c7218d9d062a37ba141c40107320a041418bb50826354c2338c7901ee131c5298882898f0a0438886250c5a1a5c1418bb50826354c63c846725960a04388816905062ed42098d5308ce00446f9858f0b2214dc8688c011676376c61b8d9c85070a04359862d0c4a1aac5fe891d0d2e1c549bd8cd713e6119c263828299af2ff435986ab123a1c541408163176a00dc2c785910a6e14fc8688b3b180227cc0088df31bb60aec89381450fee31646dd4bfd85022474312862d0d2e27cc23386d9032927ce48e862d0c4a1a645fe89f316ea335a48ec91d0501355e0a28dba9aab01845da803719f7449c642c14b028a361a61bcbb5006e0aec0a5912689d3052c0a88d90850718dc3128283176a104c2c68c84850332643d98161186e06443d984e901ee44bc0b082810d661aac3898a290fd113a61408bb50826354c27444bf80ea01bc25f49c7938e220a274c9e9130104f628a813c85033264274828102c230de1cc9522850306542c386b30d561c4c4e3858d0b1e46946018625096613a431b8c3705020e649b344e98d661aac38b858709d2064435986ab0e2608cc601937b02c218dc312828119f513a635986ab0e2e0e642744cfb81ee1acc2c6858f0d561c4c4e391a5096633ea274c58726ea1acc31b86c10c4a1aac3898c03078213a41408b9089d32ed471e84e91b25272e116832c84eb272c2d68d7c813b09d404e4c919626324456846f5a14e1e641b286f52b79353e22b9478947b2cdc51e85d11481321650b8c851521215603a807310a935163388d4489630ba42584cd5828e054479c4c9195ca07ac58a45fd85d618cc31589ab0bfa1a54230915897032b7466a8af095bf2e04648436f86de1b5c36e8b4c86df2b7c3688ae086d30dbc1b44d49810e02241d14d458d364b4c34c4379955e2d0c1bc8af09a872a1454c8a8303d62a5a67fd29b0ad910ee84b843a930b1bbc67f89849a7b2a745f183d707aa2b32380c6d124f21c0269dc21318a134e601980371e4d34d639d8b731d1134ce1468fd71f760a5476d4cad8c56393a5aac4a1250506f60de95968b7f16fc5aa4c6980661aea37dc6fb046914f6229844d1f1d14ee29e853b011516ee2dd867a975b05a42a24a658dbe2eb21d6c3d514ca))) (q (q (ReplayFast.packedGroup 6 0x352c04282ed07e60f841ee8671153a11b404e83ef14f6063c264933f02da1cd42b285cd014e1a84360446f87ba0f8401c83f30b02159431a40398d3a16b41f783e307e600e42db8541015214fc4d5868f165500e634e846d013a0fbc1f183e107ba0f3c2378bbf20ce00e46b7446f8dca1c5c38d92270d8e17344ec403985822bf401c846e8d3b11b404e83e307c20f741f982c10d3a159c8f285810a6e2a74360864907920b4c54b46c185a62d1234ec69d0d7b15a4592469d87c611b404e82c123ca11be237869c8d3f3b5c1a18ebe8d3b2aa43248b328d1f1b945e085650c6216042c185530a821ab415b426b878e09aa2f8cbd3191111b61f0846d15a90a1e32b86c1050d175e1e48a8288db11b42d683e107e6175cae78d0715ad175e56b85810152160c56e80fd096612e417389ab02c62712236c56507c22b5a0b5c5430aca160204ec3e107ba2b341f783e307ba0fcc04e816b08da2bac2db854315e116de4b385868a8714dc054446d82d6027437285ad07de0f8c1f083dd07e60b941708aeb11de160438b871b13661cdc363862513da11a441585b7292a172c11f931110890dd68f286750f3d05ae04e86e50b5a0fbc17382eb05d22a4c0b58133244e1a7438a816316b905ae17385ad013a2a4c86583dd07e60f841f7837520f60ba417585d702d629dc236416b85d602742d683ef0e362d74372871707e605ac04e83ef0e3617341ee83f307c20f8c2d6837515de0f3c094854314e62adc178869f1799150e2a1818e8baf14ec904846d950a2bb455b8b9111590dd617482eb0ce217c4a75852f2886188422e853b1a2d02761ee8af3013a2bbc376837505d20bac173867107de0f8c1f0846d090254942e585eb1322049434e446d956e2e44437409d86ea0b9c33883ef07c60f841ee83f30e3e0b041e785b120f62bcc54f88a3114e164454281ed0cce1af43258fc11eea3ef43d495c3172205441bb882708da04cca5587cf15da17342eb864d285e449c052809d0e750dd62d683ef07c60f841ee83f3079e0dd2341c2e50cea479438f8469290616dca4a802b0046074c11f863f050e03048b945b785ca19d48f2871f210e32242b3909923a2146e13d87ed06510dd61608af3153e2bc436b86430b6e2bbc33a86ed06ea210440e851b156e1204a9285cb0b9a08c422f86fd29021a0c19581dd068a0652341c52715d604944f685868903088c240437585822a7c32185b715de47948348661114e228c34186850b9a178c2f088072a4a088c31093111352009c55b8cab06ea3d0c7c18ec710ad16de67395f6814f0b9c33a91e50e3e348c0538b6f2a4a17ac34786cd111116b61ee88a907de0f8c1f083f3079e1ec44508b8700ea0b042db83c70792251c11d82d314de25f448d85ad1692420447b843514c1251e16989468b6f225c1e386e5047627cc37081ed0cce1af43d488270b6e173438a8133113527ce5c388d28f630f8c16089f30f62225a4f9c3e111411ec65c3864911a51e8e86c8e2924a110ae21585d724f5099e325927d0f46099a39cc13314ba495a35ec3fb08020f3c8b442018d6e1af435783e107221fdc10087b10e712786054922687270e6409987f7248e0e4c1c486051356328a30ec6e90591074617d81d11b162f22198c61d0de20f8443695e905ee0e149e6833093031b44add490d8da2243428c413f827e04544c049cd942626ac34c46f5870a1bd2240d31113510a361468fd688f7120423d863e938f037424d800a936f2c9482c8afc935b14d429c89aa930f1a6ca028400821f023c08742b385662cba4c0ca77266e0cba355c4b90d5624e44818125135510ee21d84bb0972189464d497b85a62bc24bac2d3156925ae0b98d1092cf34ac200496595c62b3c4afc2d31609189661986248b5b0b9c20042b38b5a2c2a157d0d705660aba343c3ef208900460088686926f004449b424f8022093a383c0110e0d255e0088c9e92a7004452f49498022254a492c01112f509ee008827a923b0044647409d8022027245fc011179d22360088d7686b300441ac4889802231fa432c011188921560088c82855f004415748518022273241dc01118492016008888c8c73004431c47ef802222fa0adc01102b511fe008847e8fdb004466340a38022028a3f5c01118111f6e0088b528593004416447bf802244423dcc01119b91ece00894a8814b004405247b180224f5a04fc011013d1d1e008941e8e270044a1a46d380224d5a362c01125dd1b0600892ba8a13004428446bf80223e5231fc0110c7d1ace00886c48d570e541cb8a128c6f1b4c5fd46358d922cb2316cad105e22aea14cc49d0f2a07c414c462587de1c6a30ac62b0c661a52304cae703d62b4a2fcc0110fb64fa22c9cca110a1164611d82371509163e5a6852916450afe5948ad5057e2a9a1ebcad507ae2a9a2c6d069002203bc3f64547964243a458945238de6242c5278bd689f71b6c63744f195962d341ba8ae089d30e1438644c78d5e3302087c44d021d0eb633583ac895717e443244918d86261a21dc1b11359101e3908888871702b45b94077828e01da0fdc67703f50dfe2ba8b96858711ec203427184e22db215dc00510750ac63908c708507054c2b542818dbe201213ac21b0c2908260728522816f192c27d407784220dfa030c217136d0046008806100ea) (ReplayFast.packedGroup 6 0x3b6a184c6510aea3f847ad8f790bea0c249498fdb1db603643b2445f89de28744c743c5a52a02c20a4c4ef1fbe13947ec845f1e8205242c0857d0a3a060ca318f5b1d26024453f414988be3d047ef84ef04e63f742c384530292060c7ed8f5b020e13443b887751b3e271c76d93ff2526023474983c50161117e70d810b02ae42ec099912314ee0bdc3894459835a3de20a4c4e71e2a05241c5c4e51fb1052622c85791fba114c28a8f410292011402884ef03063d6c08384d10ede06246658e9304164b62139c4ef0af23de41398e93071610ee2738f1484e715e41398f788717386c0c392931eb63b6c06c93f507163d0221cc2731d26120c8e88fdb09ea2be2139c15301be09cc0cd8f5b0f0a46346cf942b1db509ce0a980df033613947ec87830ede139c78a82731e82041c9fa875d1a110e2e53b810b02ae4f34288851707150fae2728fd907d63d04139ca77279a1bdc288827287d7054c74980df03361e1c40689891fb634140a983ea85073f7c0a98fe105063d0427984e71e2a061c1f5ce93076b037c4fa897085073f7c0cb85811c36044c1ba8f15030e29dc9e681571d261bdc27780df050611247ed851307172474093437589ce3f7a1aac4ef09f2237c7ed434f9fc6084c8e88c511fb50d362298447089a3f7c7ed8fd90a0e47421a5c0df01b23a4c182d2931db509ce70d8a7703a7247485d41a786223f520c5c44f08923f647ed840524e902ae70d815302a205140a58fdf1fa23d0478a8a7702164f341aa834d122a141435940879c2a41543d9928c80ff340c9c68cfc80d301fc0218069060a4434060827280d34434120884503a6030418381272756021c24584d70b49010e03f802304824b84183865701561afc886912b108a06dc0e981b3005608a40608251035a540485d812702c24eaca7080870282122c25980432a5a183437c87290b6213bc0c58c1300d23df42728f7e80d3069c0348ecd1e6e3dc4a158343042255843ac40698a6601a4032844f016a3dbc79a8759068655820d3c80f10161e6c6cf80b52b66018c7618a791d71062e37c8e911d32138c7424043810e010c21c921b0c4d010e0a0804304a2171c37d818b1d12069c1a58c671d5a3a949d88e8e8697139475141a781b220842728e7883170e2c05a8d9f0f0a068c6468d4681570904422807f03a600ac06086570c62545431891e1221a030407e868b121101fe88680c10cae0c1c120928f107a069c03f8a3f05ca05dc0168419091a02ac35690870c0502ae20c8657097a123203fd10d060e0b5451f80c104824a3c0d3886520c20fcc0c5812700fe48b420c802d20d202aa183c30702e646820d3c83d21be0904422910d045203041f581a7069e064420c896a85c708dc16288b085a719842ea8cd12bed0a5e349858684cb14dc37482651b521ab45e8871b052e1a6c25c84bb11050a5e29b82650e3608bc3748da90d5a2f441d08a13052d099630282650c0e332c29b858704ca14dc03d843a84cb22bc03dcd0b04ca01ec259864f0a820b4c40a80bf14a10b4e132807b0c0e0b4c05f88ee85a70b4c132807b0c0e18142a080eb0a6e12cc2b988b500a213fa169c6e50ce236dc01c861a84cb01ec2fd86a480f701ec48083f307ea337a03dc901096630b4247864f091214c42c185870a6e0d2c039801f003a53cc363807b04ee077c1cc8bd90e2a0b8c454826507920b4a132c4b30b0e0d2c29b85310c9e1a544808c2d091e01cc3398489003e53cc03d8277003a077c2c1839917b20b8c5f481870ab21b1c38a86cf132e0f3c43881c30aba02b432c82c105a609943ce903d20ca1ccc5f9434b920212cc2c385410a7e26aa171d1f10ae50b4e37386e50dd21bac47e892111e6244c47c864f11f60ed4476867319661a5214bca230e350a1e032819a84f70eac5d5409d8cee16f2042c46b05c6022a01cc3f30b5a00e417282e104f6021429d809d04d7574c592409d8ace1602042c3cf07c60fbc2d6809d08da00e413d82e105ca0b9c0428aaf163e1b8c265826b11de2cd2135c6e50e2e489c3638ac704d62cf2042c3f307c20f8c1f7803904f61b9417082e70e3e02a438b871b0d8e0a1c2c087370b0e189404284690926426494e851a850f09ec1f780a90e3600e42f38b2523e62bf213dc03908da02741f183e107ba0f3c13d8a9d05ce0b04237834b0d821bb414381e906ea02a41698b48850f2a74336823b05820a5c3d3904d108605b41698b49050e02a21a5c66d047607b414b87a90f4e209c82684fd10861c0c0b68287985618d213dc09d07c60f741f08a9d047611b417a83f305820f3c13d86c10cce07b414b87a9050e2f2213dc3e307ba0f8454e846d013a0fbc16083cf04f607a4240846f0cda1e8c253427b87c20f8c3768675079e0f7404e846d00720d2c17082e72a4a172c22f861323ca09ec2b386bc894f0b4c564427b8caa19d438f91d1213209ec246895e88df0b4c589434b85c20b9c160808506961b04a92868d0d050d2e54e823b05ea1b8433381ed052e1ea43de8827069616e4094846f085e1c0c4a2863488df2c44aa78b12850f16042b3957b0e05021638f907726220a7433a86ed050e32246198c76807300e40428bc8814f0f2444a408587c60f741f080390d3a0b0423780851a960bb405381630a92473c30c84a6814f0f8c01c869d08de)) (q (ReplayFast.packedGroup 6 0x3d0404380931011028e5f788a0810b021c46480851fba028c0508f7902ce03ec233808b01563f44115944d04b62a3a055c087119202147ee80a31d2602847bc80fb08ce3f540558f1503063d6c04880cf1e82051c52384ef0efd02ae0508f7902ce022c10580cf1e82021c0a1854d0df2220c7e8831128362652051c0a11ef206240694085810e23240508f7902ce033c7a080a31fa23f5405580f303123c5418891c717322b0419b8fbb06560214197907d044242e435b8a4b0b8502ae7ea84a301423de40438afd25ae0a1454783cb07922b045758939030655aa051c4a3010e2bf47ea80a11ef2021c70d80a30156122c26781928157030454783f107960f24560921715d5028e7ea8087119202847bc81671c360614102848b25ae0a1454783c90a9a096c1e58aeb0e222144560817302ee2922050c0871c36065c0508fdf0316028c8a98afd032a133c24540a381423f7c233818b1d26037c05580871c36066c3c28d9f2856028a0c5d293031a062c7ad8187034e034e0698d62834f3b6c0508fdf1fba12746358fe10a0e47446b1418d810e2c320c5c16d032e06449498edb069605b40508fdf0156021c5928afd136e487426a94d51b123d020a4c163279a29dc08590bb2152141448e40a188760284043814903163d6a0a4c1490142149c043816d07d6232459b84e51fb22bf44db80bf090e1ad4a298c2713aa169c61a418b830e0faa0a4c087092902867f0814909de13cc05041498a4e021c0a48b18829b1de43b788110f060a1c5c74149810e0a0c0e941419432213a08bc34301db051494240d3810e1f72067c0d31fba03ec0678f1502b2045c0898185213e03b47498edb01ae05247ea83371d2601340458ba304163f441fc814d02820c441ae87c30f8a4b7c7dd879525560034273825b03e23f7c11692a9199d045e0698fdd019e3c5408b814f029a3f7c7e884670315045e06780d31fba045c7e8814903173d6c7ea907f07560fc40698fdd01f6033c78a8159009a022c5d18395045604dc7d48115062a0ef455b4117819e034c7ee81170293119c2308d2e8147028c76d4117822e3f7c067843a822f056402680d31fba03ec045820b1eb6045c3b687cb019e3c54043854d0df2069c1c14117819e3c544b18fd481a70134067811702b23c540cb882d1fa23f540698f5b12c61db43e58141026e00a40108d510622021c560411782920fe47eb8fd501a63d6c0ac8087026e49c408a8117077a062c4c283d28317056409b80271fae0eac0678f15026605547d48315156d0556099822b143e1b1c1d1414981a63f549328f5b1fae0eac0438aea81a705640c28e93213e033c78a80ed1db63f54a1587590f8e034c7e88141829a0502069c0ed1db605640c28e9328561d543af808f01c6427c1a980d320fd050619b837106220fe41be835d15bd034e9e38fba819f033c7e88e1b0306042c0ac8141267a29dc854818906b20d747498fdf1f762b7c02383df035205240698eda8293055453b8337010e035c0a48fdd031a062c0e9d0ad164906360aa803118764ed20a4c0d70062359ca15414187f2033e0858159286229dc45c90a92bd242ea043c0cf010e3f7c0a98458810f033c0438f411c3606b47bc815102963f4478a810b0292033c0d68f7902a23f440438f4102963c54085814102760d4492690ba8293143c078c505013d033e0438f4102923f7c0678f5b279e3f840d68f790b06463476d92e90f06204c089815d24b24aa42778fdb09421582067c1491fbe021c7a081f5035a3de407880ff1db605b470d80ce81ff03645d392e881e305247ef81f50aea3f840b681ad1ef2021c7a08e1b019e3b6c04b92e909421e0c7ed877b255203fc0b840cf82ba03c494980cf0042535485790a9031a14140e941f5835a3de40a48fdf010e3d047ee858326ee142c74981f502ba04e4949802927ca31aa0fac1ad1ef23f744a587830ebe4ddc74980e725060c120a4c4e71e2a149c0a4808701433d0427393cd1e2902562348be6810f06b4043409389de13d47ed91d10715021e7bc8087012615d404a8fdf1fb209cc21c40938126161a04ac0870aea13947ef40879ef205140228fe10b02160c04380951db603c40508fd9006e13ac78a8163030e2df4749820b01be25c4893878508a211146cf8fe31fb649045bf825a81430d54050819d126a3c52050c0951db602840a28163030e2df474980df12e207d47ed84f913e907d62de9467037e17bc0fa4095828a4ba43c28d9f012a50ac7494095828a4ba43c1876f030e3c544278d6309f2518c7ed40939ef2051470b8fdd0b06039c4a587830f0a1e243b78d9f0ece0c247ad80931db650ac74981871e2a3f54019810109c22334427937d2716358c18684ef0dc63f44a028e770f760ff41e7834f0691024e0a2894b0f121fcc3c28d9f01ce385c1a692931d264e344fa80b10d7212b42778095012602a432f8645208620c42b9887310c605ec87495e515e90c260b68f79028a021c7ee894b0f061dec7ad93771d26173c18240879eb6041c7bc80871d2625c40488d5c810f3d6c2ba8fe11ef2117c043935518da2cac05482b2810f3de47ad85751fc2117c07b8145010e030c012808d27ca30447ed40879ef23d6c23385751fc21b6422f80f70612021c3b28fdb149647440b18d62810f3de470d80d9010e) (q (ReplayFast.packedGroup 6 0x1b483a8b3911921b1ca248b33226255ec592855d1632124430e406d80f201b4599812f15522914575812901e22b02094c12f025200e45e486e50266489c1cc847d0e2a11ac1358a46825304bc5e4807900da2ccc3728aa9148a2bac46480f1158204cc91383990e2a265c46b83f881e30bcc92887d104d655ec58c4079955201b45998667179204bc3728a4515d60f3c1e88ad7072248c42ae8201161a4d0c1b3812903d22c942b48b19099610bc140406d825e2f2433a807915fa04bc33a8aa91792291457588c9026a2b04036886b2bca2a3c1218b3122f603c45928b3513862782036caa9025e19d409a8ac102662f245228aeb16c601b4547818d164901b633a86e50c964c1417182f5166a01b456b418d9192090ca5d8b31082606fc3238c5d0b3104d65228aeb11920bcca5193050c8e2c945478407166104be5228aeb15522ce40978ac105e60f1c57e8a550db62c641d68bb3164904be5e4839916722aa452288c9181e07440978b3507260b9c5a8412f948a2bac1ea812f16622f2409988c9026a2ccc37383d5164a2bf439094bb23e6289c230855d084234742048873136e1acc82681f6826b44045928afd10ee52ec5b18cf0825f23241218afc81e3291457588c907920efc54740cf819e2b5a069c6f7226a07fc81a86771216092421b883f14d204d492d40cf87a62f6c59c40b5822647f2059c3150f5d02ae2d189d512ad02862c385830a12501203fc10b027651c407840199dc2006476e807f1d9e02840c28ec1016601fc76780a10156061400c8edd11520fc490b40b387560fc477140ab80fe3b3c0508189030a3adc0278ed7009a3afc0558b951daa01cc00e81df0182256400c8edd078e26d41f89060815701fc76780191dba00741288ab11daa096406940a180fe3b3c05081831d822d8473e80191dba013c76b80ab06160c8c0598ed48157294c050ce7d00fe3b3c00c8edd009e3b5c0268ebf003a01cc75b814301423b5405580b503be0eec128818d019d02d60268ebf009e3b5c75b80a11daa01fc76780191dba0074039830b119a1dac3ad812f03c2094405a818d81c2034a097ceb7009a3afc18588cd0ed6013c76b80a11daa006476e814300fe3b3c0288ee9000a168c77882130896262c069c3f50109028612f8b9480ff065c03f80a114a60652067c0511dd2013c76b80050b463bc4109844b1c05028603f80a11daa01cc00e81df009e3b5c0608277010a083c07280cf009a3afc0a280511dd2001401980d31dca111489340d3803e01d420e40a180fe013475f814500a23ba40278ed700e201cc01a820d01423b940698a531d6e2e5404982510ed632e44528eea81a7013c76b807f009a3afc73e825f172a033a050c4eb1d6e294c03fc04f1dae013475f807100e6028475b807f0e76039466c8085025e3b545ca825101a504be038807304ee034e65c80ab89d63b9203fc30b009a3afc0508eb7119a1dac3f1875b0ece00cc0a280511dd2013c76b801f000a34ec77880ab1daa034c3a592b31dca100c03f8595082d01fe0278ed7041e021400c8edd003a01cc0f0923d04a239f403f84e729061c4477640d380a23ba400f8445031902ae185804d1d7e028475b88cd0ed61e44019814500a23ba40278ed700e201cc002820d036a187c0e688a50e9e39f42ca8eeb088a107c77240a18616006476e804f1dae0c8c76a80a1015639f412f861f0f1e1d6405a40ab8142013c76b80191dba0c8c76a820d006a013475f814500a23ba400f800518b63bac4958bc31dc902860728085009a006476e804f1dae3afc1c283ef1dc60d1c4504019809e013475f869f003202ac06980a11d6d034e0558019009e013434f8ed704223afc0a380d30312061c7678ec1125a263a055c371003a01cc18580ab1daa077c09782771dc20c4475b818b83121002097c0d31d6e0c4477040d39cfa0064027804d0d3e3afc0a380d31d9e060c7708ec116c2041c09787711b3e1df412e827b010a0fcc77140d38032013c026869f1d7e1cec64940ab861e3b8200cc04d1d7e0144774807100ea13bc27a84f91dda3bbc4bf8019009a3afc0288ee909ea3bb4277804f0d3e3b5c108814700e201d40c587c90a921be41c04019809a3afc0288ee909ea3bb42778b890156034c185804d06e2013c00f86f90dd60dac52986af1d6e1c5418980191daa06369598ee481a702ac069804d1d7e014477484f51dda13bc0278ed70156062c3e480770df22e220c5c0511dd23bac027804d0d3e220475f84f91dde13d47768ed70422051c4528ecf0aee267a069c04d1d7e014477484f51dda13bc7758b8900a23ba4223804d009e0dc41b28ebf1dae08440a380050df21bac03b836b0f920bdc43f80d30e9d0066775804d009e0dc41b28ebf00a23ba476b8211028e001401b801900ee1f24a1280d3914a0bf41f98ece803300dc0288ee91dd6111c0268ebf06e2013c1b5869f1dae08440a38019003e0014770830f1daa42dc1908d0305fa09dc73e40cf94a63ada055c0511dd2013475f84f51dda01d403884ef09f225fc77740a19a3e256a049c3151199021e023919a810b021c78a808506e9021e0508f7901263f740c48e9303063d6c04880851fbe033c7a08a7f01423de407d80cf1e82021c27784f51fb6116c8e890992741024e0508f7903063d6c0428fdf019e) (ReplayFast.packedGroup 6 0x240c0d6858100de01cc8288479223a2e1c00484a300e2006c00f80751a8209f4af0819125aa234c47188a1112e236c495848525a2216c16940a380ea002403784c1035a159438f800900e201bc039807507fa1cdc1ee83e304fa093c0c84013897e002600488db116a004c0fc855d00960064038806f00a201cc03a819f03be4f7406380cf052a0d1c44b88a10402028c81a88e306e2234c2ea9146818f01c4039806f00ea077c0cf804b0032002402882050492051c1a18c3d114202141ef83d907e60bb44578897239209448f980c1018e2064609827d1d0d0816038807300de01d400993dd03f215741e7910710ee20bc43d81df033e012c00c805100820fc41f791c9010a33140a2820f051e0b3c8938645094a0cec67a4013916a00240098b8700a2012c00c819f019e0f8c1f08d9883f322d4028804b09fd07ce028804d0ace51ca068c6f107ce0342009c8db03e60f3c0098b87009e012c0398075040a184446981f911c508161e786e501a22e1c46988b5114207b40cf41f3879e004c44b89b10ba61efa009cb8700a2012c039807503e6081437c86110026250c49f85d5003240b4818849b1261004e0398b8700ea081437c86110096236c0098019052a067a102c1f3112e22a41e783d10402238a009cb87002617545064013879e013c025801283f3175400941f380e62e1c03a83cf24e61b9430889b10cf21c7c2e9863f047a1bbc028804b009e0ad416081f303f2273c57789d3137a17548c141f9879e012c02782b5136219e438f85d30c7e08f493986e50dde0b0442c8b8711c60814106866503f108362c583a70792245c41c88fc840b269c0cf834703bd07e653e88da83e728445068a15137223ec32d83c914f9002600488b483bf012c00c8051009a07ca004c00903bd07ce8468f4a83bf067c025801900a2033c14a81cb83ee225a067d00f09364032004c00900a2012c2ae820c803b00e434c4009801201c4037807300ea4f7400e83cf019e067c025801903a616b4042828f112d033e33887fd0dca282432395db03a64424a67898d126226e447d82f5019d067e025801900a2013c7e3849b1f910076004807100de01cc03a93dd00e601d45c380391a89002610283cf044e441c43b887510e62074004825904b61b443a18b630cd2012c00c83cf00a2013c026807300ea00740e585cd0c1e1bf40ef866f113e07cc24d84531cb23f1c19e821113462204323819e83e70144027804d204e3d347e484f51325072e3a1866900960064028804f009a33d447f88cf14ae16248bd86471282067c8138f4d1f92127c1a19043134e0a4c49f94c907ca07e20cfc04b003201440278041009a037424d84971e963f1c19e9043028e0a4c0f9401d9052012c00c8051009e0104026807300ea16c421591930c1e2f140a3819f110e0974135902701ba125c63d87510eb21e4c00e825519610076025801900a2013c7e3869b003a09440e587f9247a50ac754425580a2013c00e807311d20784548953904aa1fe2135c49b0b663f2212ec25d24f5067e2e8819f04bb126c8184259879e441c439874310ee2d8c334804b00320144027824904ba29848bd826b14de23fc33785cd299e0fbca61891b04b20212135c07300ea16c4307872e84bb097437f4009a546234c102800911c5096e10288e280130f3c8838877105210ac135825b00960064063919306e20f3c028804f009a09b42e684ed24f61f3c24d8f4d0012324c1f991c884db012c00c80c700a2013c020804d0d362f141f98147239221ec893426b8cd2012c00c80510dfe092412ec5cd0e5d096e3269119112d09267f6849b1fd5089e0258019079e285492f887710ea2d8c414881d044e2824951864d141a09244cc825b11f6321c498828f05ce021212dc663079e02dc4dc911907b224c43e7898c84934a8c5068a0500a2013c2e68baf142a01c403a8a030ac627fc2a4852920bd089e3688051009e089c2e685d111fe2832113c6472b1d083627f88b4840b081403d88c8840b27a4132801f00ea1074028852f079e081443a880310ee20a4027820d0b9a2be44f889dd0e3a1394532420d95f227c443089dc840b44c48838a0c81a30bfc068420191420e4405141f99af6244a0fbc04f009646520fac07100de01cc03a93dc83bf0144027866f2915074eaed8671170e012c03982df07c646720e8c7070bb107363708a74837f0644482819483531b449978518834f03dc06140cf8792033a0cbc5650aae155431886b52639063633887b8826b29dc0c9412f87922d5a007c44b0b66003c219412986c20d649e640f183d61c9c29c85350a6e0e9439084cd0ac604a44d680f1297a154c314863d0c6211dc5ef9055139a15ec11985ff044e0ffc36682b90fb60fb2094c89916d503c64d68cf7211d033e0fc872480f30be46c5406d948a2bac4648bc900da41d459c807915ae0f4c36e80f1151e0f24a4b80cf0faa2c9457e8b3510f225245868c5f144d03c6036920f15f901e65e4839100da0f7c03c8a8f05aa0fe203ccbc9072201b41ef8a4515d601e417782f3268603c4560407997921bac03683df00f22b04a1c80f189d24f343f58b2480f3291457582390792192c1d9816d24fa21a43db886b0f422d8c19b8495118e01e459881c7247e30a4824826d0636087c20a82bc80f3218c81e88691792))))) (q (q (q (ReplayFast.packedGroup 6 0xa409c42a5854a3f941a493cf1ebe2ec47918f87029600cc0ae8049055a1fc40cd91710f061e1c3af8c432796402c801846b045a111c9e2801b1aca3b840778fd4854b0d249e78f5f17623c8c7c3814b0066057415082ad03361e0c3c4875f27965014801900b278a229469d821d1dc2082c7e08fd5180e0a941a9947a86930a849e68334861b3f9410b830c868f139c791430d861a3ec219ac3351e450a861508f230a160cd627390068543145c2888f87055a39140858335013e0a8219ace45006a3ec44ab90ba855b037c06c906b1d390a867f2850b200e14548008449009209d44f28f8684eb055c0858e450422087c10b8fc120163ec419a87ee807b047c7f281511c8a0c2c8b882751fee00f43b787832932044406a80e701ca036474e90031faa3b8413b809b055a0a8442a42758516054413a8fc10686084472387872932039406c8fd513063b8213ac28b26ca0a8c1288274867b06dc9b2931121620944145827584ea0212186cfe51c8a084410d821f1f823f54186900a842b4744800403f806a118c19e8f87068e3914022834902c6152437c82151ebe043441a81271fca0c2c01f4215828a011401a9377224e3a741058215003603d47ea43498696400c231833d1f0e05140228035068e0d24a02900b043234821a4cf2303860d221a5c1c308c60cf47c383470aea24cc5d68f2306933f948b8836d17150d1e07380df01b2400c74e8ee109060dfa19ec577148d0cee27781831ebe06240838e9d01221e02191c0e718b50c861ca8c3906590c6e43890ba862b08b42d1945f2565013e114804e8627119c2bd8a46861b4acc014883a850b1b9c379854884ab2e742a2424f81b22d52063c231018d02ae2328799015608b42d186eb282108063f68201081d06e6231824f281e2ffc116802b03720954142938e844f48ac113428f916e17b41cc828e8613024407183c4860b03f42c3428185e60f1c8bf41cb82660e540ed828126c20cb40bc81d2817f07dc40a9595083602fc00d417f82fe072a17fcab703d62ad217ec2f30a52132c2c586df100108fe11f950485df182c0c841d7870e075c3cc42e38dee2472167c3852bd20d9437b93cc851f1b1c3fb85f7116e36a4a7290fb073e4ff468c402f805e19bc1478081059d00be33784b9005d099e0d8869b0b0e0bac174805084730f2411c826685b3240c01c8cde844f04cc391925724ca0f6416b8389049617e437a4043844e010a009c5670dde004a069c66b1741002600480d2808700240214069801201a216bc0090e710b4e00489ac859f00244e642bd80121aaa15bc0090bf90ad600484b08563002429d42938012349a147c00919d50a2600484aa850f0024526428380120ec2140c00908e909f6004935284f700246a8427380120ac2136c009199509ae0048c0a836300240d841a58012069212ec009108d096e0048c4884b300244bc425580124ef2127c00911ad092600482b6848f00243f4424380122dc211ec00916b9089e0048a8a841b002426f4205801229b2100c00911e107f60048a6683f3002452c41f7801228ca0fac0092a3d07ce0048a2683cf002450941df801220f20eec0090485074e0048a0683970024500419f8012101a0b6c0090511059600489ee81e300242cf40d1801227b2063c00921ed028e00489d6811700244e44075801226fa037c0091365014600488ee809f00244d7404d80120592025c0091355010600489a4805b00244d0401f801200b200dc00901150066004888280270f7439e40098026002400c804b0081004e00c801f003601340fb83cf0026217445a404d8012236a009c0090032006c1ef88db11522284051806e8013006400d801f0db6004c00484a3009e012c32e872b10e64134321804d05820ad41ed83df00a222a4450806f904a2242028c0090cfa00640378075018d013632e81e68083091c46d401980da002400c84b3115d006646d801b003e1b6c009806d0012128c028804b009a1974321911b10ee20bc3428681043a006406d80d1126221f4020857510ce3d448159499028a31443c44041803e01b40d68051008201348db80f1224e10a465e40f1828a054c7a740d18096006400f801300da0024028804f009a2e941478fcd1f8e15d427a8fca818f483c26040138026031a00fc8bb0027230c036804d00260024028851d28e6006c03780752a964cac45488e301e21302009c00900de01d406884c501a2004c0cf801b0e4e15bc0b6855d0036007c03a817b1152072c7cc83af11220f1c17380c1297609fc44d81dd0841072e00d83cf07aa072a009c0d10025067e068801b0e4e004c90e856e81a3158c46140c7903e006a051c23d05b219cc7334073830e551200dc06d003607d2038cfc106863f9200dc01b20ea01345c380731afe07cc028804f116a234c4508897117607b48b6401b803619c4aed81d3170e01c44618bb903fa065c34b88a902da173446988a10d42225a038c01b001212cc01c899d2209006e5c3800900de01cc03a86110982006c03882ed223a15944614071807206b4038801f00e601d40608191032a0fec05183a3086a0c8c2108328814701c403a80d120a2159416b401b80ea002403784c1035a01c4039801b0182336c13f8195080221b419183a2803701d4004806f098206b403880a30b02006c48f947c8037) (ReplayFast.packedGroup 6 0x60c014403f83063d7a014c00b1e8e3e1c0149007007e3d7c15693f509de13d480091d109ca3ff201fc06d1f0e0ab4014800b1e8e05142c3918d1dc2066c3c28d9f030e50ac74e402980ae3ff4231804900d615d48018f87055a058c0058f47028a39140298f5f27ea066c27787870a921f1c37c8077005250143858fe5061a18e4185838280533e1c0b1806b009215d480180571ffa01dc23182ad00163d1c9fa84ef0a9205140cd8789008a3914805845509b23ec406b832517b200a401f812680ef118c156800b1e8e4fd427785490df205140228473050a1c248058235061a3482029c0571ffa118c024806b0aea400c7c382ad02c6002c7a38145008a39140c3810d0f5a3a740df80310616014c41a85491fca0c3437c8953007e11cc142930d201641f422a8fc10ea21f2c03b403f88c6058c2a4813300163d1c722888d12ae4a747d89001088e00fa029cf87055a014a02bcf87055a002c7a3805709de4fd47af818700fd015e024806b0aea400c2268f87055a058c0058f47028a01fc0c38f5f2752066c35c878b0f0a1e2410587df0fe6015c25690010806126c20b8ee10bba03aa03fc04900d615d48018f87055a3a740c8844d00163d1c0a2819b0f161e143c48d9f0fe64e34a1584ad1dc20b2c8c78fd480d72f240b1804900163d1c7c38145008a391403f900301ce027c35686b50a061514499844308ba11ac7fe900120161c5401b840301ae3ec410c806b19c9027e5e48e4501623f943a38709013d02c603f900302c6002c7a38f87028a01140588545126611742358ffd2002402c01b821f064502c67c3807f2006039c029c4ef00a501fe5e4849502c601240058f471f0e051472284670a8a0954277850300fe3f9405894e1021a3d7c15693f48163058c185813312ae09240428c6301ca2f8203fc747013d0126024806c80a7002c7a3814500a501267c382ad00163d1c0a2819b0f061e143b78d9f00924ea40958f5f000e061c0588e9c8093012403f84ef2012002c7a384f92002032c7c38145055a066c3c480450192449c02bc16300163d1c0228e4500ae01c4805821f09b23f947d880d78e8e4b52065c0371ffa237c2c140c980e2402c22884551ffa237c8014071866e002c7a39405211201c203fc00b1e8e3e1c0a282ad00a7066c9fa8f5f030e27d474e40498b02002c65b90071f0e002c7a38145029a263c7af8187076a3a72005c00b01e6038c7c380d7200e05740298bc920ce2efc2a28c7d0886118c233846b20023ff4801900b009200dc0738121196a04ec03f8f5f004e165c07f821d04263b847ea8c751f81014e06b9007001603cc0718f8701920d8c0299405253a04e47f28ffd2006054422686b880a7035c80380c900a60d8c43890bb1e46032c20280e08197002c9f240c981c6032480080cb0b0503ae075846b201504860718f8710e242ec791814b033604843c340cb81c63e1c15680d7200e0574005947d0272402c22580cb029601fc18d8f2282730574005947d0df2038c7c38e45280a03443628fe5010a04ec19b82088197035c803800b01c63e1c0cd878724120574005947d0df2038c7c383370242501406880cb1fc90486805887121763c8c0198c43010e3f941a98fc081af038c06485270b02149c0058bc9068e316492390ba81970824042400b80da038c7c380cb1e46052c064800b0b0a14348009003088e03cc07186b91f0d032e00580c901c6035c2c2400b81c603242c084ef1c8a143429a9001029204540718f871c8a0524791814b02ba0ab4079819b231a06543c187850f123b8407b87e70ebe1d9c00580cb0036255422580071ffa402c0908973048e45c203fc15d01c63e1c722815102963f9403f8f2281e703cc071806d01921602079c0f3027a04e406490090a1a40042508ee1252646340c9413d827201b407180c92012400c2c284990a1a400209cc06d01c603242c080f301c64efc0c7411581c6063a079ce45279a032480480f32006045477084a12002144c09e411581c64a4c8c6819081e74f3427780e31f0e032480484a301ce1264800850d200e16140a984530ad5038e0d6806c81c313ac7fe40d79c8a0522064c1390192035c2bb850b2772223c01381150e9a15c206bc2a5027205649d380f3029e3a7406b80e301c23b848018fd520aa276c2bc83f30ab233fc2b7414f8272062419a40f3a00e04e40798e9d03120d1a079c0f3200214541a440f3854a3d7c048803101923f9480380f312da1d64058413da79a29dc17190ba81e703247f28275061a56d2064c13902b239140798fc107e203247fb40f382b604cc35786a7274e0d4c11288b9027a074401390bc81930a8477082a51ebe025c09c816d000a39140ad81330d5e05649d38295041e03243b180f3066e223c53b81d1200e3c8c805814f08ae31a2079c2a11dc20a947af8097052a04e40b680c90ec61e5c722815b02b20d2c74e81891e4603cc80584e7283a401c80085770e1e152a0b6c0db069903ce079823304b605b4ada420f8272083c1a6c3f51fa90d2e14a81330ec225bc12887630f2e25347d89349156216840d9900b04264baa152c139279e060c19a42a182720a8499e802127fd0a8609c850b200e39140ad86a702b24e9c2738f230216027a09cc2a520020a8409c8349a3a24f34ada4139854a4004150815d27ca)) (q (ReplayFast.packedGroup 6 0x1a1c1cb8073856e09c202fc1250035010615e80411791016e19081e6808301041ce8125127101061cc805b008208f438d405b81f60392020c2f90082415c17c8041065e05a4199822b0485010617c81630082016c12182f902c6010402f8bf10466272a02fc2f90782060c190405d844a088419640418082096202dc05b05f21c145f8805d0781016e0b1813304920be402d91a1048201ca02dc05f00b60174ab5405b85f2119c099824d0772022c02d83130966069c0c8405fa42e01760c180e480b7058c2a681f90a89010611788e4806700cc01a803100be016c0208d391d023c3402e85950b463cbc4f384831e5612542f48a250cfe030448381650472270202eca3b00ba046c31d405d93ce0174019803500823c340188e811a72030424183151ad2038202ec031006601047408d39006a3c3413b8bc9062a0e645f440418062043c0958133061603c474c80371d46010409284951792017407980f91d1104ae0958969120e0f2c005412b81e200c40878e99006a3a2c020800b102e0b54a20931114ee222c4cd410f821e002c08dc81702ca2892087c133061603c402080f5006e06240928bc90df203cc7f48f9300bb016c02e805f17c103ce063871b0e2a118c12a40f1997625a40b081270016205c1e58307120d010607884010306002c40b8041144903c60c58133006200dc751840101e62f2491492231f12286c62c90410d61038634d8a42819f160c03640c395ba176c56c40a7816a29dc0ca409f813e01bc5e4409f85a64f34174816304b20bac525804b08d630b430a84630a4e0b7c173806f01c60b042c1861901860434a91813322b2029c03b90ab197e4b5418f811b124e3634855855d0ae603c404f81c10d9e07a469e8a9d17c6164486740a78266456407182e705d635642c1855d185a0b7c037867d007215cc39095910a9e03840bc83ed03a6311c0678b051602002c09585d1014e043a095c12b1719043e7538ee7204a043c80c412b95f22bfc1298b04819f2bcc5728aef15ea2bb442f8b928187058c025861905a60ba412c82eb149611ac616861508c60b7c173812d0186008c0108127026655ac8ac8c551252033c03b82d907d9033e071858305be01bc1f78d8d0256033c648412d81c60642095c573051234f2090d20d079903fe0d8806f080206c413283a1073e03fc0f394050b0d044e2738a3081ff0e840f38266819f033c77140f3835a118c0c18a47164a487485685691a9a5112075c58700d903a61e3800a81cf162417984cb10460a02072c06f08f9035e06b81a50ce201bc60e80d722ee0fc4037869b0b821c6a070c4d30821035e06b86e51b1a445a06bc06f0ce2193c34c84b7183a181400c840080df01bc01c9176819704045c240ab81561c3205fc653017d003e109800e805b00b40bf40c9835a265a058c303004e044c1b4409f826609ca043c69f1db901fe228808680df038c17582e900de01b402882970e3501be17482eb01c601fc037806c80ff0e8403f82e901c6079c12c8282812342ec0ca407f84ca01b203bc0e307f501ae03583cb078e2da2038c5d71599015e02b8ab480d704bc6024057878e2b32029cacb078e2bd2027c2b11f1101365658ab707aa2a6a024c53f0c021c6a01fc0c104fe206c194846100e900f65c8800a8053058ca3f400b8016401c01483468017002c7a380291e46050c720803f1f0e0ab401e819b0f061e143b78767109e4df446684ef09960bc41b993391fca1ed4a0283170432402a01ec03d007e3e1c156800b1e8e00a479181430092013480185752012066c27587831ffa1dbc42784ef09f2237c800404d807e3e1c156800b1e8e00a47918143088e1154800900b03361e0c3b7884f26fa13bc0384049807e3e1c156800b1e8e00a4791814300664f6201fc1ad007b00a4791803d08c6038201ec03f2006002c7a380291e4604040a1803d02ce291c2a684ef025a1dd40268049182d01360058f4700523c8c0a18033008a01343888085201603a422a8bea80930c2c0058f4700523c8c0a18033008a3f948b8804f010a03a410d874f284a11547fe81b9201500f601f900300163d1c0148f2302863e1c07380491ebe252c3c1876f109e13bc01e40499f0e00a4791803f2006039c0058f470202050c02484ef0c4604b2024cf87007e400c073800b1e8e2eb49d4800b1e8e3e1c0148f232006039c7f283411fee0cdc1a18fc10fe20c2c19e9170807f00fc014818f08ce059c07d854d00323f9423380fb02ce006c01f800b1e8e00a479181010a9a1be40248fc117320d0c8b893f1045a402a024cbe717b226da01fc03f030a3a7402484ef00163d1c0148f230202050c09687711b3e50ac8c68ee0807f012427780291e463e1c029803f1d3a120c0704053809213bc0058f4700523c8c0808143025a1dbc3c18f8708ce36d45f68e9c80930c4c7c382ad08ce00f65d68fe500163d1c0148f2302020684a4c9171007a1e0c3b7937d066e0d0c9888fc0807f002c7a380291e4604049b8876f0f062fb2014c029007e002c7a3810700ae01240358ffc8093012480180530052002c7a38077200e1d7410a40778af624ca035c0290092400c02984e50626401a02bc7710efa002c7a381070052062474e809102e101260058f4700923d7c083802903120c2474e40538052002c19d8f468093) (ReplayFast.packedGroup 6 0x5c8bb86712b4a44142b28db7003e18d200bc01700862caa00bc1ad002e24f4054858100aa064200bc1ad002d015649e80a9236a03dc02a80c11339015609a89fd19bd005e49e80a90b0e16040a48565227a005c0098d23154e01540ca85af0185015604080fd040634ca00bc013127a02a42c38017095e12d403b828707f9005e49e80a90b0215946918187227a24f405485870112080c517814901624d6c03b83fd048e16d44fe82510f4a005c02a850115b5005e3538155002d02c649e80a90b02159489e86f124060cc40a285f3071e052c05881810136548c0ca414b927a02a42c381450be60e341c781f707220cdc0a4913d026a17c46448c33032211846c78adb1de23d4c7b282911f41051649e80a90b02480c3788565227a4f340c793cd01625782021c5650e7a1cfc35a8a2c8027004c020814501520584021920307ba06b40a5858723d60b941708077240a28bc61982930745058600980a9008243fc0b04145828a2caa0b0c3dd035a052c2c3807726b627f2020c3dd003f05d435b83e902e206b435b90450d6e05b40b886f10dda1b9437786b50d4e18ac31e824d049601dc1fe822f02e6007c0b0804117a62ef4840843f184228e42d48425082105861178d4119c235242c382ed096605820bac6b7077905c637786b707ba0ef40bd856d08f105b61ee91ee827f04fc5a4404187ba42ac0208cad00e60fd403b4167866e0fb205ac0b50129048e32984e9071224a409181d503b607dc630820482c30a1c17389c4803b19c400e415b82c609620acc1ad05ce0834339832682870bcc43a887310961d0c30b408382862ada02dc58104b2160a025c2e312a6056c62383df070a1e641c484e9035a330c17b83210e9233240258573032205642a8805a8097056c1ef83850f320e2427481ad19860bdc1908749199209dc1a2804b0ae6020c02d415b87be41a43a4408388e218c43148721010620140c885511991016e0ad805b013e161a0adc67b0fda2f4a0acc389003615241828748829f1bc45ee414d976e063209dc14d029e04ec5a4414f829e166c0ac905108f21c0a0acc59b0026414404a86c8829f13bc0a6814f029604740549122829f05342b286d50a52132c277814b023a02a43218e6d15d218d49058331157d0476578897b15ba04742ad905106622c4458f8b430aba0bf4563414d829e4d440a6414f8ce2186c6c6414d8ce2186c88b86f112c9052e1ee81348293435c9378586828b05ec0cb410989961fd206dc66704760a2c1d28add1702235446c8ac705ea07b437083c724a245441bc86490fa61f440a3821b0f5620a490c829b0f9e073408480db09ee112c8c8414392ea2b22097cfef09ce3c6a089cae508de2b42061c113184502260448081098102d69968563016a04ba042c085165e05945f1408586de04fc321865d010a2b540f58ae9164a2bec0a180430e822a341e58abf026648ac1eb8aa70e5a0b1411b8877233e0b1c3d0882f164e173434286530b52128c0e181d504d2077c4884085827e0dbc06181650cba190c69e814512ca01b490780950c1232442af8085268221d40388803103a57d4acc40c382ca04fc0a4814b0cfa176c06181eb15d905261b7865d0e5a21d440e8643027e43740a485cd029705140d441498cba04fc0a48b910266051403689650e0206b4aa38419039602fc1b8812504f605e40c74149886a0bfc02b8a63028b14a424a80950c1102168748609010a01b20a1c863207a14641e795f30aba21a440e886b105e1974321825d07ae2b5490894fd06722afc0bb8173165252742e68523056504fe09d8b36827b158c266908f03e656b4a63413b827a2cb4579813b027e2b2400583c9152e00fc582413f827a03a4579413d82ca2cb209dcb2d0aca47945a281972ba652f40ba80a916422c4c2208581085e40a4815933d09e63d2a09cc7eb012900fe0b2872108e2483c0fa8fe7064e1fb401f40e5870a039209ac1ad07f9046613b8344814302142b280a0816b1b0c180811903f9029e0538134812b158c99681390ac607ccaa58085186228acae98be5097212ec84786310c7a18a42b194bd099a04f429c81e7012a02d435b85f528a2149204ac6310c7a02d467b80950d9502d61358d0d0452171435b81c0810b158c51580b50cfa158c9958085035615ec852851c810b423c82a8563016a0b0c318863d0c5252f40f9954b186219f4995813b0a6a103436c84c1222a0214040813f153a34f41f682c5051a26ec6a1413f8cfa0a2c15c81fb12c206f431785ab1a862b6c5e58eb11de2338c7a9413d8ac652f4266851f0a3a51442be413b8ac6133428f851d28a215fa05ac67d0ac64cac99680b5274a148484f4139816a4e942c0412f8dee0b22096c1d71fce195c06081f7047e09f2095c46b08d215fa08dd3cd09d204fa087c45328f103ee0b1807481f3343c0e440f384ee08a41378345124a1b4c348848318190146028858081e3052c50c937c81cb0f7c03b40e192f62b72050c0a90b01022e2ce88ca80e701cc072804101c101ce0398b5b01ca0be4020869b02661c8c045832f02d20284a44408b82c652240b185490a12160a039c08b024a03c404582f9065a0bac072922b008204cc03983c1235a027c07040f185d60394045804105f20a1c343861508d603862c38bc881170be4099832f0666))) (q (q (ReplayFast.packedGroup 6 0x1d606c818703321d5c0454061861e085c0e4403785aa0b84128800f00160fbc0718061006e3ce47b58147061e085c03a837d0f861f143b7878d039200344bb4075866e36b44d48074806f00dc4c18251001e002c0a8807f01060cdc0c3873b03461e143c38d9f0f8e022c187821706f9022e76a93c11d15020e16a803907d901fe030803713060b54128800f001600e40b3815100fe0c3c10b837d0f861f143b7878d0392003496f89771ded01fe79e8ed51e1a03640784061806e260c16a8251001e002c01c83ef01c60fb419b892906ba42ec1cd807f02a2018476a8f0d01b20c4451a4061861e0df43e287670f1a018203fcf6b1eea3c0c459859324ed00de16a8039006e24a41f6407580163ce47b58dad028e0c3c10b8621010606cc37c80f880b73d5c76a8ca51e1900de16a8251001e002c01c80e307da0cdc02d80371c2a064202dc33721760d7402d8151067e0e6c1be87c50ece1e340308f0d12c63d5a030c1c924ee00349c58f1080b73c0c7aa80611ed500de01b830f042e016c79c8f55028e041c4ef405b842e05441be87c70f0e067201bcf6b1e7a3b541488f56801f0fbc0568e9901c63e0c005808b189e3b7406c81990f061e143bd8767001e3d0c01b82771f5a024c78d818700e900de1f7800f1e86038c7c1808b015a3a646278edd01b206643c1877b01ea00dc02d80758b9e3d7202dc1871ab23c6c06784eb09063fa201bc3ef001e3d0c0718f83011602b474c8c4f1dba03640cc87850ece1e0c3bd800b0072173c7ae81871e36050446684ef109a05ec2b9400f87de038c7c1808b015a3a646278edd01b206643c287671c62002c0078037111e4ee49e783d90252248c7ae80b31e3500de00783ef01c63e0c04580ad1d32313c76e80d903321e0c3af87890f0e01b41f78ff102ba038c7c18c4f1dba03640458075012e02e4515805b285a03441118fe91fe63ef401b807e80eb057407a83ef01c60b8413b807518fa3eb40958feb08623fca04bc0f52a1235640108f5d2552093c7f5400f81c6003c2c0806c801f0fbc0718f83011602b474c8c4f1dba03640cc87830f2a1dec3f3803901763d7453880970516003c1d283d902de29dc0818f1a801f0fb419b835d001e3ef2059c0b3172209dc7d6400f831e03ac0ab810b279a0344a1984ef1fe6003c7f540bb87de02b474c8187025d02b61f780e31f06037c04581a30f0a367c0568191130650ac76e408b9c62054c0dd8d971fde04a453b40818452046203dc63d0c6618ac2418936808311ec852403f88fe542201dcf831f3a31047d0402f955a2d2a014c1530336108c3c4401d807600a457d801d005e00ec59786d10966004c0d68c6d0b0e157429382d3120232bc5c9402f8966193c01d802f00260acc2b991d11ce6160c27f858d1a5249ba017cb17165e12cc00990e910ea20744ae85cd29ee4cfa00ecafb0966193c00e4029805200bc32784b32b2a4a4c009932b102a474427f855d015a053459184c31566163c265803f0c36240433785cd18ae2d1a01fc2c105ce2a64325823702ca349457a402f80522c1c5ee814f00822592014c7270052002c0178a8702ca05645af8ae2805f0f240b28ae28053004c259864f2b2a4a4c995881523a200a433486d1096613fc2ae872b10ee2d8c0458875103a200c017803f12ba5664a7185cd028e087c15d80e3239100fe58e831d163500be259864f005e2fd40d785cd23ba03aa014c00b0c9e12cc40a841908364cac07185870a9200a44c3816905ce0594630827b172100ee33e88e111ba2cb4582864f029a12cc9959595102a2d3401d8b212526474400985470abe21dc43a88731052200c3a1917b167e4a8c5a284ed07522994217821308ae14ac774927f204d00ee01d816515e500ee1d283c707922b240ac8a96805b425451b401380da06b401f8b11002600b40728389044e0bdc661803b0e9224ec5728321162a02ec2ae805a80272aec009807b010203a45724081a882002c1e58a8880f72c5455d8ad113d62b940b28b0a802700fc5888643002e004c1f183e115ca2a8c0af8ad0807f2bdc2618aa3005a576c58a8b0b2b36059401f401d803a005a01fcae50f9a2a22016cad1007e21a4431903d00f62c4404083a500262c5436e934b2206446c1e78aa30c8202142ae80130c5a448c29b85410a7e2c2415980a32af653f4a5e8b0f25ca00b2040c07b162200fc4319065207a2b4457281130ffe2c5400b854320ea489c1e78aa324a22aea03dc03f10c640f4568807b01fe044a03dc081162a440c55184c315ed00fe57b803f162201ec08981ad147e01cc5449047157500fe57b8643161606b40b28ae502264bd4af2816b157600fc54440bb8c8621ac431882f207a44c4398901101a62c3c1e780f7161100ee0d68ae50176579457b8abb1512012c01d40f780122a8a02ec7eb027e0b5c07b8b250fd6190c17b86f715f6048c02e83cf121a2c9a02ec2f7035a24a4af48123007606dc02e81e081ef1fac59540e1854642c497083ec8077077432b80c100760bba061cca703d601aa025c929070a248c0968123213613a417b87210272046c167836b0d6a012a058c589021102a6834929304fd022604792970f09004e00980818082442202ac039002d007e0368017802e49cc00f885921fa159433c94ad0c69010e0708b48802f) (ReplayFast.packedGroup 6 0x3c66a800107de3ce40088035010238540168ecf004e061c7aa810712ee1ddc3e580212196426c1858f7504220df2010c00f12ee1dd400083ef01c600849f791970b4651947c986a31f35009e0008081001e002c1f780e3004d00d600583db07be01c2016c0e30002003c00583ef0102385404f80279e0632a40808b850043087c1088fa11eea17ac4494011866e17246d64001801e002c01c83ef01c600dc0108ddd1ed60c3c10b802700ca019c0008e89005a3c0c0498011007a3ce408092df1b5a088c1518c73053a081c0398345004619bc7cd803f089a3e4a008c0e300420fbc01c800f006e009c032806700023a2407a805900163dac18780351bba3e7401d8453089e11247cd8f931f2e09bca32807b00220274020403d812600b49d28114805b00dc005802d00c2038c01083ef0072003c01b802700ca019c0008e8901ea110c6ee803d008e36b411182a318e60a7410380731a1a0d14011866f1f36058c01f853c808f038c010800f00163dac1878ab5005b038c01083ef0072003c01b802700ca019c0008e8901ea110c3cc832d05f6188401e8dad005a0494118801a807b038c01083ef0072003c01b802700ca019c0008e8901ea0164221800b1ed60c3c01a8c5902ae006c1188fa10076112c2868f9680033dac10b800b061e097c00087c506fa0e0c19b86f901160e940f5817c804f038c01083ef004e1e64196832b05f6188401e8a771b5900f6071802107de009c3cc832d05f618847ba80470d860caca9f800f1ed6085c005830f006a00dc541812504be3a2407a802d046203444c880c700363e6c04c846b1d9e3e7406e88aa805b0084071800b07de1e6401b832d05f20cac7b58a8305f618847ba930d001e085c1878039079e3e8418c802d06fa29dc66a402d836a1f0c3e287950f1a07c40f788370cce312c05b8c80804f002c01b8061001e002c07180211ed60c3c01b803907de0f3c160802716ce2d5c04586dd074a030c01e806f16ca190c16385cd0e3600e41f780e307da0b7416d82a3056248246d64027804e002c07180211ed6097c744800f061e377401b83ef189e3b3c06e8f9b17220f6c01680731b5a2ad2013c00b0792038c0108f6b04c2003c1878035006e00e41f783cf0582009c653806b12a21b745dd83ed16ee0a8c1638dad0b9a29dc69b803a804f038c010800f02ca002c7b5830f157d00860058037004e0f6c5c882a9000a016c0078021042e00d40a883ef0656449c22181250145009e013803907de0fb44a78039004e0fb4007800b00420c3c0b28abe80eb29dc0c7405b9ada016a039c26f04460a74369834480b703640138037001600e41f7805b07da01c45c882a32a7e0cac0928137010d016e0718d35006e336413780d91b0a0354013800f00160084187803907de0f6c01694651d7e3bc402d80e11d823b5c043811725721dda02dcd8507720edc369832d17a6212455a8d0d010d00b61ed826f14ee04541dc909f0da62122013c00f0042002c187803700720f7c1ec892903c900063c68d9f061e097c00080ae804300dc0058083004e00dc007800b00720fbc1e780e3058201d41cd8fa700420b7c1ed82a900fe3b5405480ad1e7a055c04b402180ea3e9c007839b004e00dc005803901c60fb403f802100e641a40168f3d06860f2c55a402d81c601cc037800f006e002c53b8f0d06222b2402d93a5005a1252010c3cf058221240568ed501de260c0668f570042206409b8f3c815b03140548f3d14ee427c02d40a9808e05441a18add15c22274698864b0da202a48934075804e37b40078151006e002c1e782c103d2088c1518c7300ea4b844c18ed5015a0d141768e8b01fa023c13182571f6e314c168866d092e20ca056c2a307de12040f48027001e002c01c83cf00de02b416084f107962a6c677866b016501d615183ef090207a4013800f02a200dc0058039079e0b04653806b0dba01d403780ad01862a7c33595bf016708dc85f40ad87962b2203ac22303d20b0438c834505da3b5474580fd011e095c7db82d111a2433a01ecb791591009e1f7807504460a8c4d48027074a00dc01e4075804e0e9401b800b00ea02b203fc0d900fe313c76a40ad9f4e003c01b8a8306863cf401383a5006e002c1f78a77012f0cac5c84027806e003c005803907de009c7d3809315060d0c79e809707b629dc1958f0d06222d6204bca8306863cf400583ed129e29dc78683111501024e01b800b01070f6403ac9291721009e01b800b07de088c15189a9004e01861ec8b90804f0fbc11182a3135207a40078151006e002c01c83cf01c62a0c639802700c23c34041809725c2260c03a8092812f0f0c5ac408380de21240934061862204845a78b670202041488186dd07ed00de007800b00720fbc07182c104a20b841738037074a0f6404180050116024c0a880d900c2025c07080751e1a322c3eb93e6812f03640a8800500160f3c1cd8fa7012e0c447868a771e7a0d0c6988add15c2227489386d10c8602a62f082c6812f0e94128800b079a1f5c3c287c080c3002c01a830f042e0f343ec87c70f1e1aec1c18061039e49dc22186f90bbe06cc2ca86130c423f3a049c00b1daa0c3c1e687d90f1e018493b81b30c423b5a045c00b1ed60c3c1e687d90f1e018493b81b30c423dd2041c2d5015101fe7b580df1d15)) (q (ReplayFast.packedGroup 6 0x3a00ec01d001d009606b800e80472a9c9958aa08043007409f401f835a0e14001401b8722000a003cccd294e40d40ff88f50cee001a001c0030801003e0368b2b160605949958af1163e132c0078b490086047436a804b16962b1c0a18011a1d2004a007d32b0002003c5e09075002219d455780db1685003e56383c7163e2d2c01786db11ce2abc907800f152900461f0801e801f1b6c007825105e60c2c59e801110d2218c40e957b20ca2d0c41284dd15ba2abc95f807d0b9a25745a44011878e49f2007c1c701cd003636d88c4800f4744012802b0d5e4d8c31593d2800b02c443a400190a60004064400380ee0006071800b0002000c00283d9000e046c9e68b9104ee0652003c00507b20004005800704ee00345c840078006038c048800b000a0f64003800d8fd62a341e48ae8800f00143f58133000208a401c82e505ce013c02e8b2e800b000c01c83ef000a4e9400383b7098e2eec0428be4800f000c53b800107de0cbc0038277014d001e001800501c64e94000800b17221c8c1ed80a7006e03aa002c0e300ea000e00d8001000a09dc17382d504a2038c0078cd50452002c01c83ef004234d40018ddd00223a247678031011e02bc3ac87690ee626540988f0309de001c7d0800d236e16eca00840b0fd9003623580fa800f011410f8c7b1a9e3e6c0ad8f9c8007011413b8251001652643c187850f0e1dbc3ca8d9f0ece1f1c4ca8023004e001c6b08e81021a00a4649897709de000c006802d1d2206dc988835706be00cc10f8eb112320a9c10086b28067449c698837d0a5a0c2ca708eae805b13bc10881f1224e16c42168443087e3aa2014c33706864c4474840078f0a367c3c1876f015e001c0478977066e4c4404340279d0e4f04760402390324ea49c0802280430004002827904ee008401380df0e8a358415740278002001413b80e30042340413c8ddd055e3e6a010c98300360004002827705ca0b54128800f07de038c01080111d123d54083938122aa25da010c0211d0e20649d480238ea63a42010d4990f0a367c057808d0199006e000800504ee0944071800f19aa3ce474280df03321e146cf80af2706023c79889831d7d001600d8005004241a475f402181c6006c79c80211d0a037c0078cd503321e146cf942a8037001400080230036018c013931126ca224c84d835f066e0fbc45b8133000208a40718c9309de0e2401480fd05da0ad44754029a5462f4c2a480ea804f003c00d821100c6008c0108e91004e3b5c0449498804f003c00d8211000a087c7e78e09000208a407782ed28ea1a24052401b80460084071800f19aa00041f7801b2196426c0f1802706863a4406f8031008a0004114949917521e142218d9f005250ac76b4029824a301a013c0010036432c18580230042038c0078cd506fa1f0c3e3876f0f0e03b4a4c81111a6a260c743401b8046001401080e3001e335400082290016006c17680d501fa009ca4c87870f8e00a41be4027808a335419b834326223a447e480311a2a34847e285a31f9d006e0118045000a0084071800f19aa0004114800b05d6009c19b834326223a4401880df29322ea43c284430ece006c4ca8f1102c63f2c22984571f9251947e740278046001401080e3001e33540138d35193a002c014c02907b22132014c3cb1505009e1758001001e260c013837d06164e6ca4240278f861f1c3b7878701da04447434023800a0084071800f19aa00041f7801120d2038c74480311bba000400783ef1a6a008c7cd8027043e08447d08f75036e4c449b2909b0b7e02ac2ca8f9723923e4c20184a8804f038c74480311a6a008c7cd8ecf011e011400080271f4200a4223844d1f2e3e4c20292b2805300c43a58d9f27ed009e0718f9b1d123b3c69a8031001e31ec3ac942a804701140008229001e002c1f780e301fa51941768fa1043e032c781809f1f3a465c22b90b6800b038c01082a90516003c66a80051e723afc4978e84800b038c01082a91a6a00141ef82a307b60b74145800f19aa0004114800b07de008c0088e891eea3b3c035803119f208441858995276a3c0c221805e8047008c0438ed700d608441858a34804701c41688343011e3a42010c0e3001e335400583ef0042008c14583db05560a7c15182a9006a021c06c802700520d0c538884d05a23d64003818703423c42014c00501c6335479f8f4d042236f406c819905a21e240469425007e3d22013ccd5005236f4013402986863824013c2d1011a22fa011c0210002003c00583ef010238540118027066e4c440438029121e00da014c0d900de038c01483431f9252643c287870ece2654788809f0b0e3f2c0198b3706ee043a014c00501c6335479f82111e9a4a8c2ca867d034634543c38f490fc2168c7a984550bca16f45e240278002020470a802300de0084071800f001600a475f8dbd01b200dc95188931e7e084451a830b0622283c77b809f004d00a600080810042003c01180290136061c0169465006e50b43549158805b038c66a92a31126336402280f12932324c75b8f111e561e0c3c484ef042250949668f2720823192014c081005a00dc66c93a9005203c404f8ef8805333649d48f61010219f40148f62806f5194079402d9b0a0a446e0402380de0fbc07181e318aa027c0118c95004f42545e4402181c6) (q (ReplayFast.packedGroup 5 0x5c1f080a115f50016000806d00aa009409d400180da000400e8001010a001c0058009000a42740298e40801701b40038009001a132c005400d80da00040108007000a2b2c004800d0c86482c016400d80da1b54005cb9b164500265978007800201b401086d1000a004c0038abf001227442af8abd26562ae2004c005000e2afc03680010042021400986d1213a2e4400490e121d20f3c026813d0055002603681ad0da221dc43a8b63103a56e455c8ac32656194ca5d80c1033e47cca80800b1579001e036800100420014042865d0c86001c21e95f3293621d41e383cb001242740d68ae317222bb49958653297603040cf91f32a022b9c005c4610832005408f835b0ff5001e0008005010a004c2ae855f000e0f1c1e58009213a00ac5cf8ae280132ba4a208a8c800f004c2af806d0002008400280850cba1b443218741130221ac43483cf105220bc31b800b074a109c17987e5000e008c00680091651001e58e8b1b000e00a2006c64300da4cac55080091601002e036800100421b44042874110d220741bd80130abe19740058ae915ce4cac571400b8e8221ac4148643002620bc31b87ab0f420cdca20909d11822a3415f8885058a136c11b82450bc6178434281c505324b62002c001000a021400e806c800b007c036400180da0004008803113c6002c008803101c600145558ae8800b002c0088031000a1b1c036800f0a6e3e24006400f80da003c32e8ad500661fdc68d8582801700c4029800a802300c400286c700da003c05a80111596014c57a874105e621a401388b7072200ba008c06d0d8e02d40d6800f006a00dc3a08863207a004457389eb00362b4a01bc06d035a2e441e3800303b20e8405f8ae2806b01b40078ab7157a000c1c88ab5005e1ffc17a9559158900c60b2806d000a00d4018806915f500d61cc80790092000c0ed826c80632afc00583cb15190016002803100da14dc0d691b500060e7c1d081f715f500c6002806d0062000455f81ad0016000c1e5839f07422a341838127032a02f42b98050806301b40008031000a01b40078643157e2cbc5938ae9162e162427d40338aba01b400789e3162e1b6c4e84031800a01b491c81ad003600365978abf15aa27ac574400580da001429b85632245001603681ad003601b40b28001001e190c0188005001a004a002cab5156e2b0c55e80050ffd0036019805715b22b4c5668741001a21a2019c9eb0dba2bb45738589099622f4874403196822c8c5658af515c216243718c6e805f1b1c04a85ed051e43ec8e89546805b427457a402b95ce0f1c55e402995ce0b345524027968e55ec591400f81fe) (ReplayFast.packedGroup 1 0x601b48da800500da000402a85430275000e03681ad00da000402a813b000e12d425780190005001e002800100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32805 : (runProg 6 (evenMask 217) (s32805,get4 s32805 0) p32805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z4 1)⟩,⟨Z964,(R (R Z4522 u45 45) u103 103),Z964,Z964⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5309,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2706,Z6430,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z169 68),Z3914,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1124 u94 94),(R (R Z4905 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,Z5507,Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4158 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z4997 u15 15) u38 38) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,(R (R Z5735 u48 48) u103 103),Z2215,Z2215⟩,⟨(R (R Z3075 u58 58) u64 64),Z7076,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4310,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1419 u32 32),(R (R Z5131 u38 38) u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6094,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3446,Z7442,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R (R Z7816 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),(R (R Z5365 u45 45) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6501,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4064 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R (R Z4925 u15 15) u38 38) u79 79),Z1158,Z1158⟩,⟨Z1995,Z5556,Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z6861,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4188,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,(R (R Z5026 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2239,(R Z5827 u45 45),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7134 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4346,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1439 96),(R Z5173 u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2601,Z6174,Z2601,Z2601⟩,⟨Z3531,(R (R Z7488 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u117 Z1058 117),(R Z4656 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1817 u103 103),Z5414,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4091 u15 15) u45 45) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1182,(R (R (R Z4945 u15 15) u48 48) u79 79),Z1182,Z1182⟩,⟨(R Z2079 u103 103),(R (R (R Z5655 u38 38) u45 45) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2943 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4237,Z546,Z546⟩,⟨Z1347,(R (R Z5046 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2287,Z5954,Z2287,Z2287⟩,⟨Z3263,(R (R Z7237 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z859,(R Z4393 u48 48),Z859,Z859⟩,⟨(R Z1498 u94 94),(R Z5214 u45 45),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2659,(R (R Z6292 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3579,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1094,Z4684,Z1094,Z1094⟩,⟨(R u68 Z1857 68),(R (R Z5481 u45 45) u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z6662,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4111 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R Z4965 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5689 u38 38) u48 48),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u57 Z3014 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4277,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1386,(R Z5081 u48 48),Z1386,Z1386⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R Z6028 u64 64) u128 128),(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3384,(R (R Z7387 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z913,(R Z4480 u38 38),Z913,Z913⟩,⟨(R u96 Z1586 96),(R Z5267 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2683,Z6358,Z2683,Z2683⟩,⟨Z3635,(R (R Z7686 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u1 Z13 1)⟩,⟨Z969,(R Z4532 u103 103),Z969,Z969⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2713,(R (R Z6448 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z173 68),Z3958,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z4910 u15 15) u79 79) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1971 u110 110),(R Z5526 u38 38),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2892,(R (R Z6792 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z402 1),(R Z4162 u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1282,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1282,Z1282⟩,⟨Z2221,(R Z5798 u48 48),Z2221,Z2221⟩,⟨Z3088,Z7087,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z689 78),(R Z4322 u38 38),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1423,(R (R Z5140 u45 45) u103 103),Z1423,Z1423⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6110,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,(R (R Z7460 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R (R Z7826 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z4624 u45 45) u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,Z5386,Z1770,Z1770⟩,⟨(R u117 Z2740 117),Z6524,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4068 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R (R Z4930 u15 15) u48 48) u79 79),Z1163,Z1163⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5562 u45 45),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z2931 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,Z4198,Z493,Z493⟩,⟨Z1334,(R (R (R Z5031 u15 15) u45 45) u79 79),Z1334,Z1334⟩,⟨(R u42 Z2245 42),(R Z5838 u48 48),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3231,(R (R Z7157 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4353,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1449,Z5178,Z1449,Z1449⟩,⟨Z2608,Z6188,Z2608,Z2608⟩,⟨Z3539,(R (R Z7511 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4662 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),(R Z5423 u45 45),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4096 u15 15) u48 48) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1192,(R (R Z4949 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2083,(R Z5674 u38 38),Z2083,Z2083⟩,⟨(R u121 Z2976 121),(R Z6936 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1363,(R (R Z5051 u15 15) u79 79),Z1363,Z1363⟩,⟨(R Z2292 u106 106),Z5974,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3351,(R (R Z7271 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z885,Z4402,Z885,Z885⟩,⟨(R u62 Z1509 62),(R Z5223 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3585,(R (R Z7622 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,Z4694,Z1099,Z1099⟩,⟨(R u68 Z1863 68),(R Z5487 u45 45),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6678,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4120 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z4971 u15 15) u45 45) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u42 Z2151 42),(R Z5694 u38 38),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3028 121),(R (R Z7021 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4285 u48 48),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z5088,Z1390,Z1390⟩,⟨Z2439,Z6042,Z2439,Z2439⟩,⟨Z3415,(R Z7401 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z917,(R (R Z4488 u38 38) u48 48),Z917,Z917⟩,⟨Z1594,Z5281,Z1594,Z1594⟩,⟨Z2692,Z6374,Z2692,Z2692⟩,⟨Z3647,(R (R Z7711 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R (R Z7790 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4540 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5334,Z1706,Z1706⟩,⟨Z2717,Z6474,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4052 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z4915 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z1975 u110 110),(R (R Z5534 u45 45) u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2901,(R (R Z6817 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),Z4170,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1300,Z1300⟩,⟨Z2228,Z5810,Z2228,Z2228⟩,⟨Z3098,(R (R Z7106 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4334,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1427 96),(R Z5158 u48 48),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,Z7466,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4636 u45 45),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z5398 u48 48),Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R Z4077 u15 15) u79 79) u103 103),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1172,(R (R Z4934 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2068,(R Z5567 u48 48),Z2068,Z2068⟩,⟨(R u121 Z2935 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4212 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1338,(R (R (R Z5036 u15 15) u48 48) u79 79),Z1338,Z1338⟩,⟨(R u42 Z2258 42),(R Z5844 u48 48),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4368,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1471 u61 61),Z5186,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2613,Z6208,Z2613,Z2613⟩,⟨Z3548,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R Z4671 u48 48),Z1076,Z1076⟩,⟨(R u4 Z1834 4),(R (R Z5446 u38 38) u45 45),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2783 117),Z6630,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4102 u15 15) u79 79),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1207 u32 32),(R (R (R Z4955 u15 15) u79 79) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),(R (R (R Z5680 u38 38) u45 45) u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),Z6946,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4259,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1373,(R Z5065 u45 45),Z1373,Z1373⟩,⟨Z2336,(R Z5990 u94 94),Z2336,Z2336⟩,⟨Z3357,(R (R Z7291 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z895,Z4410,Z895,Z895⟩,⟨Z1564,Z5234,Z1564,Z1564⟩,⟨Z2668,Z6322,Z2668,Z2668⟩,⟨Z3593,(R (R Z7642 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,Z4706,Z1103,Z1103⟩,⟨(R u117 Z1905 117),(R Z5491 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4130,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R (R Z4975 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R Z5701 u38 38),Z2194,Z2194⟩,⟨(R u121 Z3038 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z4292,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨(R (R Z2452 u79 79) u103 103),Z6054,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3424,Z7418,Z3424,Z3424⟩⟩,⟨⟨Z941,(R Z4496 u38 38),Z941,Z941⟩,⟨(R u96 Z1638 96),(R Z5289 u45 45),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2697,(R (R Z6400 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3691,(R (R Z7731 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7801,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4592 u45 45),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R (R Z5355 u38 38) u45 45),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4058 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1152,(R (R Z4920 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1982,(R Z5551 u45 45),Z1982,Z1982⟩,⟨(R Z2909 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4178,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1311 u58 58),(R (R (R Z5022 u15 15) u48 48) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2235,(R (R Z5820 u45 45) u48 48),Z2235,Z2235⟩,⟨Z3102,Z7123,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4340 u45 45),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1433 96),(R Z5167 u45 45),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2581 u58 58),Z6150,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3503,Z7477,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4648 u45 45),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1813 u103 103),Z5404,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),(R Z6546 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4086 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1178,(R (R (R Z4940 u15 15) u38 38) u79 79),Z1178,Z1178⟩,⟨Z2073,Z5572,Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z6902,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4222 u45 45),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1342,(R (R (R Z5041 u15 15) u48 48) u79 79),Z1342,Z1342⟩,⟨Z2275,Z5859,Z2275,Z2275⟩,⟨(R Z3258 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4380 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1487,Z5199,Z1487,Z1487⟩,⟨Z2639,Z6226,Z2639,Z2639⟩,⟨Z3568,(R (R Z7566 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,Z4678,Z1087,Z1087⟩,⟨(R u68 Z1848 68),(R (R Z5457 u48 48) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R (R Z6649 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4107 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,(R (R Z4960 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z5684 u38 38) u45 45),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u57 Z3010 57),Z6976,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4268 u38 38),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1379,Z5074,Z1379,Z1379⟩,⟨(R Z2346 u110 110),Z6010,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,(R (R Z7331 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z903,Z4420,Z903,Z903⟩,⟨(R u96 Z1580 96),(R Z5252 u38 38),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2675,Z6342,Z2675,Z2675⟩,⟨Z3601,(R (R Z7666 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨(R Z1919 u103 103),Z5498,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2847 117),Z6723,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4144 u38 38),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4993 u15 15) u38 38) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z5724 u103 103),Z2207,Z2207⟩,⟨Z3052,(R (R Z7067 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z634 78),Z4302,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1404,Z5112,Z1404,Z1404⟩,⟨Z2489,Z6076,Z2489,Z2489⟩,⟨Z3430,(R (R Z7433 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z954,(R Z4509 u38 38),Z954,Z954⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5298,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2701,Z6414,Z2701,Z2701⟩,⟨Z3707,(R Z7743 u94 94),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z5 1)⟩,⟨Z966,(R (R Z4524 u45 45) u103 103),Z966,Z966⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,Z6440,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z170 68),Z3915,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R (R Z4906 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1963,(R Z5523 u38 38),Z1963,Z1963⟩,⟨(R Z2881 u64 64),Z6759,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4159 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z4998 u15 15) u38 38) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,(R (R Z5789 u45 45) u48 48),Z2216,Z2216⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4312,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R Z5132 u38 38),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3469,(R (R Z7443 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R (R Z7817 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),(R (R Z5366 u48 48) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2737 117),Z6502,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4065 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1160,Z1160⟩,⟨Z2030,Z5558,Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4190,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R (R Z5028 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2240,(R Z5829 u45 45),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4348,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1444,(R Z5174 u48 48),Z1444,Z1444⟩,⟨Z2602,Z6178,Z2602,Z2602⟩,⟨Z3534,(R Z7491 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4657 u48 48),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z277,(R (R (R Z4092 u15 15) u45 45) u79 79),Z277,Z277⟩,⟨Z1185,(R (R Z4946 u15 15) u79 79),Z1185,Z1185⟩,⟨(R Z2080 u103 103),(R (R (R Z5656 u38 38) u48 48) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2944 121),Z6933,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4240,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R (R Z5047 u15 15) u79 79),Z1349,Z1349⟩,⟨(R Z2289 u106 106),Z5958,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3331,(R (R Z7247 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z864,(R Z4394 u48 48),Z864,Z864⟩,⟨Z1499,(R Z5215 u48 48),Z1499,Z1499⟩,⟨Z2660,Z6294,Z2660,Z2660⟩,⟨Z3581,(R (R Z7604 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1096,Z4689,Z1096,Z1096⟩,⟨(R u68 Z1859 68),(R Z5482 u45 45),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4112 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,(R (R (R Z4967 u15 15) u38 38) u79 79),Z1221,Z1221⟩,⟨(R u42 Z2145 42),(R (R Z5690 u38 38) u48 48),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3015 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4278,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1387,Z5082,Z1387,Z1387⟩,⟨Z2428,Z6030,Z2428,Z2428⟩,⟨Z3385,(R (R Z7391 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z914,(R (R Z4482 u38 38) u45 45),Z914,Z914⟩,⟨(R u96 Z1588 96),(R Z5277 u45 45),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2684,(R Z6362 u94 94),Z2684,Z2684⟩,⟨Z3637,(R (R Z7687 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u1 Z14 1)⟩,⟨Z970,(R Z4534 u103 103),Z970,Z970⟩,⟨(R u65 Z1698 65),Z5326,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2714,(R Z6454 u94 94),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z174 68),Z3963,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z4912 u15 15) u79 79),Z1129,Z1129⟩,⟨(R Z1972 u110 110),(R Z5528 u38 38),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2895,(R (R Z6805 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R Z4164 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R (R (R Z5004 u15 15) u45 45) u79 79) u103 103),Z1288,Z1288⟩,⟨Z2222,(R Z5801 u48 48),Z2222,Z2222⟩,⟨Z3092,Z7088,Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4325 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1424,(R (R Z5141 u48 48) u103 103),Z1424,Z1424⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3475,Z7461,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R (R Z7831 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4628 u45 45),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1771,(R (R Z5390 u45 45) u48 48),Z1771,Z1771⟩,⟨(R u117 Z2741 117),Z6526,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,(R (R (R Z4073 u15 15) u38 38) u79 79),Z225,Z225⟩,⟨Z1164,(R (R Z4931 u15 15) u79 79),Z1164,Z1164⟩,⟨(R Z2055 u48 48),(R Z5563 u45 45),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2932 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4206 u38 38),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1335 u94 94),(R (R (R Z5032 u15 15) u45 45) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2246 42),(R Z5839 u48 48),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4354,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1450,Z5179,Z1450,Z1450⟩,⟨Z2609,Z6190,Z2609,Z2609⟩,⟨Z3540,(R Z7512 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4664 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5428,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6602,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4097 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1195,(R (R Z4951 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5675 u38 38),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2981 121),Z6940,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4252,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1367,(R (R Z5053 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2293,Z5978,Z2293,Z2293⟩,⟨Z3352,(R (R Z7277 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4404,Z887,Z887⟩,⟨(R u62 Z1518 62),(R Z5224 u103 103),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2665,(R Z6310 u94 94),Z2665,Z2665⟩,⟨Z3586,(R (R Z7626 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,Z4696,Z1100,Z1100⟩,⟨(R u68 Z1864 68),(R Z5488 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z4972 u15 15) u48 48) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5695 u38 38),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z3029 121),(R (R Z7026 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z595,(R Z4288 u48 48),Z595,Z595⟩,⟨Z1391,(R Z5094 u45 45),Z1391,Z1391⟩,⟨(R Z2448 u103 103),Z6046,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3417,(R (R Z7410 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z922,(R Z4490 u38 38),Z922,Z922⟩,⟨Z1597,Z5282,Z1597,Z1597⟩,⟨Z2693,Z6394,Z2693,Z2693⟩,⟨Z3649,(R (R Z7717 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R (R Z7795 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4542 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨Z2718,Z6484,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4053 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1141,(R (R Z4916 u15 15) u79 79),Z1141,Z1141⟩,⟨(R Z1976 u110 110),(R (R Z5535 u48 48) u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2904,(R (R Z6828 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z424 65),Z4172,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1302,Z1302⟩,⟨Z2230,(R (R Z5817 u45 45) u48 48),Z2230,Z2230⟩,⟨(R Z3099 u128 128),(R Z7108 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4336,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1429,Z5164,Z1429,Z1429⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6130 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R (R Z7467 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R (R Z7852 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4638 u45 45),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R Z5399 u48 48),Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R Z6533 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1175,(R (R Z4936 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2070,(R Z5568 u48 48),Z2070,Z2070⟩,⟨(R u121 Z2936 121),Z6887,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z529,Z4217,Z529,Z529⟩,⟨(R Z1339 u94 94),(R (R (R Z5037 u15 15) u48 48) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2267 u48 48),(R Z5846 u48 48),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3237 u61 61),Z7191,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z811,(R Z4374 u38 38),Z811,Z811⟩,⟨(R Z1472 u61 61),Z5189,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2623,Z6214,Z2623,Z2623⟩,⟨Z3550,(R (R Z7538 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1077,(R Z4672 u48 48),Z1077,Z1077⟩,⟨(R u4 Z1836 4),(R (R Z5447 u38 38) u48 48),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),Z6634,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4104 u15 15) u79 79),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R (R Z4957 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5681 u38 38) u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4265 u38 38),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1375,(R Z5066 u48 48),Z1375,Z1375⟩,⟨(R Z2342 u110 110),Z5994,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R (R Z7292 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z897,Z4412,Z897,Z897⟩,⟨Z1566,(R Z5249 u38 38),Z1566,Z1566⟩,⟨Z2669,Z6326,Z2669,Z2669⟩,⟨Z3594,(R Z7644 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5493 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2836 117),(R (R Z6708 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4132,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z4976 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z5702 u38 38),Z2196,Z2196⟩,⟨(R u121 Z3039 121),Z7038,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4294,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1396,(R Z5108 u48 48),Z1396,Z1396⟩,⟨(R (R Z2453 u79 79) u103 103),Z6058,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3425,Z7421,Z3425,Z3425⟩⟩,⟨⟨Z942,(R Z4500 u38 38),Z942,Z942⟩,⟨(R u96 Z1640 96),(R Z5291 u45 45),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2698,Z6402,Z2698,Z2698⟩,⟨Z3692,(R (R Z7732 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R (R Z7802 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4593 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,(R (R Z5356 u38 38) u48 48),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4060 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R (R Z4921 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1984,(R Z5552 u48 48),Z1984,Z1984⟩,⟨(R Z2910 u128 128),(R Z6845 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4180,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1313 u58 58),(R (R Z5023 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2236,(R (R Z5822 u45 45) u48 48),Z2236,Z2236⟩,⟨(R Z3103 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4341 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1435,(R Z5168 u45 45),Z1435,Z1435⟩,⟨(R Z2582 u58 58),Z6162,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3505,(R (R Z7478 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4649 u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1814 u103 103),Z5407,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6549 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,(R (R Z4088 u15 15) u79 79),Z264,Z264⟩,⟨Z1179,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1179,Z1179⟩,⟨Z2076,Z5576,Z2076,Z2076⟩,⟨(R u121 Z2940 121),Z6904,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,Z4230,Z543,Z543⟩,⟨Z1343,(R (R Z5042 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2276,Z5861,Z2276,Z2276⟩,⟨(R Z3259 u128 128),(R Z7205 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4385,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1495 u94 94),(R Z5200 u45 45),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R (R Z6230 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3574,(R (R Z7577 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3861,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,Z4680,Z1088,Z1088⟩,⟨(R u68 Z1851 68),(R Z5473 u45 45),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4108 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R (R Z4961 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2138 42),(R (R Z5686 u38 38) u45 45),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3011 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4269 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1381,(R Z5077 u103 103),Z1381,Z1381⟩,⟨Z2347,Z6018,Z2347,Z2347⟩,⟨Z3376,(R (R Z7342 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z905,(R (R Z4470 u38 38) u103 103),Z905,Z905⟩,⟨(R u96 Z1581 96),(R (R Z5261 u48 48) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2677,(R (R Z6346 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3613,(R (R Z7672 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3898 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨Z1951,Z5500,Z1951,Z1951⟩,⟨(R Z2857 u103 103),Z6726,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4148 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4994 u15 15) u38 38) u45 45) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R (R (R Z5725 u45 45) u48 48) u103 103),Z2210,Z2210⟩,⟨Z3072,Z7068,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z635 78),Z4303,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1410,Z5114,Z1410,Z1410⟩,⟨Z2498,Z6082,Z2498,Z2498⟩,⟨Z3441,(R Z7434 u94 94),Z3441,Z3441⟩⟩,⟨⟨Z956,(R Z4510 u38 38),Z956,Z956⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5299,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2703,Z6418,Z2703,Z2703⟩,⟨Z3710,(R Z7745 u94 94),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R Z7760 u94 94),(R u1 Z9 1)⟩,⟨Z967,(R (R Z4528 u48 48) u103 103),Z967,Z967⟩,⟨(R u65 Z1689 65),Z5313,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,Z6442,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z171 68),(R Z3942 u45 45),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1126 u94 94),(R (R Z4907 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1966,(R (R Z5524 u38 38) u45 45),Z1966,Z1966⟩,⟨(R Z2883 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4160 u45 45),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4999 u15 15) u38 38) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5795 u45 45),Z2219,Z2219⟩,⟨Z3086,Z7082,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z680 78),Z4314,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1421 96),(R Z5135 u38 38),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2505 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3470,(R Z7450 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7821,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z4621 u45 45) u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),(R Z5382 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2738 117),Z6506,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4066 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R (R Z4928 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2036,(R (R Z5559 u45 45) u48 48),Z2036,Z2036⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6864,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z478 78),Z4194,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,(R (R (R (R Z5029 u15 15) u45 45) u48 48) u79 79),Z1329,Z1329⟩,⟨Z2241,(R Z5831 u45 45),Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7145,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4350,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1447,(R Z5175 u48 48),Z1447,Z1447⟩,⟨Z2606,Z6182,Z2606,Z2606⟩,⟨Z3536,Z7494,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4658 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),(R Z5419 u38 38),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,(R (R (R Z4094 u15 15) u48 48) u79 79),Z281,Z281⟩,⟨Z1186,(R (R Z4947 u15 15) u79 79),Z1186,Z1186⟩,⟨(R Z2081 u103 103),(R (R Z5662 u38 38) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2945 121),Z6934,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4242,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1355,(R (R Z5048 u15 15) u79 79),Z1355,Z1355⟩,⟨(R Z2290 u106 106),Z5962,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R Z7254 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z869,Z4398,Z869,Z869⟩,⟨Z1505,Z5216,Z1505,Z1505⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3582,(R (R Z7611 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1097,Z4690,Z1097,Z1097⟩,⟨(R u68 Z1860 68),(R Z5483 u45 45),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4117 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5692 u38 38) u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z3026 121),(R (R Z7015 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4280,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1388,Z5084,Z1388,Z1388⟩,⟨Z2430,Z6034,Z2430,Z2430⟩,⟨Z3386,(R (R Z7397 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z915,(R (R Z4484 u38 38) u45 45),Z915,Z915⟩,⟨Z1590,(R Z5278 u48 48),Z1590,Z1590⟩,⟨Z2689,Z6366,Z2689,Z2689⟩,⟨Z3641,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R (R Z7781 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4536 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),(R Z5329 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2715,Z6468,Z2715,Z2715⟩⟩,⟨⟨Z175,Z3970,Z175,Z175⟩,⟨Z1134,(R (R (R Z4913 u15 15) u45 45) u79 79),Z1134,Z1134⟩,⟨Z1973,(R Z5529 u38 38),Z1973,Z1973⟩,⟨Z2897,(R Z6808 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4166,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,(R (R (R (R Z5005 u15 15) u48 48) u79 79) u103 103),Z1294,Z1294⟩,⟨Z2224,Z5802,Z2224,Z2224⟩,⟨Z3093,(R (R Z7094 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4328 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1425 96),(R Z5142 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z7462,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R (R Z7832 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4632 u45 45),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1773,(R Z5392 u45 45),Z1773,Z1773⟩,⟨(R u117 Z2742 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,(R (R (R Z4074 u15 15) u38 38) u79 79),Z228,Z228⟩,⟨Z1165,(R (R Z4932 u15 15) u79 79),Z1165,Z1165⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5565 u45 45),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z2933 121),Z6876,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4208 u38 38),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1336 u94 94),(R (R (R Z5033 u15 15) u45 45) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2250,(R Z5842 u48 48),Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4358,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1469 u61 61),Z5182,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2610,(R Z6194 u94 94),Z2610,Z2610⟩,⟨Z3545,(R (R Z7521 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4669 u48 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5430,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4098 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1198,(R (R Z4952 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u121 Z2121 121),(R Z5676 u38 38),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6941,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z560 4),Z4254,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1370,(R (R Z5055 u15 15) u79 79),Z1370,Z1370⟩,⟨(R Z2294 u106 106),Z5982,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3353,(R (R Z7282 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z888,Z4406,Z888,Z888⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5227 u45 45),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2666,Z6314,Z2666,Z2666⟩,⟨Z3589,(R (R Z7631 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨Z1871,(R Z5489 u48 48),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4124,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R (R Z4973 u15 15) u79 79),Z1231,Z1231⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5698 u38 38),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3036 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4290,Z599,Z599⟩,⟨Z1392,(R Z5095 u48 48),Z1392,Z1392⟩,⟨(R (R Z2449 u79 79) u103 103),Z6050,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3418,Z7412,Z3418,Z3418⟩⟩,⟨⟨Z935,(R Z4492 u38 38),Z935,Z935⟩,⟨(R Z1605 u79 79),(R Z5287 u45 45),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2694,(R (R Z6397 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3651,(R (R Z7722 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7796 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4544 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z1726 42),Z5339,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2721 53),Z6486,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4054 u15 15) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R (R Z4917 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1978,(R Z5536 u103 103),Z1978,Z1978⟩,⟨(R Z2906 u128 128),Z6831,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4174,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1305,Z1305⟩,⟨Z2233,(R (R Z5818 u45 45) u48 48),Z2233,Z2233⟩,⟨(R Z3100 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4337 u45 45),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 Z1431 96),(R (R Z5165 u45 45) u48 48),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2560,Z6134,Z2560,Z2560⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3805,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4640 u45 45),Z1023,Z1023⟩,⟨Z1799,(R Z5402 u48 48),Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z6534 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1176,(R (R Z4937 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2071,(R Z5569 u48 48),Z2071,Z2071⟩,⟨(R u121 Z2937 121),Z6899,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z535,Z4220,Z535,Z535⟩,⟨(R Z1340 u94 94),(R (R (R Z5038 u15 15) u48 48) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2273,(R Z5849 u48 48),Z2273,Z2273⟩,⟨Z3256,Z7194,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),(R Z4376 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1473 u61 61),Z5191,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2634,Z6222,Z2634,Z2634⟩,⟨Z3563,(R (R Z7551 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1081,Z4674,Z1081,Z1081⟩,⟨(R u4 Z1837 4),(R Z5448 u38 38),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),Z6642,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R (R Z4105 u15 15) u79 79),Z334,Z334⟩,⟨(R u96 Z1210 96),(R (R (R Z4958 u15 15) u45 45) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2128 121),(R (R Z5682 u38 38) u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3002 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4266 u38 38),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,Z5072,Z1377,Z1377⟩,⟨(R Z2344 u110 110),Z6002,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,(R (R Z7306 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z899,Z4417,Z899,Z899⟩,⟨Z1568,(R (R Z5250 u38 38) u45 45),Z1568,Z1568⟩,⟨Z2671,Z6330,Z2671,Z2671⟩,⟨Z3596,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z4717,Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z5494,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4134,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R Z4978 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5704 u38 38),Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z7042,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4296,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨Z2485,(R Z6062 u94 94),Z2485,Z2485⟩,⟨Z3427,(R (R Z7422 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z950,(R Z4502 u38 38),Z950,Z950⟩,⟨(R u96 Z1649 96),(R Z5295 u48 48),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2699,Z6406,Z2699,Z2699⟩,⟨Z3694,(R Z7738 u94 94),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z7806,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4596 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R Z5358 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6494 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4061 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R Z4922 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1986,Z5553,Z1986,Z1986⟩,⟨(R Z2911 u128 128),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z436,Z4185,Z436,Z436⟩,⟨Z1316,(R (R Z5024 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2237,(R Z5823 u45 45),Z2237,Z2237⟩,⟨(R Z3104 u128 128),(R Z7129 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4342 u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1436,(R Z5171 u45 45),Z1436,Z1436⟩,⟨(R Z2585 u58 58),(R (R Z6166 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3527,(R (R Z7482 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4652 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z5408,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z6550 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4089 u15 15) u45 45) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1180,(R (R Z4943 u15 15) u79 79),Z1180,Z1180⟩,⟨(R Z2077 u103 103),Z5583,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2941 121),Z6910,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4234,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1344,(R (R Z5043 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2278,Z5865,Z2278,Z2278⟩,⟨(R Z3260 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1496 u94 94),Z5207,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2646,(R (R Z6232 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3575,(R (R Z7587 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3862,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1090,Z4682,Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R Z5474 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4109 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R (R Z4962 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u42 Z2140 42),(R (R Z5687 u38 38) u48 48),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3012 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4270 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1384,Z5079,Z1384,Z1384⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨Z3378,(R (R Z7352 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z908,(R (R Z4472 u38 38) u103 103),Z908,Z908⟩,⟨(R u96 Z1583 96),(R Z5262 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2679,(R (R Z6348 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3620,(R (R Z7677 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3906,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,Z4728,Z1121,Z1121⟩,⟨Z1954,Z5502,Z1954,Z1954⟩,⟨Z2859,(R (R Z6730 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),Z4156,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4995 u15 15) u38 38) u48 48) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R (R Z5727 u45 45) u103 103),Z2212,Z2212⟩,⟨(R (R Z3073 u58 58) u64 64),Z7071,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4304,Z644,Z644⟩,⟨(R Z1415 u32 32),(R Z5129 u38 38),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6090,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3443,Z7436,Z3443,Z3443⟩⟩,⟨⟨Z958,(R Z4512 u38 38),Z958,Z958⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5302,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2704,Z6422,Z2704,Z2704⟩,⟨Z3713,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨Z968,(R Z4530 u103 103),Z968,Z968⟩,⟨(R u65 Z1692 65),(R Z5320 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2710,(R (R Z6446 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z172 68),Z3950,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z4909 u15 15) u38 38) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,(R (R Z5525 u38 38) u48 48),Z1969,Z1969⟩,⟨Z2891,(R (R Z6778 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z398 1),(R Z4161 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5001 u15 15) u38 38) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z5797 u48 48),Z2220,Z2220⟩,⟨Z3087,Z7083,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z683 78),(R Z4321 u38 38),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1422,(R Z5137 u38 38),Z1422,Z1422⟩,⟨(R (R Z2506 u110 110) u128 128),Z6102,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3471,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R (R Z7822 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z4622 u45 45) u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5385,Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z6508,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4067 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,(R (R (R Z4929 u15 15) u45 45) u79 79),Z1162,Z1162⟩,⟨Z2040,(R Z5560 u45 45),Z2040,Z2040⟩,⟨(R u121 Z2930 121),Z6867,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4196,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,(R (R (R Z5030 u15 15) u45 45) u79 79),Z1330,Z1330⟩,⟨Z2242,(R Z5834 u45 45),Z2242,Z2242⟩,⟨Z3211,(R (R Z7151 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z797 78),Z4352,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1448,(R Z5177 u48 48),Z1448,Z1448⟩,⟨Z2607,Z6184,Z2607,Z2607⟩,⟨Z3538,(R (R Z7500 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4660 u48 48),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5422,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6597 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z291,(R (R (R Z4095 u15 15) u48 48) u79 79),Z291,Z291⟩,⟨Z1189,(R (R Z4948 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2082,(R (R Z5673 u38 38) u48 48),Z2082,Z2082⟩,⟨(R u121 Z2974 121),Z6935,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4244,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1358,(R (R Z5050 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2291 u106 106),Z5966,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3341,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z882,Z4400,Z882,Z882⟩,⟨(R u62 Z1507 62),Z5221,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2662,Z6302,Z2662,Z2662⟩,⟨Z3583,(R (R Z7617 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,Z4692,Z1098,Z1098⟩,⟨(R u68 Z1862 68),(R Z5485 u45 45),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4118 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1223 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5693 u38 38),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z3027 121),Z7020,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4282 u45 45),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,Z5087,Z1389,Z1389⟩,⟨Z2433,Z6036,Z2433,Z2433⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩,⟨⟨Z916,(R (R Z4485 u38 38) u48 48),Z916,Z916⟩,⟨Z1592,Z5279,Z1592,Z1592⟩,⟨Z2690,Z6370,Z2690,Z2690⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R (R Z7786 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z4538 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),(R Z5333 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2716,Z6473,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4050 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R (R Z4914 u15 15) u48 48) u79 79),Z1135,Z1135⟩,⟨(R Z1974 u110 110),(R Z5531 u38 38),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2898,Z6813,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z421 65),Z4168,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1299,Z1299⟩,⟨Z2225,Z5808,Z2225,Z2225⟩,⟨Z3094,(R Z7097 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4333,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1426 96),(R Z5147 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7463,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7841 u64 64) u128 128),Z35⟩,⟨(R u68 Z1013 68),(R Z4634 u45 45),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R Z5393 u45 45),Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4076 u15 15) u38 38) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1169,(R (R Z4933 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2067,(R Z5566 u48 48),Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,(R Z4209 u103 103),Z517,Z517⟩,⟨(R Z1337 u94 94),(R (R (R Z5035 u15 15) u45 45) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2256 42),(R Z5843 u48 48),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4366,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1470 u61 61),Z5183,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2611,Z6206,Z2611,Z2611⟩,⟨Z3546,(R Z7522 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R Z4670 u48 48),Z1070,Z1070⟩,⟨(R u4 Z1833 4),(R Z5445 u38 38),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2782 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4101 u15 15) u79 79),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R (R Z4954 u15 15) u38 38) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5679 u38 38),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,(R (R Z6945 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4258,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1372,Z5057,Z1372,Z1372⟩,⟨Z2334,Z5986,Z2334,Z2334⟩,⟨Z3355,(R (R Z7286 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z890,Z4408,Z890,Z890⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨Z2667,Z6318,Z2667,Z2667⟩,⟨Z3591,(R (R Z7632 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1102,Z4700,Z1102,Z1102⟩,⟨(R u117 Z1903 117),(R Z5490 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z4974 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2189,(R Z5699 u38 38),Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R (R Z7035 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4291,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨(R (R Z2451 u79 79) u103 103),Z6052,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3422,Z7415,Z3422,Z3422⟩⟩,⟨⟨Z938,(R Z4494 u38 38),Z938,Z938⟩,⟨(R u96 Z1637 96),(R Z5288 u45 45),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2696,(R (R Z6398 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3690,(R (R Z7726 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7797,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4552 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1735 u38 38),(R Z5354 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2722 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4056 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R (R Z4918 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1981,(R Z5541 u103 103),Z1981,Z1981⟩,⟨(R Z2907 u128 128),Z6834,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4176,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1310 u58 58),(R (R (R Z5021 u15 15) u45 45) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2234,(R (R Z5819 u45 45) u48 48),Z2234,Z2234⟩,⟨(R Z3101 u128 128),Z7120,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z758,(R Z4338 u45 45),Z758,Z758⟩,⟨(R u96 Z1432 96),(R Z5166 u45 45),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩,⟨Z3501,(R (R Z7473 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4646 u45 45),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1805,Z5403,Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z6542 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4085 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,(R (R Z4938 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2072,(R Z5571 u48 48),Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4221 u45 45),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,(R (R (R Z5039 u15 15) u48 48) u79 79),Z1341,Z1341⟩,⟨Z2274,Z5856,Z2274,Z2274⟩,⟨Z3257,Z7197,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),(R Z4377 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1485,(R Z5196 u38 38),Z1485,Z1485⟩,⟨Z2635,Z6224,Z2635,Z2635⟩,⟨Z3566,(R (R Z7556 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1084,Z4676,Z1084,Z1084⟩,⟨(R u4 Z1838 4),(R (R Z5456 u45 45) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2789 117),Z6646,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4106 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R (R (R Z4959 u15 15) u48 48) u79 79),Z1211,Z1211⟩,⟨(R Z2131 u106 106),(R (R Z5683 u38 38) u45 45),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3003 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4267 u38 38),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1378,Z5073,Z1378,Z1378⟩,⟨(R Z2345 u110 110),Z6006,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,(R (R Z7319 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z901,Z4418,Z901,Z901⟩,⟨Z1571,(R (R Z5251 u38 38) u48 48),Z1571,Z1571⟩,⟨Z2674,Z6338,Z2674,Z2674⟩,⟨Z3599,(R (R Z7659 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z5496,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4142 u38 38),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z4991 u15 15) u38 38) u79 79) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,(R (R Z5718 u48 48) u103 103),Z2204,Z2204⟩,⟨(R u121 Z3041 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4298,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1403,Z5111,Z1403,Z1403⟩,⟨Z2487,Z6074,Z2487,Z2487⟩,⟨Z3428,Z7428,Z3428,Z3428⟩⟩,⟨⟨Z952,(R Z4504 u38 38),Z952,Z952⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5297 u48 48),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2700,(R Z6410 u94 94),Z2700,Z2700⟩,⟨Z3696,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7811 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z4599,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R Z5362 u38 38),Z1761,Z1761⟩,⟨(R u53 Z2732 53),Z6498,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4062 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R (R Z4923 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1990,Z5555,Z1990,Z1990⟩,⟨(R u57 Z2920 57),Z6858,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,Z4186,Z440,Z440⟩,⟨Z1317,(R (R Z5025 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2238,(R Z5824 u45 45),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7132 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4344 u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1438 96),(R Z5172 u48 48),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2600,(R (R Z6168 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3530,(R (R Z7487 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4654 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1816 u103 103),Z5411,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6562 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4090 u15 15) u45 45) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1181,(R (R (R Z4944 u15 15) u45 45) u79 79),Z1181,Z1181⟩,⟨(R Z2078 u103 103),Z5585,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4236,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1346,(R (R Z5044 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2285,Z5867,Z2285,Z2285⟩,⟨(R Z3261 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4390 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1497 u94 94),(R Z5210 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2649,(R Z6254 u94 94),Z2649,Z2649⟩,⟨Z3577,(R Z7589 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1093,Z4683,Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5478,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z6654,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4110 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R (R Z4963 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5688 u38 38) u48 48),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z3013 57),(R Z6999 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4272 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1385,(R Z5080 u45 45),Z1385,Z1385⟩,⟨Z2418,(R (R Z6026 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3382,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z911,(R Z4478 u38 38),Z911,Z911⟩,⟨(R u96 Z1584 96),(R Z5263 u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2680,Z6350,Z2680,Z2680⟩,⟨Z3633,(R (R Z7681 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3910,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1123 u94 94),(R (R Z4904 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5505,Z1957,Z1957⟩,⟨Z2878,Z6734,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4157 u45 45),Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R (R Z4996 u15 15) u38 38) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R (R Z5731 u45 45) u103 103),Z2213,Z2213⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7072 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z645,Z4309,Z645,Z645⟩,⟨Z1418,(R (R Z5130 u38 38) u45 45),Z1418,Z1418⟩,⟨(R Z2502 u110 110),Z6092,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩,⟨⟨Z961,(R Z4520 u103 103),Z961,Z961⟩,⟨(R (R u96 Z1657 96) u128 128),Z5306,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2705,Z6424,Z2705,Z2705⟩,⟨Z3716,(R Z7751 u94 94),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32805 ok32805)
