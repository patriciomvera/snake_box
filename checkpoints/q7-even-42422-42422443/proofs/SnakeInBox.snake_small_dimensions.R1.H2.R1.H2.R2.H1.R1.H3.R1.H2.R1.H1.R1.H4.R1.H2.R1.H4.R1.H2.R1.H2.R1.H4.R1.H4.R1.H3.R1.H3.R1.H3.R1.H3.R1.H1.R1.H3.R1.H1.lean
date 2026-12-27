import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440943) (lf 90117) (lf 90117)) (node (lf 8486322024707362447494) (lf 1144052852273938460) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 9298167931624653324364) (lf 4899528773) (lf 4899528773)) (node (lf 134156258181316) (lf 738672806287671318) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 96763667513392) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177901) (lf 738678303845810208) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 6863008545114027376684) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 7010591487311040937996) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131093) (lf 882802289357127728) (lf 8121131093) (lf 8121131093))) (node (node (lf 119859250946186) (lf 15033171996) (lf 119859250946186) (lf 119859250946186)) (node (lf 68723570860061) (lf 9298167918430513791028) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001999) (lf 5903651739295679725588) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523849841) (lf 999920069864292432) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1204363) (lf 3309881) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 102266258800686) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 131949449314388) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365787996358) (lf 855766397941694486) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 15944059559947) (lf 3309929) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959783715651750) (lf 14362001492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 127550328954940) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 7969849211738563002400) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 16912523388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 6862999539014284247086) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 972854491232206860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 8560145035292481929272) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 1135002771930857500) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325175) (lf 1008906378532257846) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612367) (lf 8191075026037589147668) (lf 140202699612367) (lf 140202699612367)) (lf 3227913))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 9298167939321234718810) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145161) (lf 738675005310926874) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 126458467762266) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 8117234002149041668108) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 855774093315112996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 1144013270325116980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8855355985369596788782) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 8117261024846317568014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 972886377069330492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 123156108083344) (lf 1144016568389681180) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 9372080996614564446262) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 828743699323617300) (lf 53332555800657) (lf 53332555800657)) (lf 3227925))) (node (node (node (lf 79791760605869320014184452) (lf 3342673) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 12214796342) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 16845135932) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 999883785980313626) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 139654083887216) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7010483400919983849484) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 855775194034716710) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 139646903238740) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 8117423154432903200782) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000128732) (lf 8191327250706466537534) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6641602578041397330052) (lf 1080981565829988380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 1135009369001230394) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714764448) (lf 8191210134026410508308) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1135019264605880396) (lf 5436416069) (lf 5436416069)) (node (lf 134156257886372) (lf 8117315072439892623382) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 1812062219) (lf 3277151) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 131955086458956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298487368) (lf 101161714024504) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16980484301) (lf 792721500716531744) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 1106004) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 9297996777246626889772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297584074776) (lf 855760899175579660) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 990888681219424304) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 16912449564) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 9372026952319524274228) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451407) (lf 693635711844433940) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523751521) (lf 8560280160873489334360) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 139646433427540) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 882787995705966614) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 16107044948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 5903597691702104670220) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 990879885126402080) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966248267908) (lf 1008900883591462956) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107859607) (lf 8855247898978539700270) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 8560280119092047478796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783959) (lf 8191345261806441168952) (lf 17114783959) (lf 17114783959))) (node (node (lf 51131384569877) (lf 1080962874132037660) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551866543) (lf 9298122883533751631926) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479630) (lf 7969732111551181389844) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 12080578612) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 8855473106447699329120) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007725) (lf 8117315074638915878938) (lf 1007725) (lf 1007725))) (node (node (lf 113811198697611) (lf 3375485) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 139652607492186) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 8117243009348296425484) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507124990184) (lf 1044925280483246116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910037) (lf 100064484589622) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 8855401021365870575662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057755) (lf 720654011073822734) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 120952453726268) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1080976068271767580) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1008908577555513402) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 8191183112428646236180) (lf 53332555735073) (lf 53332555735073)) (lf 3162391))) (node (node (node (lf 1646727) (lf 3408215) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 113262180548666) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 990869989991612430) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056395) (lf 8117423161029972967450) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 94566925828124) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 8191075021639542636556) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 972868784883367974) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 139646903238776) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 7600896326860307644468) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718491165) (lf 7969885230639977381902) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523800639) (lf 999906875724660804) (lf 8523800639) (lf 8523800639))) (node (node (lf 88858040197222780681601030) (lf 119854821228572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 9298086866831360507980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 8191246162823429537812) (lf 843875) (lf 843875)) (lf 3260709)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 123156845821996) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 9298239990318203011150) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 828744800177422358) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3359079) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 13825114190) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 107758783856700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 7010591498306157215776) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 15435874309) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9298167914032467279916) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 999876089398919180) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 882806686598266936) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 837764092583575580) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 6051252713483388846100) (lf 123710025195735) (lf 123710025195735)) (lf 8121098337))) (node (node (node (lf 172037) (lf 3309885) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 8855446079352376918102) (lf 14698537163) (lf 14698537163)) (node (lf 13282160193960348811304) (lf 8117540252421261557782) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112709673787531) (lf 3359091) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124826914660876304) (lf 119861129461846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718415) (lf 8191327234213792120864) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 1135001673023848492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 8264961095818015064110) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439131) (lf 7969660050658608447502) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 104458973855804) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 100061195714588) (lf 1318945) (lf 1318945)) (node (lf 12819308705) (lf 9298140897932261146678) (lf 12819308705) (lf 12819308705)) (node (lf 53332690051153) (lf 7969741118750436147220) (lf 53332690051153) (lf 53332690051153)) (lf 3326221))) (node (node (node (lf 204805) (lf 3440973) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 9298240000213807661152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909355) (lf 8560081968405024210970) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3473789) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 693631312455745548) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124957360) (lf 828753594928267302) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214797333) (lf 102263507845178) (lf 2214797333) (lf 2214797333)) (node (lf 12416639157) (lf 9371954891426951331886) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 792711603769704462) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056411) (lf 999917870841004092) (lf 2056411) (lf 2056411))) (node (node (lf 10773096719422698307588) (lf 113255335444508) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926090784102505085681668) (lf 9298122885732774887482) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288929) (lf 81369229656084) (lf 6510288929) (lf 6510288929)) (lf 3293463))) (node (node (node (lf 1646725) (lf 3178841) (lf 1646725) (lf 1646725)) (node (lf 792728653582860428) (lf 123157785346106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978770998051014) (lf 84669039607834) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389533805) (lf 8560181047596826542106) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 138547391594524) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9371729710346070769708) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 747674507984289804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 882802288551755824) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 12080021532) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 9371783757939645825076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103322218701) (lf 8191327224318187470862) (lf 139103322218701) (lf 139103322218701)) (node (lf 140204310257855) (lf 999907975236288582) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811120685952352403462) (lf 1135030259721961500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393151171) (lf 1135019264605585484) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906709701) (lf 8117540251321749930004) (lf 15906709701) (lf 15906709701)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1135026961187029076) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 82468741283862) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476885643) (lf 3506535) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 131955220676686) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 120952923586620) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 972865486348320800) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 983045) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1135001672419835948) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 8117423153333391573004) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147447) (lf 1044936275599523896) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 1135001672419213340) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862871) (lf 7010483405318030360596) (lf 140202833862871) (lf 140202833862871)) (lf 3514795))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 100067638165556) (lf 3959775243) (lf 3959775243)) (node (lf 8043708269824413548682) (lf 1080981566367072342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257865) (lf 720660608143589402) (lf 15638257865) (lf 15638257865))) (node (node (lf 918813498284261508) (lf 3506547) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 14362280022) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 666609714691473420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 792723698397610020) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 819754097153851444) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 837765196256067630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7010438366023221690382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131097) (lf 1044939574134423612) (lf 8121131097) (lf 8121131097))) (node (node (lf 1297089471455625232) (lf 1008908577555300380) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12752191648) (lf 9298239977124063477814) (lf 12752191648) (lf 12752191648)) (node (lf 6510338137) (lf 7969786154746709934100) (lf 6510338137) (lf 6510338137)) (lf 3260687))) (node (node (node (lf 598033) (lf 3178833) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 119858981978166) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 1135039055815180400) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288176133264657432618) (lf 855768595756974106) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3408255) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 8191048000041778364428) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 855775192826740774) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 123154228576340) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767885) (lf 828740400788733966) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389369917) (lf 7969885257028256448574) (lf 8389369917) (lf 8389369917))) (node (node (lf 12148056227) (lf 123151745450012) (lf 12148056227) (lf 12148056227)) (node (lf 13758931139) (lf 9298167921729048674362) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179297) (lf 1044916484390223892) (lf 123710025179297) (lf 123710025179297)) (lf 3490077))) (node (node (node (lf 1384601) (lf 3293529) (lf 1384601) (lf 1384601)) (node (lf 1062944631225090188) (lf 138550948364346) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770998018190) (lf 137999447195680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315497005) (lf 8117540254620284813338) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 792710505600253964) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 990888681219260464) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 13825064988) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504349) (lf 98964100251700) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944780) (lf 6789077440436839301140) (lf 138553297944780) (lf 138553297944780)) (node (lf 1148555360443547838) (lf 8191345269503022563398) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127005875364007) (lf 1135039055815114780) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15637979301) (lf 8117261029244364079126) (lf 15637979301) (lf 15637979301)) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 9371954907919625748556) (lf 5436416071) (lf 5436416071)) (node (lf 134156258181284) (lf 747680005542428694) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 119860458373196) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 96765278126128) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072813) (lf 7969741125347505913888) (lf 2072813) (lf 2072813))) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 9371765739143089799212) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 7969822179145682452492) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131061) (lf 7969876242132420296752) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983751221386) (lf 15435874332) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33538661785629) (lf 9371954894725486215220) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 6493947549655459119124) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849825) (lf 1044956066809086032) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335435) (lf 3326265) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 112161863598126) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1135039055815114836) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365787996326) (lf 7969849206241004863510) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42333143932939) (lf 3342697) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781442908838841073806) (lf 14630469716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 990896378270679102) (lf 14698569923) (lf 14698569923)) (node (lf 16175194343) (lf 8117423164328507850784) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 16912539772) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015777091751) (lf 7527082325669036064814) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 990868890010124300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 972878680488017976) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384602653) (lf 927840484519739420) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325167) (lf 1135007169977679926) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 8560009907512451268628) (lf 140202699579599) (lf 140202699579599)) (lf 3260681))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 119858847760436) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 9371954915616207143002) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145129) (lf 8117306067439661121562) (lf 16175145129) (lf 16175145129))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 131956025983066) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 8191020978444014092300) (lf 52232775721031) (lf 52232775721031)) (node (lf 7583965233) (lf 90165322678308) (lf 7583965233) (lf 7583965233))) (node (node (lf 963870386017198214) (lf 100064484294710) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813353) (lf 9298086850338686091310) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 8559982882616152113166) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 990900775847247932) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2617548835) (lf 112155823800348) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9371864826031473524794) (lf 13356277955) (lf 13356277955)) (node (lf 6510321753) (lf 7010591491709087449108) (lf 6510321753) (lf 6510321753)) (lf 3277077))) (node (node (node (lf 1187975) (lf 3375445) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 138550679928886) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 76972458213388) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 1044919782925107226) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 1105925) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 16912449656) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 720652911562194956) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 7969849215037097885734) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 126452763656294) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 6863008549512073887796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 7305793436785970806798) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105000063196) (lf 8560262132181328658494) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1368103) (lf 117655797940252) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144016568390189114) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958095008) (lf 8560145015501272629268) (lf 123709958095008) (lf 123709958095008)) (lf 3326241)))) (node (node (node (node (lf 548875) (lf 3375413) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 112161729380396) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1144026463994839116) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 792716001816215574) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 13691191372) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 972878681226281016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484269) (lf 8117360113933724549152) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 9371783753541599313964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 76971183144972) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072821) (lf 8560280138883256778800) (lf 2072821) (lf 2072821))) (node (node (lf 51129505521691) (lf 17046683676) (lf 51129505521691) (lf 51129505521691)) (node (lf 11658900734477227950124) (lf 1135006070466347060) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69825364418639) (lf 7969687075554907602964) (lf 69825364418639) (lf 69825364418639)) (node (lf 8389599345) (lf 8560289168072744091736) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1597603) (lf 3473723) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 119858445107246) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1144052852273938516) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243881) (lf 891795194960723990) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 983124) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 6493893502061884063756) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718439) (lf 999887084515360800) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1035922481355735084) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9297969756748374245422) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350227) (lf 666610814203101198) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783927) (lf 8560289150480558047288) (lf 17114783927) (lf 17114783927))) (node (node (lf 51131384569869) (lf 1135006070465789980) (lf 51131384569869) (lf 51131384569869)) (node (lf 140200551833775) (lf 9371909859828724056118) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621446862) (lf 6789149498030877360148) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3195149))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9298194964217533874272) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 792718200839471130) (lf 893003) (lf 893003))) (node (node (lf 783705509597364358) (lf 3391869) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 126458870415456) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 5903651734897633214476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 8191210142822503530532) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 1135007170581987382) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 9298122879135705120814) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555816989) (lf 8117288046444081840142) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007675) (lf 122052099571772) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 112158239719452) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 102262635135034) (lf 14161633475) (lf 14161633475)) (node (lf 6510321697) (lf 8560117993903508357140) (lf 6510321697) (lf 6510321697)) (lf 3211543))) (node (node (node (lf 1187973) (lf 3424599) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 12482936890) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 81370504724500) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056363) (lf 8117450182627737239578) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 100064484048924) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 6715398563727063498796) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 8560009903114404757516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 8117540261217354580006) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 8264979113515059462196) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890977997) (lf 8117459183229922230286) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523604031) (lf 1044942872669454404) (lf 8523604031) (lf 8523604031))) (node (node (lf 88859811084653856798556166) (lf 1135026961187029020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 981896874993287244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 990873288056635412) (lf 811075) (lf 811075)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 126455380754476) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1080981565829988436) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 8117396137233185439766) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3408231) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 117661569302606) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 108858295500860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 828750297735561248) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 9371954890327439704108) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 1044912086343712780) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817079) (lf 101160438956088) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 1008900880973791260) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705583) (lf 837769594302578742) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 6493974571253223391252) (lf 123710025195727) (lf 123710025195727)) (lf 3162371))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 11677925422) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1008923972329013334) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757367775272) (lf 6493974574551758274586) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112711552835723) (lf 3391859) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 123159664394326) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610133) (lf 5903624713299868942348) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 8191345248612301635616) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238889312262) (lf 1144008872278605868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 819750797746552878) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 8117234003248553295886) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144050110474928310) (lf 972881979022753852) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1297054836503805968) (lf 1008906378532012060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819243169) (lf 8486511180285328752694) (lf 12819243169) (lf 12819243169)) (node (lf 6510338141) (lf 8117315071340380995604) (lf 6510338141) (lf 6510338141)) (lf 3162383))) (node (node (node (lf 335877) (lf 3408207) (lf 335877) (lf 335877)) (node (lf 33538393350181) (lf 113261912113206) (lf 33538393350181) (lf 33538393350181)) (node (lf 990904631520952460) (lf 9372026976508780085344) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811083) (lf 828746997858500634) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 3506557) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 693631313797922828) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506990739632) (lf 7010591501604692099110) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 12416639145) (lf 8855473078959908634670) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 792711605111881742) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 1044953867785797692) (lf 2056379) (lf 2056379))) (node (node (lf 10773132748219717271556) (lf 1035941170838618140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953832472922519257092) (lf 9298140900131284402234) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510223393) (lf 972858889278554132) (lf 6510223393) (lf 6510223393)) (lf 3326231))) (node (node (node (lf 1253521) (lf 3211609) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907620) (lf 126456320278586) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999912930287337614) (lf 137999044542490) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194605) (lf 972862187813601306) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 139646903238684) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 6715425585324827770924) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 8117315066942334484492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 891809487940714544) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 12214255644) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 9298077846437966217268) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160135155916) (lf 8191345238716696985614) (lf 123160135155916) (lf 123160135155916)) (node (lf 140203773386943) (lf 1044943972181082182) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 127005338443943) (lf 1144037459110920220) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 1144026463994544204) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709669) (lf 8560262109091584475156) (lf 15906709669) (lf 15906709669)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1080987063388209236) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 972859988790181910) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 3178857) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 13825409102) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 138003473989692) (lf 6107619411) (lf 6107619411)) (node (lf 7449927727) (lf 990879885126238240) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 1089656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1144008871808794668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866572952) (lf 8191210129628363997196) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800679) (lf 855785089639366712) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477269) (lf 1144008871808172060) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 8043708257722201391158) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862863) (lf 720657309608706068) (lf 140202833862863) (lf 140202833862863)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 102266661453876) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9298239994716249522262) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 7969714100451206758426) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 138552827412566) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 7010429357724455305228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 7010591500505180471332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 98964972961844) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9297996778346138517550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 7305586271203111387150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032793) (lf 972885277557686332) (lf 8121032793) (lf 8121032793))) (node (node (lf 10625756950164750401552) (lf 1080966172666970140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12752126112) (lf 9372026953419035902006) (lf 12752126112) (lf 12752126112)) (node (lf 6510338129) (lf 8117360107336654782484) (lf 6510338129) (lf 6510338129)) (lf 3326223))) (node (node (node (lf 335897) (lf 3211601) (lf 335897) (lf 335897)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1144046255204139120) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 84667764539418) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 6493974566855176880140) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 882796790993616934) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 131950321729620) (lf 5973155865) (lf 5973155865)) (node (lf 833265998702641304) (lf 9372026949020989390894) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057749) (lf 855761998687207438) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 8117459209618201296958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413531813) (lf 126450682986524) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 9371954898024021098554) (lf 13758963909) (lf 13758963909)) (node (lf 123709890961569) (lf 855765298430066708) (lf 123709890961569) (lf 123709890961569)) (lf 3178785))) (node (node (node (lf 1646745) (lf 3342681) (lf 1646745) (lf 1646745)) (node (lf 1062946280693858444) (lf 139650460008506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092016033906830) (lf 1130524463487221792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 8191345245313766752282) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 810742498980167724) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 8117360102938608271372) (lf 53332287348821) (lf 53332287348821)) (node (lf 1126035163149123762) (lf 999895880608219184) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 102264984453258) (lf 688156) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 8265123228703135580212) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 675621311992741908) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555359906676926) (lf 8560289158177139441734) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6715398561535624495238) (lf 1144046255204073500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093574) (lf 981896877006602316) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16443613349) (lf 7969714098252183502870) (lf 16443613349) (lf 16443613349)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 129757942939812) (lf 7010510428015306260502) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1812045835) (lf 3490139) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 123158993305676) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 138000520937520) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941709) (lf 8117315077937450762272) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 13825531982) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 8855274919476792344620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103971162662587912732344344) (lf 8117396131735627300876) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 8117450194722365145136) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236565) (lf 16107044892) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810925) (lf 9298194940028278063156) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 6789095454835348815892) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523817073) (lf 1044957166320730192) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 113261375242286) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1144046255204073556) (lf 6107553867) (lf 6107553867)) (node (lf 1108016365720617126) (lf 8117423158830949711894) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 15033172052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 990910671921840216) (lf 14698569875) (lf 14698569875)) (node (lf 17114734831) (lf 891800692518862880) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 810743596075876398) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 1044912086343876620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 8117540271112959230008) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 1008905279020367900) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911309487) (lf 8486466144289054965814) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708973774) (lf 7010501419716539875348) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293449))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 123157382692916) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 1135026961187274842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 747682204565684250) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 14630715482) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 675616913946230796) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074417) (lf 972867685371576356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870385950048390) (lf 963870384741597238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136309) (lf 1135002771931168814) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817045) (lf 6493974567954688507918) (lf 53332555817045) (lf 53332555817045)) (node (lf 1024123) (lf 999907975236206652) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 981896874993221660) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8265069188806141919290) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 828743700665794580) (lf 53332555800609) (lf 53332555800609)) (lf 3293461))) (node (node (node (lf 1253511) (lf 3424597) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 1130524462145044492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 855768596964950042) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 229383) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 17046683768) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 7969714092754625363980) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 8117423167627042734118) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 1144046255673950320) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 8486322028001467220020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51132995575837) (lf 882783597659455502) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054703836) (lf 891820483728162884) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 30239724216359) (lf 1135024762163740700) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 9372080998813587701818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958062240) (lf 882786896194338836) (lf 123709958062240) (lf 123709958062240)) (lf 3178789)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 11543412780) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1135020364117213262) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 828744798835245078) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3342687) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 138552156323916) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 104460248924220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906480301) (lf 8560081971703559094304) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 9371864818334892130348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509769) (lf 972854491232043020) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 8560289146082511536176) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944730714125) (lf 810742494416699420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1144013269855305780) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 8117261028144852451348) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 8389599329) (lf 8560289170271767347292) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 123156980039726) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 981902374564741206) (lf 13758980235) (lf 13758980235)) (node (lf 66527500754985) (lf 8191246163922941165590) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 16912449620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076869) (lf 639588116927201292) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911055) (lf 1044923081460154400) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 94566926450732) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669463) (lf 9371756733043346669614) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350219) (lf 7305577264003856629774) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781975) (lf 882809985133166652) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 1144013269854748700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1144019321196298414) (lf 8265123229802647207990) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144036915530088654) (lf 747678906030800916) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3244301))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 139650057355316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 9371981940512506298464) (lf 130305886822541) (lf 130305886822541)) (node (lf 892971) (lf 792718202181648410) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 3416479) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8855234388183685070992) (lf 131956428636256) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038389123694614) (lf 6493947545257412608012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 792724797909237798) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 1144014369836744758) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 8855446057362144362542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398294605) (lf 747675607495917582) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072827) (lf 127550328799292) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1135019264605519900) (lf 1351717) (lf 1351717)) (node (lf 945866985711370435) (lf 1135009369000935482) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 6510288977) (lf 855765297222090772) (lf 6510288977) (lf 6510288977)) (lf 3227927))) (node (node (node (lf 1253509) (lf 3473751) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 117660227125306) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 82470016352278) (lf 131406606491847) (lf 131406606491847)) (node (lf 1663147) (lf 8117459189826991996954) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 8926167068) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 6862972516317008347180) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 738667308729532428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 828759092486406192) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 11543085084) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 8855274923874838855732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218715) (lf 990869989521752078) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457101795695841518534718) (lf 972886377069412422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 1144034160575987740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497987) (lf 1008918473160163404) (lf 118210990497987) (lf 118210990497987)) (node (lf 811043) (lf 999880487445594132) (lf 811043) (lf 811043)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 131952938975276) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1135024762163740756) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 855766396733718550) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476787339) (lf 3424615) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 119860592590926) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 6644432956) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 7969822190140798730272) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 9298194935630231552044) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866687640) (lf 855760900383555596) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147495) (lf 972878680487854136) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069837) (lf 1080958476085461020) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216672815) (lf 9297996782744185028662) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 6789122476433113088020) (lf 140202833862875) (lf 140202833862875)) (lf 3195139))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 9298167937122211463254) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205487591464) (lf 6789122479731647971354) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 126458199326806) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 6493920523659648335884) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040714415) (lf 8560280130087163756576) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777044238822162438) (lf 95666438078510) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 8191020979543525720078) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440164409) (lf 990896377800671292) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10625756950164750401552) (lf 100063611633692) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 9298167919530025418806) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051105) (lf 792714902304587796) (lf 53332690051105) (lf 53332690051105)) (lf 3211535))) (node (node (node (lf 204817) (lf 3440975) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 12214501430) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 9372081019704308629600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811051) (lf 7010591495007622332442) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 7969687071156861091852) (lf 122610110881991) (lf 122610110881991)) (node (lf 958563) (lf 828753596270444582) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 1144016568860000314) (lf 5972893717) (lf 5972893717)) (node (lf 12416639129) (lf 9298194936729743179822) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 8117360104038119899150) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 1044956066809086012) (lf 2072701) (lf 2072701))) (node (node (lf 10773132750418941878276) (lf 117653516222492) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11953868501719538221060) (lf 8486511182484352008250) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025212121) (lf 990873288056471572) (lf 123710025212121) (lf 123710025212121)) (lf 3244315))) (node (node (node (lf 1384593) (lf 3227993) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 131953878499386) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 1130524463084568602) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389501005) (lf 990876586591518746) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 6862999537914772619308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 792710504258076684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056403) (lf 96762392444976) (lf 2056403) (lf 2056403))) (node (node (lf 10404368996933625331722) (lf 12482723868) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227823600260169882) (lf 9298086853637220974644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295962) (lf 8560289127390813863950) (lf 138553499295962) (lf 138553499295962)) (node (lf 1148555360443678942) (lf 8117540278809540624454) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100617059360931) (lf 1080990361923141660) (lf 100617059360931) (lf 100617059360931)) (node (lf 7896134315035445444742) (lf 8486466156383682871372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443580613) (lf 8560280123490093989908) (lf 16443580613) (lf 16443580613)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1135030259721961556) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 990874387568099350) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 138552290541646) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 122052435230780) (lf 14698602707) (lf 14698602707)) (node (lf 8523735119) (lf 999887084515196960) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 1106040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 9372080991117006307372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 8560145011103226118156) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 7969849224932702535736) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521685) (lf 927837185984806940) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325179) (lf 963870381587464246) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099727) (lf 7969714097152671875092) (lf 122610245099727) (lf 122610245099727)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 113261777895476) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1135024762164019286) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 8117288053041151606810) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849681) (lf 139652339056726) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726246480931749908) (lf 666609716033650700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161873) (lf 828752496758816804) (lf 7584161873) (lf 7584161873))) (node (node (lf 819738705199775878) (lf 98965107179572) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 7896125293534955274286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 8191029986742780477454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032761) (lf 990899676335603772) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100813465) (lf 102262634922012) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 1135007169977974838) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332689952801) (lf 8191147083631627206676) (lf 53332689952801) (lf 53332689952801)) (lf 3178773))) (node (node (node (lf 598041) (lf 3244369) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 9372081028500401651824) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 972862187813437466) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 3473791) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 16107110512) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 6789122472035066576908) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 990883183661121574) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 8926462036) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 1135002771931463726) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 78070694772750) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054703836) (lf 990896377800818750) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12148088997) (lf 138546787287068) (lf 12148088997) (lf 12148088997)) (node (lf 918844288368394372) (lf 9298239979323086733370) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709958095064) (lf 7969849205141493235732) (lf 123709958095064) (lf 123709958095064)) (lf 3211553))) (node (node (node (lf 1646761) (lf 3359067) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 113263388508236) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 90166597746724) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 8560280126788628873242) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 9297969755648862617644) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 8560081960708442816524) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007157) (lf 1044931877553012784) (lf 2007157) (lf 2007157))) (node (node (lf 119857170497674) (lf 14362001436) (lf 119857170497674) (lf 119857170497674)) (node (lf 33539064438813) (lf 9371927873127721943092) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 7010438369321756573716) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 990910671452045392) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486285992611741450374) (lf 138546787581980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 9298140910026889052236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906414757) (lf 8117288050842128351254) (lf 15906414757) (lf 15906414757)) (lf 3457325))))) (node (node (node (node (node (lf 155659) (lf 3260721) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9298239989218691383372) (lf 7047028807) (lf 7047028807)) (node (lf 134155989450916) (lf 747680006884605974) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 5033271307) (lf 3539291) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 990888681689284656) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941677) (lf 792721499374354464) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 1089620) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 837764096744439852) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048106303450790821912) (lf 8191183108030599725068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566517) (lf 8560172052492199690288) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236557) (lf 983068) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 9298239976024551850036) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 693635710502256660) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523817057) (lf 8191345279398627213400) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 11677630510) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 138546787582036) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8560145016600784257046) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3391851) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 15435874388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 1044953867785887832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194319) (lf 972865486348484640) (lf 16175194319) (lf 16175194319))) (node (node (lf 98966046916740) (lf 17046757502) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505339063) (lf 8264952088618760306734) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 8117540246923703418892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 8191327247407931654200) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237020685) (lf 1035926877187244060) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866551) (lf 963870383869182006) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479638) (lf 738671708118220820) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326217))) (node (node (node (lf 1171591) (lf 3211591) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 9372081016405773746266) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 7010510430214329516058) (lf 893027) (lf 893027))) (node (node (lf 9961593105863934074886) (lf 3219847) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030833297) (lf 138553095848026) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 7010438364923710062604) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 990882084149493796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 1080963975053443126) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 8265105211006091182126) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817037) (lf 7305631307199385174030) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 118753162035260) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1008918473160097820) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9298086856935755857978) (lf 13624729795) (lf 13624729795)) (node (lf 6510321745) (lf 7969822183543728963604) (lf 6510321745) (lf 6510321745)) (lf 3326229))) (node (node (node (lf 1384583) (lf 3490133) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 78071969841166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 7969849208440028119066) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 1105948) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 8117288045344570212364) (lf 135804653068487) (lf 135804653068487)) (node (lf 111830139851395718072385586) (lf 8560145025396877279270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 138547391594616) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 9297978767246163886132) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556701) (lf 8191237152325639897102) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 8191246189211708604484) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 1008926169741606940) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 927853681478058060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823844512) (lf 891794095449096212) (lf 123709823844512) (lf 123709823844512)) (lf 3195173)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 981897976518230094) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 7010591492808599076886) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 139651667968076) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298487312) (lf 138001460478012) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1957999) (lf 828750296393383968) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 9371927868729675431980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509721) (lf 990868890009960460) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007221) (lf 855785088431390776) (lf 2007221) (lf 2007221))) (node (node (lf 33537051025429) (lf 819749693805658140) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148527) (lf 9372080995515052818484) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932669026382) (lf 8191048004439824875540) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 8389533793))) (node (node (node (lf 106501) (lf 3522875) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 9298140915524447191126) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 999881586957221910) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 17046683732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076821) (lf 8117206980551277395980) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 8117540257918819696672) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 94567060668460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 100617327796375) (lf 7896026214343152943150) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 666610815545278478) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577781943) (lf 891817184522125372) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 927841584031383580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819308721) (lf 8486484158687564480566) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 7010510426915794632724) (lf 1843297) (lf 1843297)) (lf 3260685))) (node (node (node (lf 204807) (lf 3342663) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1080987063925211232) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 8117360110635189665818) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 15033368672) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 6789095450437302304780) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507124990128) (lf 8117360117232259432486) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 9298167915131978907694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718605909) (lf 8117315068041846112270) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 990910671452045372) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1144026463994478620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 882786895388966932) (lf 53332287299617) (lf 53332287299617)) (lf 3277079))) (node (node (node (lf 1384581) (lf 3490135) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 119859250413626) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 1130491477735243802) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126030764565676202) (lf 8191246166121964421146) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 11879456911) (lf 123154362794012) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 9297942734051098345516) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 738667310071709708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 855780690384879664) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 11677319196) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 9297996781644673400884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 1044913185855504398) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204310388959) (lf 990900775847329862) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88859811120685952419553286) (lf 1080987063388209180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023060679) (lf 1080976068271833164) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613417) (lf 1044916484390387732) (lf 16443613417) (lf 16443613417)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 11543707692) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1008926169741606996) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 891795194289553430) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624270987) (lf 3457383) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 123159127523406) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 118753900298300) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 87966299422752) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 16107233392) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 9298239971626505338924) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 7969849200743446724620) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147479) (lf 990893079265771576) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569883) (lf 94566053412892) (lf 51131384569883) (lf 51131384569883)) (node (lf 1432179320012849198) (lf 8043699250522946633782) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025162959) (lf 720657308266528788) (lf 123710025162959) (lf 123710025162959)) (lf 3416479))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 9371954913417183887446) (lf 14698504331) (lf 14698504331)) (node (lf 16175145191) (lf 720660606801412122) (lf 16175145191) (lf 16175145191))) (node (node (lf 774698310208405636) (lf 3473779) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849705) (lf 131955757547606) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632900) (lf 6789068428839538032652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 747687702123823140) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879251) (lf 1135002772535476270) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8264979110216524578862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 6124994650483552600078) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131113) (lf 999903577189630012) (lf 8121131113) (lf 8121131113))) (node (node (lf 1297089471455658008) (lf 1135007169977434140) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12752191664) (lf 9371954895824997842998) (lf 12752191664) (lf 12752191664)) (node (lf 53332690018385) (lf 792714903646765076) (lf 53332690018385) (lf 53332690018385)) (lf 3244303))) (node (node (node (lf 335889) (lf 3457359) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 117659958689846) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 9298240003512342544486) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 614443) (lf 8117396139432208695322) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3383707) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 15436021862) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 8117261023746805940236) (lf 135804653084887) (lf 135804653084887)) (node (lf 958547) (lf 8117396146029278461990) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 1144026464464650316) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 1080959576134516782) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 8560081961807954444302) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389500989) (lf 8191237178713918963774) (lf 8389500989) (lf 8389500989))) (node (node (lf 11611185315) (lf 119852807913500) (lf 11611185315) (lf 11611185315)) (node (lf 11953868503918762827780) (lf 8855446063959214129210) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123710025212065) (lf 999880487445430292) (lf 123710025212065) (lf 123710025212065)) (lf 3440925))) (node (node (node (lf 1646737) (lf 3277145) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907596) (lf 12483231802) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978770998050958) (lf 87967574491168) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389500973) (lf 1044919782925271066) (lf 8389500973) (lf 8389500973))) (node (node (lf 792721505079378060) (lf 11678048302) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 7231916387398939181068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 972874282441343024) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 13690830876) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504365) (lf 1035926877187506228) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520908) (lf 6124994653782087483412) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1148555360443678910) (lf 8191327255104513048646) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875298467) (lf 1135033558256893980) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 8855401037858544992332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580581) (lf 7010456384819777716246) (lf 16443580581) (lf 16443580581)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 100067235512366) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1144037459110920276) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 999881586957058070) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 139651802185806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 138003608223804) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 1044923081459990560) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 16912449541) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 6715425586424339398702) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189211) (lf 8117459182130410602508) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800631) (lf 8117423177522647384120) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477261) (lf 1080959575597105180) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819292335) (lf 981884780365381686) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612375) (lf 8117288049742616723476) (lf 140202699612375) (lf 140202699612375)) (lf 3211529))) (node (node (node (lf 122887) (lf 3260741) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 12080283700) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 8191075029336124031002) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 123159932829786) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 7969660049559096819724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 7969822192339821985828) (lf 7584161841) (lf 7584161841))) (node (node (lf 963853893275631750) (lf 1135006071070359604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653868811560468630) (lf 8265060175009817395246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 693632411967373326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8120901689) (lf 108857020432444) (lf 8120901689) (lf 8120901689))) (node (node (lf 15100813457) (lf 1135009369000722460) (lf 15100813457) (lf 15100813457)) (node (lf 12349472928) (lf 1144014369366933558) (lf 12349472928) (lf 12349472928)) (node (lf 6510338081) (lf 8560081965106489327636) (lf 6510338081) (lf 6510338081)) (lf 3195157))) (node (node (node (lf 598057) (lf 3260753) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 131953610063926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1144052852273938552) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 990876586591354906) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3506559) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 138554572243056) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 720652910220017676) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 1044926379994873894) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 138547391594580) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 1144009971320422446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555702301) (lf 990869989521588238) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105000128748) (lf 8117540274411494113342) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12148121765) (lf 1008923970718318620) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 8117423157731438084116) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244321))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 13690896460) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 91266109374502) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 6789140497428692369440) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 828739301277106188) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389599349) (lf 8117423173124600873008) (lf 8389599349) (lf 8389599349))) (node (node (lf 119859250946194) (lf 14630469660) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860077) (lf 8855446060660679245876) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 8117243013746342936596) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523849849) (lf 999917870841004112) (lf 8523849849) (lf 8523849849))) (node (node (lf 8486322021408760414342) (lf 139646433427484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9371927886321861476428) (lf 1646665) (lf 1646665)) (node (lf 16443285669) (lf 6789140491931134230550) (lf 16443285669) (lf 16443285669)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p31575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4240fe833e99c333846cc81a71d4537a66f68d3508be37a2871c04900960cfa870c01d003e05f286ed0dd21bf15942aa8c18a1bb27742a689eaa1b717a434d872303ce1842412c2c504f51e6e3cd882491d30e1c47447fd915e1ff286cc4251f25435e7198d93031a336a86ac6a708f13e7611b8f9ca1a70aac14350d18d4e1b3a867c6a30d95433624d85870a45215e4578856a197432466f818d1c6d43260c2819919a1431e26886faa18b1d2c11b838f06bd430e33386cea183200c4154fbd9f7a1b9a857d0af00c102be03090af015d42fe3528776a17b1a8c31150bb8d520aec36547a191761e8403047e390c206d441a87e2a12312448488060a12b018484a81cea173058403f4291852207f285bc8710f9323143e448cd912e220a459c8cd11661b9a85ac1b5213f427c3e650b390e61efe46387bea16342840dd50af8f561e7a856c7df037542ae2a485530a9e2fb2854c0fb025d151e2a38c010a9a30722a3c5450a8e2fc2853c81d100942961f18a9c902b22fc40a48b5917e22d43734875917621d2851c7db0f6723143d950a190ea427e45d87dea13b225c415509b871e2f02811c7210996408c30747ab918e1eaa84cc16d01ea01fa84bc16d077d218e43184baa12b1f9c3cf5093904e204a3d1c0610f4621da848c7a111762172847c16f00fd423615d83bc910b1d443a9817e83031c742c3849b0a462214447882d11be0d8c328876c82ff0604010817ea1170b2c164807ea11308d41bf8362a10f1aa4152508586c641ec2945083867e0cdc0848161027d420610781cea0ff14fc33784a50946090411e802ca0fb0b9c1729034a07b1d3c359903ca0f720bc41b8886a0f31d3c39386ab0eed417682e877690d722fc4355077906e20ba83ac817112f22bc44b501d8e960e4480e50739f6e2322812c5e9204941c607780cca0df0f8c307506d8cfa1d7a222c55f0cf2029c222506b8ea60b7c1cc8374a03f0b7c80f5069883a01fa7d7c7530ec21d8c3768faea0cf1f84832c7a300c1207645d881ca0c7089c322506190f2208644588208ff71d4c1d4877a8f371e6c3fd505f8cfe1b2227ac7530d4a13d282ec6f306d9416e35486ce915722ac32c50598d4a1dd282bc4312089415635482a0a0a715b43b086eb0a7140de3a986f905ca0b9c81b854091971c145bc47978f2e232a828c753048a0e6c1b8504f848a19ba826d0350cdd21f646b887ca09701dc03d81c0a0931a9c36450478d4a1dea28ac10902891446288807b0a2913d61ce877a89df13d437884ee836f06140db50458d4e19ba821c433085e00b2309c5e90c25410635683f30e5a189281fc7290ee940f61d4877687570eac3bb503b8442086c3015039837a0d541dc48a78cb20a1c45388cd0ffd22963ad86591192235c45247998f32221243fc8cd10fd40de21a802ca06b10b4214802c91b3236443f5033805205f2818c38d1f6540be44a88da9f4b15c47d2502d8d1a3faa815c245054940a64008895917e2252813c237050d3e5e7cb8658a04b0f8c3095023912e22bc43650218cb2220c45788aaa03f199c331839906d93ec67d8876ca03b0b541af501b846e0b541b3501982c604f280bc49709953c3636186bd1e19405643e88d71191200e4578802a02707ec35781fea023012c0fd86af1f9d048601b90030241403e1a68061103e1e8e45687a2a01b0b8c37d810d06710c3e1e183f6852b012c30a829503f90c1618286ed061d402e025821d052207ea0dbc15101fa046c0db90098f7e231c3ee5007893a14ea802c0df0365400e08381050df502a602b8053010a02a2800c2d906d93ffe09e8731027d02de35480bf016e19fc04882470cdd3ff616b83389f1f1cbc7c74ffb8de61be427644cf899e135c37d4ff98072059c03f44e78c361064273461d8c3a19ba7fbc1c503c23fd638783089fe701341e3842707e93fc6025823b047a07f27f7c469078e0fd27f6c1c904993fae3a9823f0cdd3fa60b7841f1fc93f9e35684270cdd139e02584e69fcb012c10f807e9fc7040c0904fe182f605f41b585370cdd3f7e081816702413f7611d868d1fb710ac33744e783fe00ac1fc44e189ce138437d4fd9809a106403f4ead8d7e1b0c7564fd782060bfc0904fd59fa602e434682729fa700dc05b47e7918e1f9a7e5c04b1f953f3e10d8fce9fa30ec41da8eee9f9f012c0e281fe9f9b0a440024fcb83fe006403f400580960874100400180160014000806107ca1e74422c8c510893f263a28fc70a4a0d8443e86d90f3623243ad4fc78e8a2094416879b0f32232444285230a4a1b5c325875a9f8b1acc1d187769f871d34341870b0ebd3f067df875b11921e6c41288b106be19543734fbf8c8e1934373835f1f7b22d445f88289f7704040934fa38ea2164c7d14fb980e6144a7dbc8d7104923663cb88d8888b11f421084449f233e442a04fb59e5a342421f8f309f671d4c11f837084c319e41304fb19f3e0d8a7d7c66106d93eb634485729f570b641864fa98e621bea7d3c751085614fa3b2c74d0d1210ac3b286eb0a7d3e9634487629f4710c429c4fa18ea212742ce84310a813e7e46c8827919a209a130c0a704c13e76169835e9f3710743224f998f66231442c4f97919a229a7cac2d506c93e4e3a484990a9e148246ac8d711a93e4625184a500593e3e35781f90c49) (ReplayFast.packedGroup 6 0xc228c2c15f0279456624b9158a307077c3438608a3032234414517f847e0db28bec2d90df545ee04a80d2a2f308fc8005177811e3f4a885c42b22151f662b585e2835b1f640d6517587e611c28b9c7270d561dd28b8c39b228145be38488b4a2db20dc42e516b838e07828b4c86711a5459e1e183f4a2cb21bc373512d8ae244b28b1c41f0c41458611081faa2bf04247ff515d870e1d6a8adc3d1108601828acc4fd0995455e3418762a2ab3efc23a51538d0a0f6c30051518f321b9a897c683225d453e04980ca914b1084452514d8212452e0b0813ca29308b43224243854a0a9c12181fea28f126c27e8f93228b132c4358880901320243cf514382ce04928a0c24506d944fe89b8524a27b0b4c1b0513b8126034a7c5c79f10120aba795c73f0e763caa793cf8b1e4d44e60ef8306a26f40543ad51358cee1d6a899c0130f6944c609887c90f2944be3858600a25b1a243ae512b812641c2894c0930199449e2138470a24b0ae415a807ea2471acc81f51218746447e359877aa23b1a242b7875ca2371ca47e25119886215b429c511790ae220a88ac6890ebd444e358903e9f171cf47c551118d121d8a887c4d50a31443624d855308461482885c56b0a714426358859b0ee922963a2823707022292883c215201d43fe24c90e7884a1482866c2c3057e01fa25bc4b72193219444050a98f323e4a844c4ef09da128409e50858b22127429c508381ea0702840c23706cd41fe1158644a0df1ac43ba485590aa21ac265505d81de0342829c233114511ce3328472a0470f0c1fc501b9102148a7fbcf97112502be01780ae9faf1d4483f4fd58e9642127e0c7451f813efe02390fe9b330b8c6cc4f9d8bd2408a7cad0e3210506063a581808243059409040b7806e02da7c8c7511f21235e01d8ff6918f00dc7ea46498c923efa462c72120dd22fe3a89052917b1d3c82e43ab8e9e0eaa45dc19d21cd22e60cd90c8916f1d2c7ce48b1808242a2412c68110490a460258290915f1d1c86648ad8e964222455c033210122a61c7901a825300dc094489f82ce3f5a1b1c74b06c5046e018811a8c1f17a430741d1806607420e9c03303a5073e01981ce87a700d41e943d1806a0f421eac03507a902b601780ac815700bc0554131808204c2097c041025d04d6020813482670104099412d808204b208fc031023d030e01f80c2818b00fc06240c7807e031a0f5c04303d507b602181ec83d3010c0f441f1808607c21ebc03507ad075601981d483df010c0f7411d80620472448c74b1f290f9e02283e687d301141f443e5808a0f921f5c04507d518462f486108f4b235c3d2488f91ae224241fc8ad107d1fd645687f48fd322b43f447af915a1eba42fc8ad113d201e45688068f7322b43dc484b915a217a424c8ad109520f645d883c8fe722ec3f947cd91761f323e0c8bb0f8120de45d8848902320dc408486f911e21ba433c88f10cd1f6644787d8914722bc455488d917e22f2406c8bf1019219645f8864906b20d44464843906a210a450c835114521ee41a887a90c320d4430484f906a213a445c88b114120ce44588329063222c4184809911620223fbc88b0fed1fae44587ea8027231c009483b918e20ea3c9c8c50f251fbe46287ee8dcf22e437347a7916e1b9a3d2c8b10dcd1966454865880c31e9c030479f8f4a01823cec79f00c11e563ce806080271e540094fb187261a7c3a38173046e3ec2417c82f106e4416470876c86bf1d2c1af43678e960d9a1b0c74b06c10d963a583648eb71d143ad476d8e8e1db2292c7490a4914a63a485288a431d2429045238e92148a293c7490a4d43be02390eea1bb1a0486e50198092406285fc74f217d41c60239070a20719fc86850478e9e411a836c74d20d941663a790588ff71acc3fd503f8e9e40fa7ffc0491ffd0a5610e8294a023086c80850138096404a187c04d061d145602485149f4b1d347d250078ea2401a800c75320013fbe0268fee9fbf00e47ef44e78442139a7f1c0391fc53f163a78fc483f7012c0fd41fd809607f20ffc04b03fd080e025820287f301341fc43fd809a0ff21fbc04d07ed0fd602683f487f701341fd47798e9e1de23bbc74f0eed1dee3a7877a8eeb1d3c3ba477d8e9e1df2100c04b040114f63a8853c8a771d4429d43758ea60dd22a0c7510a8114e63a885388a7f1d4429f47658ade1d923b0c74d0ec102f601b80bc817300dc05c41278072049a091c0390245033e02380ce81a7011c0694fbb80723eea09fc049027d05060248140828b01240a241438092050a068c04701a1032e02380ca819b011c06640bb806e02ea05fc037017d049601c8124827b012409e5101807204a20f0c03b03c10f7601e83dc86db1d4c1b6436f8ea60dba1b8c75306e10dce3a983728ec71d343b1475f8e9a1d7a3aec74d0eb92f4e3a28bd28f271e4c00950ff8196025487ec0970cdd43ee2ca817ea1f314bc0bf43c987f20f2437d50f78496092437d90f5893e12840164f479e8e3a5c2e68e989e8f174c2e88f46a1e73b3477683171c1543c61e584390042129a877c097019943b6146828b066d2f4e3a4874b17a543ae54e858b157543a602684eea1bb0b1c8684ea39a32377c0cc8ea297e3105c20d83cc939b43744e68bf10aa22ff2873c1850332335a872c6a7084e11da6ccd0e3004e)) (q (ReplayFast.packedGroup 6 0x5a428d531582ba0404091531380f2076c880509583864252988c01d00c602e2987d3010245033e04580cea61b05bc20b851aa6171f3c097530982ca4402983c103024d4c1606b9064a6073edc4055301804202e297fc14b025d4bf641f87cea5f7195c29352f9844e09d2163c2c70d9d0b06160822d0d954bde0b39100a5b71e8496d480990120ab28d7c70f235d1e8e3d18504a5eb45b424552f38cb6198415252f1880a0f0425883e90a0e4bbe4248876a5db1a1c30052eb8f7e047a974c16325cf1374972c4170a2d4b8e41f8876a5c3187c0ff52df886211da275c4e509d61bea96ec7dd0f7e046a96dc7df03714b6610f81fea5af07140f052d581e63f4a969c2851d9933c616f872f06713316678831919894b46172824906d9458631291610c414b3e30482270c013ade7608eb7063238020bcc17923554b36076914ea59710ac2b5853ca06f1be481b52c98cda09241258f90a58f126c29452c58d4a4af2961c67d23a11b4e84586d18da6196c36848c58bd22312960c15f027d4afe35e8464a57b0e743bb488f911e232295dc39d0ef140de2a08437206d4ae624e84eca15b1e8485652b7811a0dc28f2c75323c94ad62c89006a56707f419b52b1886211c2957c59122154ab616e900306194aae16f836ca55318dc35186c8a54f143c2f252a58d4a40fa951c59922e51e9e45187a6a543166c8b9529f8b2a1dd294ec3e31f394a6e16b86faa53308d41af52978d12474294ac72f0df54a4e0e281faa5231bcc183528d85b24a32947c42b08a14a367d5830702ce048a945c1df25131a1c13951af8d0e46ba911c195246504de0138021026e488a943d00324e9481e1fc83f51fe6481a942c10d02161bea941c08b01d63f4c05c922f0196109c35a92588f77213c3dd528181ba02ac3d6883708be0f9293fc6af054149060b19240a4fb12c493dc0fb023d116632d866508a9114e22c865f08a549e622784490cdd1f8e07387e3091549de08d834910421f1292bc4010782047492b83d0a4eb059409152738d0e180a938c60d03d60fac42787f8a4df00bc07187948c2f185c26d83f8a4d3037c017804101f61e743df9268a4db19843368456a4d705ac0769068a4d3066408e526781fa061408e50b1a1621412932c2ff0249498e33d8644a4c31c3c304413380be016c22f83e50266497e42787d288f312c41e083d088e711cc23c525d8c8a146603c8518801b04b400681e8a4b7196c3328456a4b31a348e5525790861f1a92ac16d0a31494e20387a0a4a31cac3bc41f98e5e1abc0fc8622867b197c3368272866b0cf43798334a49f055407d84c70261493644b87a6a4970b8c16e835aa493043c37d524781f60472922c5f72005490e26d8516a483137409f523f8206048a91ec0fd031a0472444c7b9111148ee04680b8a47302640be523783a607b43f787e4a46b1fac3e252338106031405587ab0f6947ce8f980aaa4630bc408d87c30f5e1fa4055800903a51f56032806d00f208ec12381e105ba00b20bac0ff02ea04bc3e687d4a45f022c07580cca45b070c0e95069807a41a2007d06500c21f3c4278131001e0f92915c49d09e148a616a8fc0a44f03fc0964f0381120312247c40f08123c0a244c48900b2123a912c4af0239488e87a84f0a4431c547e05023882a408a90fc1c3039d487630091532045486e0b49100a43305b4289921780ee070290ad1e1047e1bb41b9521387120982908c78313f1483e07880bea41b057c0a1520b81da0342904c7bf0f95481e356866ea40b024c0be52038d3e1db2900c80d05ed47fe3308372a3fb046417b51b58e0a46d281ec3a9048a40f43798374a3f70b7c1cc836ea3f30e2489a51f78b3e15d289ac7052269479e16f83a723ce47a28fac36f06e21bcc3338776a3e71ebc3e151f1848a0dd28f7c119097947b608884a7004a05f28c6c3a9231930866108c130a0630e2610c4ff09f6308287bd0f706d947ae084813e9b3336640fe802302f947a639583a70eed479e3338374a3cb0b7c37d51e380e6048a8f0c68b0ebd477e16f839906d9477608c89faa3b70b4445a51d98dbe1db28ebc37b116d47561cc83510771464e1ce919123261d7a1d5c72b0d660eaa8e9c71511694746386875e8c9b19343ad51cf84760a928e6c70f0df5472e11d866ea393126429151c783be0c328e2c4250d42119a8e1c8d90a494706821866ea2731c3c89c51a1870205cc8d0518f8ef21dec379918ea2eb1ab48ba51bf8d0a1c3c30051bd8ca614828d6c7070cee46b28ddc62721b546e61c68778a3670e748d9877a830305cc0c051b7873646a28aec70722b946d633a875a84bb19dc1c4825ca367199c80051b182ba04f28d7c1df0c0541d639181e721b641d418d51ad870a1d6a62dc5e90e4622d2629c7830f1a316a627cc4f0f1a1dfc6294c4f98b61e0c62750538d42414a8d5c24b06e146a61229000a34f1bfc3828c20a0cf419c0d951a58f421eda8d1c65522a10d8616a8360a3433f1c1b0519f82c6050a8ced19d170e0de45ee519d870e0e045b6519b884e16928ccc21f0401465e03a8079038146563138602a327196c33088bca3231ba43768777231f199c1b64b57969a2d5c3c68b58a31b1acc12288bca317462c1c38383162d462e5c3838915f146260f38ed8a14f0dac33742b18692429c158518785b2) (ReplayFast.packedGroup 6 0xa4191872f06561cc4766820d1dfa4f0477b85fb1de6131c09887cb0f7e20ec31682e905fe36d493e93bf8bf23bc2316c05f0bf23bc41e083d5096217fe97b8db48bf710641fc432385c60c4423c8e0b00b6015c10280f9003e005c0138c85277e3bf41068ecd06464f2c37d85fb0e1617fc77893d3098204c43e787c910921f6c9ea816f0c5a13dc20b930d00fe4f5e2d781bf18b306e4743462d89823bf41068ecd00be081426a8ef307820fa4305862d0c5607f41dd85d91f8a42ec6278c58a7ab1f4c43d84c1190a1bec02f805b1dee4f5477c84ad0e76141a9e9cc8505c64efc9e586fb0bfe3bc477e820d1d9a0c8c18884791c16017c02d80f927a63bdc09685ff1de21c2c02f87cb10764f5477c84ad07ae10f477a53d58fa621ec3e5883b08f2382c02f805b265236d408984b107ae10ec2bc857b0a5e16bc77d84c50a094f4e0b785110a2e105c77a8ef3078204b43e5883b07a610f477c85db07754f4677d85d91d0d4f3e1e9843b087e48ec67a53cb9dfa0c4423c8e0b00b6081407c80270dd6041c25081111b6a392c09687cb0f9e1efc42580a91dee4f2c9e682e9023614440c281911d0e176c77c53cda5da07829e5c16f00be015c014841b0a260f742d7843b1dea1af424940a980b611e470580f9025a1f2c3df802101520ba493e811b1de206140c88e8727923be2054c05b08f2382c07c812d0f921f6c3e587ab00ae0814010802703c2093c3438601241212bc77c80a91d0e06140da93c78b9e3bd2054d3c901524f1a9e4c18d278f4f1467a520980b611e470580f9025a1f2c3df80212412499c91e81911d0e33d477c93c581e24f0e22580b8a77f0b8c18884791c16017c02d80f9004232149228db50bee17e437d8ef109420444725812d0f961efc41d93c11dee12c4933923d07ae4efc74353c182de4bae20f851688f3321423c92eb1dda0ca41968ecd041a081c77e93ad1d714bae23c8c850416084410c8ecd1d723bf419993ac88f34bac776816108f14efe67a93bd88764ee607880b8a76f21141f493b38982050a23cc20525d63bb423c835aa5d708140138c850416084410c8ecd1d723bf40ff8619275911e69dc8efd08f2321497583290e5e3b349d682071d714bae0b08479021a32149758ecd040e4edc75c52eb85d204046da81091c96016c02b80f925d64ecc7435391a7223542975c20502c204049dc8efd08f2186c7798027202607ec30582e91b6a017c02d80f90042007c00b83b1277a03b4066926b02863fa422d8ef109823bdc1f584b125d6211a9dec27d020236d40848e4b00b6015c07c80211aa2473c99587b70f82046c0c68cf5277703c47e953b988f204346428213041a086475c8ecd1dda0ca40b093b785f21cb40a14479840a009c23c8efd041a086476693211dd911e664284790e1e4a129dac0cd1aa111e617481011b6a0424725810b040a03e400f8017004e1ba4184830d02c20cb40ff8ecd08f201fc32285f3276a3a1c07680f11fa2354467a86cf050a0634354896ea76b016c02b93b3830a046c3df87dd036511e602f805b01f2008403b8419083e10747798ef51dee3bc4258811f0f8620fc23c93b1887610fc9d7c0b919e94eb62fb9284a75707fc76653a989624e9e1ee8ef0a39b0b5c8e64889878610541ee458f81ba11842d8851f018a22242c753a581c610fc05553a3810a02aa9d0c40307c94e7e5698ad1273b1dfc56750b5829642d4097539b90421f42991cacd15ba1e3456f52098292482499153998b4a169c35893978e561dda919c0d7087e11849195395883601fa9c9c08301ae03129c8c29d1ddd4e3e105834ca71b105c1fa538ba50635429c4c0fb008200c474380752712047c17481b90fb61f7c3e487a126460c441a1835b1dd94e263df87dd03714e1e04580eb01714e1626483e4a707040409f5381864e0c7c37d537f844e3f629bec51f032a25fa9bdc927124a01fa9bcc6b10ef54dde3b58ae0a6eb002c05553738416081c77682ff1d714dc604688c6a6df040c99c5253808a494a9b6c017003e01fa180d00302450be618082f90df54dae201845d09154da603980770a354d9e0209066a6cb22cc4498612a6c7112c1ee515b808a0f048ad5361824a0bec18186faa6bf1ab4311526782a2499a9aec08f012219ba830d061069d4d6e23080c4a5af086c96b535988be031298fc031263d4d5e0188155081e4c7a9aac3c10c1a0f9a056c083087e02b2163c681058d4d4e0b191eaa6a303ac7e95113806e03c403f50499076211a3bec6b10ef92fae2d19112939b19ec82449c5939a4d3c5f585670ac627125f5d34f13ae15a45f5534f8aae153c2a989c2851f0a3c14c866ea69b03f40c884b524ad4d2e1ff8077107211e421d80b8a693131c097534781fa0bc408d534584aa02b22e2c5c5033a42c625790b0a143428428253438bae07029a0c79f10420d2299fc14b01fe42d4096446b88d643ba99ec10920314cee108831506914ce60b48122a66f11bc1fa4fb980ee3ee299ac20724594cce2379128a413482408e52db81ca4b6a998c19d201306d4804811ca65f10542379166a65b00d42059064a6570224061532986064bda45cc8b91962062465c532785de054c08d532582924c8e07d812ca6430ca40ff531fa0ca1f0c08e531d81d64c6e04580caa63300ec01b8278a62f))) (q (q (ReplayFast.packedGroup 6 0x130428b5097862204ac0b78eed21e60c540ff81fb1dde182c14e83e71aa2117c77a501388024efa099cdb502920104018805302663bdc20f85f91de20f0484f909709923bec809806110860f5425a8ef90baa1442809c01f002e404a84bc479083e010402980f9003e005c09887cf20ca035484b807ea13f107c020805301f2007c00b84c102621f3c832901381aa01fc61cc16d18673a1c316c0e71de911e620f804100a603e40b7936d278203542609130836f497c1f44133836e4efa054c1490082014c010841d1dea3bc4937934b19e9014e02f84791c1602a477682191dfa014c20c841f083a3bcc77b8ef1026636d43168343036d04ce23c8e0b01523bb410c8efd00a61064779841f1dee131c20e8ef107823bd403b82111d72082c766805f00b6081407c8021004e3214922861903fe0c4409887cf026621246a883e508b6033230ac5cf0371014e0548eed04323bf41088eb904163b3423c8e0b00be016c02b820501f2009c0148c8500a6040c08392451c961ba430c861503fe09f4188873107f217e47798ef1078204b43e587cf10761ee41e9932b087635449c3834799ea10fc77a405381523bb410c8efd04223ae41058ecd040a009c2f980530bfa1b3c32241b789620f0492792fd07a9014e0548eed04223ae410c8efd0bf23bc46da820b1d9a11e4705805b0c16186c77980531dee18b4263834725e1014e0548eed04223ae410c8efd0bf23bc41058ecd0c363bcc1e086190c1617dc6da84791c16015c0298c851866145c288816d0b5e3a1c61c86fb022206da61cc0a91dda11e4705805700a6043c0dbce4b030a4cfc1a181b6986711e4705805f00b603e426083e9109e1f4c0974c1382da444a317c2dd1fe9187629785748c2b009c0fd81fd05c64a522ffc26724f202e22fec61503fa1aa4322432380e602e2054c4791c16016c02b820501f202a4779909f05d20b742fe83231b6a187418685f91de218b477b816f2782107c260851b26da16bc0df85fe8c5b0f0402f805b24fa12c43e1883f07a91876387909e864717f484f82dd064608140138c85020e0c0c9b986fb1d9a18640ff45fd804e0c8c054861d040a3bf41068ecd03fe1cb4305909f05ba11e437882131d720bfc0898db50dd23bcc705805f00b6015c01081df0bfa3bc430083c10d0a19ec3168ef702de145c28880770b5e3bd405d93cf19ea20ec21f87dd10b606e49b593d08c5b016c26392f1096218bc60945fd9dfa084c75c8027064602a430e8205041a3b340ff872d20263bcc23c8e0b0bfa18b420d8ef50d9a3bdc263873b0d7a30e2316c323004e02a430e82051dfa083476681ff04263ae484f81df241217f4396860b05fe36d40fd82e91de611e4705805f00b6015c07c80290a2e0f749b68ef70876131c6198e870c5a33d422585c51df130ce77e81bf0e763f0c85d8c3318721e3c61e462d898e18b40cc83e90236002c8f95209804e0c8c05482051dfa083476681ff0c16427c23c82131d720bfc6da82e91de6382c02f805b00ae03e4014807b00e605bc0b583dd1dee3a1c21d84c7229233d40cc811b0f7a1f0c42287af26ea0fa28a4c0211fa5427e054909ea1434b8c282509f88f2382c77982050646187c77b805b00ae03e41ad816b1d0e4f1c0dc87db17971f249a4462d908a427a30fc16f06b518761028efd041a3b340ff90130c41128630d81fe83cb4b740da40a9a29218746da862d1dee0c8c102801703ca3a1c0b583b11fa2492c1ad830d01523b341068efd1fb217e40df8ef11dea12c42e68aa4815308140138c8503fe07ec30d861f20f246dc77e86fb0e7612840888e4b0152428477884b117960e4461450a1882a22248b391031dea1f5635e8adc8c3b0c8c1028027190a059c801835b26e64b8476641e5a29218b477b8323040a008400f8017004e00a464281e521ea48248508ecd03fe07ec30d872d1dfa1bec109924b05ba3ae40f093cd0faa1a1c1ee8277088e1872850c62d1dee0794260805f00b6015c10682071dfa3ae42fc8ef10962174485081b8a413081420c83ef1dfa07fc1068ecc83cb0c8c23c8e0b00b6015c10293c703721f6c3ee87c90f7e079403d841506b63bc4174927ca29318b477b832300b6015c102870f06b601ec0b3816b1b6a3a1c904914903cb11e470580f903ca3bec26292fe83cb00a41fa845b08f2382c02d8057040a03e401393371aa23bd42e7812d03721f6c3d980c704fa07940fd8ecca4133bdc23c8e0b00b6015c26088b122931f2484fc7db0ba206e2316c4791c16016c02b820501f2007c00b816f082e4c3403f85170b5e06fc26085ff9d0e4bfc2f7d09f03710c8e010801f002e009c0148c8505c60c8c75c820704263b3477e832b0bfe186c20c83f70bf643d437d91490bde43422ffcef306463ae41038ecd0656084c77e82e3062211e4705805f00b6081407c8021003e005c0138c850bfe107c9e084c121ea04c437d87cf0bea212477883c107d2182c0fe926320b619122ffcef31dee03e423c8e0b0622016c26381310f9620ec3d583231d72081c766832b04263bf4171862d24123bc41e085ff00be4f4e25883d4a413015c0148c85083a0f742fa843b20061bec6da81111c9648242578ef92797112c67a92ad831a4e8a316c3231d72081c766832b190a1c3c9564323862211e4705805b01f2) (ReplayFast.packedGroup 6 0x21e9ab8ef4801f02a405280bb1d7236d4018805301f2007c0148c83190232140078ef702aa12c425984a91de210741ee85f508763bd4071840f20ca1e743d080af0f861eac42e825b04a2046c05582f105d6021404180871dda392c6a88111021e49ac37d8e870e22173c3d384930d26122a054c0411866382a007c0a501763ae46da8029083e02a477c84b51de217d41ee843b083e029405d8eb91b6a014c07c8c850bf6382c0a4800f02da05bc7438eed01be48c2007cdb5190a107c2fd8e0b029210ec05280bb1d72008400f8017004e4db428b80d521ea3bd400786fb021e492c7258eed010a47cc9a3400f898236d47058149008202ec0188053004e1bcc26d872d09ae1cc41868ef303fe3bec30f840321e6117400745fb82c617be942848f89be145a054c41f190a02a470581630a2e146c30c92e909be13642d78e871de64a1477d8ef502a217d422e84031de210fc3f141d58f8a20841a740a98292107c01880f90c323a1c06f81d502360bc4776816f0a3602a42d785ee83ab010420f805301f21ef43e187c920ca02a427381179de6100c77a40a98c323a1c28b84c125fd029605d8eb91b6a029408b811903aa123c67a818d034e392c77c81090222043c70580a90bf63bdc30cc5db02da146a2fdc0410062014c0138029190a12c47788ef50bea038c20786fb20ca1e743e787e7266a3b3430c81ff06221cc492785fb1de5123e010801f01e202e413d8ef7096212bc778844b1df109ee20f8c1283ab045c018805301f200a47438185033206747258cf51df204243168e0b008202a40e78ef726c63bc477a840920ca1f843e792ff098214442d781b8839f12c49d4844b1de1029605d8eb91b6a404c9038e0b014a3a1c0cc819d19ea3be40e78ef70c5a09ec0a480410062014c83287e1278e06e20e7ce87029200c4029802100524d8c77881d51de6123c05c8073039d123e200843b0c5a456a0eac14901f2073c273816f0f963bb43df82f1023d073e01493631de205249b6851b01aa16bc77a8409271102966da9013240e382c05d8eb9039e392c2478cf5034e3be4052936d03aa495c77b41d59dea03540a480410062014c07c8029081e41943e1811f05e23bb42e687a3098213142638efb1de6175c29783f9076241e42d340a59b6a02ec80992071c16123c67a814900823ae4018805301f205b40b58ef71dda0bc408f87c30fd2075402980a520ca09ee2078ef484e309c4330827a891f052475c805301f2008400f8027222603c47e9816d02d6231c1278ef71dda08ec178811f0f7a1f0c3e487e9243e3b340fd8ff10622186c9278ef2839f481c705814900a6008400f818d032233d477c911301e23f4c05c93c902da05ac127843b1dea3bc477b8eed091e0bc493e87c30fd220fc0e7801107a1481e00f81091c9606140c68e8719ea057c889501380ee0ffc20c841f083a3bcc77a8ef71de2055405482f91c1502a620f8ef7083a3bc420c8ef307823bd41ff80770042131c0548845274211e622d845f27690be60188053004232140848e4b031a33d494180b91aa210ec94a40bb9b6a00c40298021003e321405d8e0b0212392c17c84791d0e057c809925f240e06340c88cf51df2444c078928301724f2420c8d5108763bd47788ef3252b03748ad525f82be17e477884b1096a3bdc77c841f24af176c28d52079b6a02ec7059013186611e4743815f05f2014c07c8021002e17e498f8ef101aa3f647798ef524ae038c21d93aea02732140aa81531dee3bb49d6900989be4f02619c027005201140218c331de63b3409d84190c360fe223cd3bf08f23bd261cd38b19e930ce02280431de6128476644798176382c0848e4b1b6a30cc77b8163083e11e2619c0e7030a054407c84b10b9e402223cc0bb1c16321428b84df27590be62fc81331de102ee2fc8ef1017604ce2048ef4817704cc77985f91de210646da8149008200c4029801f004e00a405d8617186601cc06a87950f421f243d682f9068e3a1c88980ed19ea3bd46a880ad049e18bc0f042f98042007c00b8027190a11e49e0831121ea0be41ad4c33829201040188053002e3f6427387cf18724192273c16d1d0e05bc1a3c0f902564bfc09684c10622139c87940bb82663bcc2fc8ef1083236d40138ef7096202ec0f08c331dda404c2f984b108320524020803100a603e40108029190a0d1c1eb88391076210c3e488730f3a1f1c93e909704ce02e490384c102620d142835097a41233d21a3c021087602e41a3501389620524020803100a603e400f80d50f2a018483287c910f6210c3e183d724fa49147438ef5025a173c1a2850a98670524020803100a630cc3ca80610f92210c1eb843b202601cc84b524580e6444c1a35097829203e4096831106b5404e0a480530042005c7ec80b902d633d49348e869867005c06a8fd902d630ca05dc5f71b6a04cc77985f91de212c40a480410062014c010801705d20b740ef927d06121f0c41f906507ae035421d8fd9017605ac67a80df1d0d04ce6da901302663bdc84b93bea413038c77a5097829203e41e084b107aa2f2c41c4133a02604cc6da841f0bf23bc484b9131862204ac00f8017004e035403f816f02da3bb48798e87062a07ec06c9390a12f0f0420f8149008200c402980270f2a1e8442287df212e4db49eb851aa13f)) (q (ReplayFast.packedGroup 6 0x41400f8029190a059477a80c726da444c67a80bb0822102420784031dfa3bc477b8ef3026317d430b86fa8177040c72581011c1603b46a88085005e0354020805301763bcc22f935902621edc77c87a1029e0bac77b40bb8206392c0808e0b005e010402980f9005202ec77b814f0f2a1ecc3e48f03025e0c0e22d84c107e902ee0818e4b01763bec23081311df20bae2ed93168263110491140c78262031c77b841f1dfa0bac39e8eec85d700840638ef708363bc477a80772762105c77983c1083e3bf41ff8001020e04140298027190a4c2417482ff06063ae437d83d310821fac44593351d9a0cac14e86bd0c6104c60638ef7083e3bf477a86d10fa9031e1ff80771dea00040b281011c160104029814f018e3bcc20c84151dfa3bc401a8131098a3bec247906510ee1cec0e085af0bae142c2568ef8826300d40808e0b029e010402980f9025e1f3c0559064818f00040808e0b029e3bd407c80c700062f2c0808e0b029e0ffc17540c780023bd426b8ef1083a3bf40808e0b098e053c1ff80770082014c010813110e249bc67a93c31df2170406344d78202382c26383ff00ee00841e084d7108a11e41f244d7806a0404705814f05d701040298c8505d504c600081011c1603e401388450f920fa409884b386220a72254c43b2745124e25884af1de23be420a81cf212d123e77a80e301ba33d46a8848d88de48ba1f0c11d2166141a1ebc84f00c10d1e3ca87c911610a76305860d2755031e39d850881573214071829c810f4194007c0dd1de900060078efd00023bdc77a86d10e761f52000c087001e3bf46da803100a603e40138029190a000474380ab1de6105c77a80e708220d1c90381991c1633d402087950f661f24097812d09820c441fa845b07ae07ec13e80c727150f5e879816f0a2d0d1e0078efd1dea10440008e8701ce02ac779841709f2021c6da803100a600a41f083f508b60d1c70581091c960f5c6a8803f234a3c0a1a3c0e70062014c07c8c83190201043ca9065263e1f243e1811b0e120d1c097812d092e1c9426582d122c90d1e073834687c3039c26e84d51c163bec1a3c5bd068d0f5e74380e71b6a00c4029846f1df616f447290ac868f0104856425b8fc206d2055cef51b6a021c0008e87001e3bf4073803100a6494c3ef80011d0e039c04385d303710006043800f1dfa014c00f801702da3bd420880ab1c16010412d8ef300023bec2ec8347222601fc67a80d501da49bc6a887b308be020c062434782da485a000c25b1de602ac7058041001e3bf477a841102da021c6da803100a63214264845d0002106c77883c107ca2114175c79524de0a7606e8c3880031174264804100a6007c00b911300fe33d406a80ed24de00046a887b326b1096e0558e0b0082003c77e8ef5082205b40438053003e005c20b911300fe33d406a80ed24de35443d9808301764d6c77d40bb882e05b426a85d90a2502ae0b6801f0212043472580ab1de6105c26e911319ea144c2ed85d91df214ec9be8efa81570424725800f1dfa3bd40b680871b6a00c4029801f002e00a40548ef10836481c889807f19ea035404292530f5a02ac21d83dc815301140848e4b082200c402980a919ea063404280e3215e4e92054c1091c9605b401080f1277a4d3477c85db0381021e6da814700ba05240aa81531c163bdc77681091c96021c67a818d010a02ec77892e71de60f040548ef48177321420d848f250a145c387813b06b502a621f93a50f5a029641e83d2810f36d40a48e0b02a63bb40aa8ef702a23a1c02a805d028e003c77e8021003e009c0789113082e106c7798ef11dea11e49de8087108a216435e848c810f0f049aa83e71d9a182c990400f9b6a007c007808702a20554743827b1ded021e00780a9014a02ec75c8db50062014c00f8017010e3bdc20f827b1d0e096c03f851701aa03ac2608d511dea0a744588e0b021213747258ef30112100c8d29358853b1f243ed81b50b5e146a12dc01f04f63a1c20f80a90062014c07c802702c605bc7058eed05e2046c3de87c30f8a1ecc3e487e910420d1c99d8ef31dde096c1758311226207ec832827d053a354406383e111610bae07c8eed00a649da12dd22d1d99021e00780a51b6a03e40148117023a1f0c41f80870876096c778840b07ad021e6da80a50152003c01481172602014c07c80d5010d096e07c8029022e04743e3887b0152014c00f844b1df23bd49ab840f01ba170406a80e71aa214148348e870982057c7058133898a131c77d932f1de5045e25884af1de23be420e9362815f0bc41a7400f9b6a02940548cf5001e02bc08b8ef702aa03e408e87c300a6482499685f51de1045e054805301f2007c00b841f0bea3bc408b8e0b029204743de87c904b601fc06a8133263d096e0a4805302da139c7438ef3080249a208bc41f0152014c07c801f002e058c03f80d5022e4c7c20092e91de5045e0848e4b010a005c20f801f02c601fc02e815102a63a1c776924501da4f0477a8d510982137477983c1250102be6da8c85015e05240aa81531c163bdc7769009250902be67a92091b6a029467a800f015e10ec05480f900a64c7c1ff802902664e9a057c0a901f2014c98f83ff023a1f0c3d78029190a02ac0428e4b0222043c37d80af1dee185c08b425185e2074a057c0f900a6) (q (ReplayFast.packedGroup 6 0x141410f8ecd008641942478efb0b6e3bd2117c67b0c05046e0558e0b020236d40848e4b000201d40108191031a3be49e18cf4810f046c0558e0b03de3bdc0808db50962031c02a80310002014c07c822504363bb476687410086021a08dc0ab1c1607bc77b81011b6a12c40008eb90236087c77683050e820bc45bc411b8156382c0f78ef7020236d425880c700aa00c402980f91d9a010c117808787c2141c08d8877010e3542117c1ef0e763bda0f7c00f00223bca063c0ab1c16042c0868029018e3bd2054c1ef023d004605592e91c15003e0558e0b000201e403e8c85001e101420084071dee3bc477e85f50bdd003e02a80ab1c1604046da81091c96000403a8021001e3b341108efd002206140c88e871df24f247788ef505f212c40548ef6802302ac70581011b6a0154000800f1d9a086c75c821f1dda0424725934700ea008417580ab1c1604046da80530f861fa43de88450002003c766821f1dda086c75c82f107ca00440e9411b8156382c0808db50212392c64283ea801f11e4776800f1aa201540558e0b020236d40848e4b0002321408d82271d7208bc9a383eb831a4a0c67a422f8002046c1138eb90156382c0808db508f23bb417881ef8f861fa499a411b88f23bb40078d51000201d401080cd01961ad413e845b03c601540558e0b020236d402980f91dfa08bc30683eb108e21343df87f7111607bc181811b0a270d1431943038156382c0808db50212392c0c6830319e911e60078d510042000403a80cb04fa033422d8053044a08b475c8efd038649c2007c00100ea008400782eb88f23bd2007c04500aa02ac70581011b6a00c40848e4b000201d402980210a260fac3068efd044e08b475c8eed001e41943cf87c30fd64d1c175818d19e9144e0558e0b008a01540808db50062014c422800f0f2901560558e0b020236d40848e4b000201e403a807d00a6008402e805502aa054c77b8eed043e4b9c112822d1d9a3bcc75c8efd0c1a070c28b84c109b23bec05d8d510112118c06287bb07d502ee06680cb08b609f493840ab800201e403e80ab098202ec0a7829c817702ac260800100f201f405d829d8a2e3bda09ac3f526be0fe2095c111249102ee05584c10082000403e8053005213e426384c51de63bec1fa848f266e116c6a88ef5081e02ec72581031b6a00c483287a10fc21edc42e80c5010633d414e8f4718b102ee05584c51df6131c7798029000201f426083f51dea103c99b8d5108b6123c020812b00a603e478187b70f9a1e8409680331d72089410d90f2815702ec743800101f23bd40558149029a36d4776821f1d9a144c7e883190269144e00082251d72087c76687d10fd64cd4174930882671a1430140ab8082000403a805301f2008401481331b6a041408380c7015604bc3e787c920ca49bc0198cf51fa64c4c75c44b384ce19ba254c45d274104ce01880410002014c09987e9015641942088efd0442089c1168ecd1d723bb40e18250868f16c428f858c8607000403a8021190a06447e985ff1df10bae178921f049e3f4a14ec0752476465c21d85af091502ee02080530052052c05d8e4b0222043c0818db500623bd407380c7068d04ce3e788b081773bd4020814b01f24bfc3e780bb0f961eac000807d00a600a407390b50b923be40988ef126c633d425483dc826300d420490648177000403a8053004200a40c281871b6a33d4082810706063bc401a8ef501ce031c832400180023bd2001c45b07e9000605d8e870002040470581031c96041c082805301f2008401480e7018e04c467a829d006a3bc400180eb05d63bdc2e78303216a1304099430383164f0c77c42eb803e005c0b4939480070a7400182eb1dfa00a40008105020e031c05d8e8701ce0404705814b0206392c07c80271aa20c0c77984d708be1edc41b87cd07ce12cc0964303853a00d47788029082a0f7414e80351de2105407c80530002040c72581011c1602ec7438029020a041c063813119ea039c0a5843b08963be40c585c90fc60c0c85a429d805200040828107018e02ec74380e70202382c0a581031c96010402980f90f2a41943d987c90fc204bc260829d1de6144c6a88f0308b60fd420b86151ded144e00081011c1602ec743814b008200a40828107018e039c0298795053a3bcc0818e4b026233d400f801701d6144c77b81690bf7105c03f451381f2014c00081031c96040470580bb1d0e00a40828107018e04c467a80eb029601040738795053a3bcc3e4812f098241943f08021190a173c26281b51df6062c23780b91fa63be41fe80cf089e08ec22486af0cdd0a7600081011c1603e405d8e870296040c72587c9025a0c443d9884505d63bf40298029020a041c063813119ea039c00f8017004e4d2414e8ef702d2135c6a880eb00fe106c77883c107ce116c91744d781124d62175c0290002041408380c701763a1c07381011c16052c020805301f2135c3ca87c905d604bc77984c126923bdc273c16925d5135e01a80331de217e475c42eb883203e402980010206392c0808e0b01763a1c0148105020e031c0988cf501ce052c00f80270f661f24096812f0622130425083f521e6116c7fc8f0301d63542063c3ff0822100c77e80c71de504c60c3802f01ce052c9b340c7990a10242078ef102623bda05dc001020e) (ReplayFast.packedGroup 6 0x1ad489451558cce19b48aa52778136023422b5271825605f25ffc5650aa22ffa935c277270e0a7a8e7c277270e473a253c309262a3ff21e5c3cb094d47768ee8b88a0e30a8483882a8a4d33fec80c84f6a4cb0b948fc8374a4c70f7496786450c01497e28b816302de0cd281dd03b03f949760fe8334826700a409952598e4a17a41f191830dce0c6443784cca4af182496781e0a4a7023405e524f858a492e34086cea49308dc16a81e7102f0c6c1438803102d491e3749290a48b058409f5243a276034c04a8372a247166489150a78862429a918c437005948b625184350a714896353859308ed488e340823f04e5487e33e90bf0dd21d7a778d1e90cce3bc290ec23f2555485e11d86810cdd482620c83f4a40f127495751f98046009c0be513f8846154c89f51f38ec61d848d2c65b0dd21dda45fc7630cbe22fa8d0c0bd011e4ada6ccc2d306ee4a62100cd9904012f2e1158bcaa30717a49b250f78ea643da853c753214d17160ac85c4a2fb059c9b0516782a24cc28a3c717228d0f2602683c891cb103c47250b581fe42d22c7c0890b1d04de0368136a2cb107c92e51618d0a4872795c55723413c9e7958f2691af086c46b4ef785aa3bda779c6ab1de516361a8858ca2b7054c9a344d781ba135a898c0e12689446606e935a8bfb08842fe40ad81ba02b20e7c435039d0b0634082c0a1eb08b493550f3883e498a859c41f2485314e3c78c52a15f106c28b4c1782c6305a4ecc41913b142860ae9382a12f08b430f44a184421282849c41b26c5423e103921ea0f7059c93248c58d322312809c67b255140462b391f8a013164c88c48b1829222c2148c21d052122a63a588a882530594094489f8072227a7f9c08b26a13fc610d92929fa3059491f40cf81d6033a7bbc70f23053c0e20a91669df70714808430f882a0c3a77bc23507220d7a779c72722c13bc61d392aa8f5f0b743d74eb9a4b2111c13a4e878c82454a292c5890a4935c61ce88bc990b41ec1b24c8391b21db262cc2d706a244e2628c41f0a3530e6114908e9867088c0f04c1789be05025f6c8b310260c6a180c16706010f462e083d0826704cc1ee4bcba1161912180d32906012de626185b716f24bbc2824b79898611741f247a18082053c3d049dd80fa01dc35786a3059907de025802d03ee04f24ecc61b07ed275e32f8476938f03f40aa8191244923962db8461091521c634086cc83b7048c880802126da076c7e9486181e6045a42cc0ef229d20fe0b681c0906f196c3338272900f00240e847d5900e1f823e0c05313ce275c2ad89ea8f7b05a4180870f24351ec604d80990cdd1ebe16d802c8f471a9c213867f0cdd18b698182f68c2f05dc016461585aa0c74849835e87a31024256843d21420f42306c729217d182e3a9917c8bff195c3288857112e119435e860e8bdf19fc21390e5051f0a3c0778fbe8b1b0b5c1834549957a2a7c2c28ac8854f1d3c359866e853f0a9c333829e87d716642cd8a9285d70bac1f58aa48a0f14f429f849d0b550fae17583eb0ace2b42249c78518a1015602a8450891f0b7c1cc917e88f3129429c43eb85d626021f0c78b13dd0c0e16f914085d70bac2ad855d13110be6076912885d72ab42b0897a853b12742cf853883df0aec84341d586a23ff2083c165024648fc083853e839f009401484a302f614fa08dc0f1022f02347e9405380a615142a5854913b9031e4f38c170157159c62040a9815227642b189c6815315a42b38bec810f35c47bf845f1eed01563468fd308a5014e02989f10a9e2762029c5570aa23072008c409078211749c2400f8292491a001c473204622247f986ad08ed00060008079001e130403e829d001e130402a80ab1c1604046da80310212392c000807d00a600a40638011275212bc27d8ef508763be40e78cf501c64ab43d687b10f422184022848b00063bca008c00f00aa02ac70581011b6a000403c805301f2004477984c31df6021c08e87c510424ecc18883531dda0d3493b873b05e23bf41138eb8810f02ac70581011b6a04247258001030a06447438ef90bae465a008c029000201f400784c107ea02ac70583f90c161ab402a81011b6a014c07c80111dfa021c11283031dda04743a087c310be18ca043c0ab1c16004477e800100aa04046da805301f23ae4043821f1dda1d0417881d5023d021e000807d0052003c26083f90156382c03c81350e5e050a008c0ab1c16000402a81011b6a03e41108227045a3b3475c8eed05e202a2007c0550156382c0808db5000203e40078ef3018e021c77e8227045a004475c8eed1dee0bc408b811f0f8e21ec39f8506822f00040438efd04423b34021800f1de6004477b80c700aa02ac70581011b6a00c40848e4b00fa014c0148493022e4ea43ce8cf508761eac9564087801e3bcc06380550156382c0808db500620424725800100fa014c07c802903de3bdc0438ef102360bac112821b1dda3b343a0804307c2124c9d484af0f3a10ec77c87ab27950bae0438ef1023607bc77b800f1de6031c02a80ab1c1604046da80310212392c000807d00a600a475c82eb09264ea4257843b1df2112c67a92ad0f5a1f043d0934700863bb410f8ecc85d7021c778811b03de3bdc0078ef3018e01540558e0b020236d4018800100a603e408e83e10f861f1c3a0887b1dda))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb41c88c55186e328c24b8391071e2d4416a874b0e02300c626932b119e2c4a601c67b0c6e42ea589c9f30ace0e04808875b162619d47ee8c02975b2b449da8fbd175a4d461c88ad297b350545ec52fba50a05127acd41717b12f1624e85411eb2401a4d9cfbd13662f148b08a5b15a24ed44c0856707024d64559528b975a2ed284ec71921394586568877f15a542760f390db0e7a0c6a326c8270f2e19341af4f5f8c5222a484e90da9eb310ac2bd4bd78ace2f561c09358979f20a44544bc593662f644dc856725162f5497d8bdb276a14445e7849709fa1e2c7af8bd70af642fc82386e90afa16845e2869907c63e747ac862722c14bee3bf8bd8a5172f6483c9416a44319ec9d74ca38f16313a5d9c23b25152eb63bf8bb693bf167c9a849b397a6504c53880ab0aea328c7de870113662ed462089f10e3212640b988b5263e20a497d49b381563ef4380877f136627cc5db8c430702126491449b381561e2c380907913662afc24c9229070227bc306851127da277a4d9cfbd0e022eb44d98bb309320e0491054178efe2f6aa0ac78b17ad504e7de85750156504c16a8bd90f161dfc5eb8bdb0c1a14445e793ed89fa4fb2a09cbb513662e441c08f34a82305cc97dd2fb06cd503e983812705ce0dbaa06c74b046a4b9621092e4a817079c34854098576440aa03c2c52205501645a87992807194c293540182ca07029ffc08d27710c261cc8308a7fb32943d253fb89fa374a9fcc3410e85416e15d905a90c71ec40bd47a58e02125c27e87a510c54fde3458762a19312ec86485209f7b3f0c7de53f58e1a1d829f9c67d0ec54fc616b8351066d3ef6568877f27e21dfc3c58fbd15a522b61bf88ad22693ef63958fbca7e30e84569535b884a4d6a9f7c2c507754dae2a784990e8a4d947e3888126d60d927decad3217e2b32373c49902321c04169817306f21b9c29386570ca63ef41b253ed8aea02ac7af53eb8cce09da39ac1190e694fa633d86008e6b233c43284ba86130b7c39a8351236e4004374872f25a21984184903b262a0cd2918d22d246214e29f3c68104ed4f961b793071ba94d1e18192d103f91cd624782df06a2075419b9315268d1b9e16987011102221c3cc8865101a41dc25d82f706ca1cd432a86e6853b10ac14e514787c6451a9f1c0ed01994f8607a93df843a0b32171c72b074242fa170c2e105c54f7605c8270a7b71c348f053198cda10d421b931900594f663328c00a7af02f492980910a7d4f562cf92a4a7a319f43ae48ada0e622b21d2d2fd0749300624e859f0a8102a60548c010aca27c29e7c29d0cca4ec29e5c03b00720c323bec5a10ef9229e2f4869b03ce229a888c56f22214f262c490fe8d9b1a9c3665383a7064eb29e3c21b03f93f763a886a91fb9236646c90e6a42f1aa490b40ab80a602ac3e053bf8836146a9dec6eb09ed17be2f79102a09f1d3c359904ea76b1ca42cf8778a0df168483753b3911a1d0a7eac1731fa94ec62cf903ea75f18dc36653ad8cfe4bc22d1ca970b462aca9d5c42708a946560e6870b23294ea60d28ccaa2830ea48a0457f8a8a15fa9d3c6ab0c41472e34591caa74b1a0c30453a1899e14428e7c499239d4bf601e803b0c110e961d292fc8aff15fc87f5321892e4c820f2c18503c94e562158456a723158c2b389cea71717a434c8425114507e631b81f8a3a717a48e953898dea1e8a9c1cff308e94df69ae80bca6eb343c12a8ec6a6b30b543829358a6e71c143a2849726554db6218853ca6d7195445a5359892e4d6204fc09f04bd4d9e2c290d8a6cb153c8e45363831a339a8f2c53523c94d8608c8940a6bf104424548a58cea1a84452535b8d42228a9acc7251f813ae60b98eb8a6af165451547f58096013431241e983d21fd43e752298e3248a275cc4991d714d560e281fc8d231a4431487150c214d4639492b8a1471a1c302485da14606d20f2c0fd02a20792052c0a510b94cae2f4932aa69b01cc98048678862164c29e480f90ce203a9a5c89521b5183e38a860ea69317a434c88a2a68f235c1825345893a1bea171c2e30059108e0b98422a6770084091483390661f42642cc8508454cde98f93319052149c32988b4a4d705cc56451cfa63e108a77dc23b24d6473c77d8272a6571c8445a5029850e40a430853298d561c9c311532189fa12ea98fc74b1102221c45a90770caa0d9a2a6c41b07b9108e2a684229d73109429343c584760f14346823b1eee077c75c43c58d0e3ddc1e29302a62f00ec01b8270a627165496552fda4c24bf4301530d804a00a40bd53039eee46bc97ec41d07b94bc62138456a38f1c3c8e34fdb8cfe3f6a8edc71923b54aa62f492a8a5df029c33c825ea5cf375468781991d3530fe27e8c3ea5cb19e445152e3834a069c74d52e182ce48fa96ec23f05b20dca967c9f913fa18a44fb4529884a14a295bc24506e140de964903706e511363788540888f111c226866ea55f0ea48f852a983ce2fb2211c4990846149a94cd35d01710f161e2866ea52b03cc05f52938cb64a46332845099c34a44949819d19c140ce08c8dcc874b07640164303874a0c0a751c025206538ce3018607082a0f0c34283dc99c34a4c0c88e3299773a8c670819d034232ea949cd830316364a948ce8b1b7606147275281843e07f28b1c51725ca458a93ec2a1053e) (ReplayFast.packedGroup 6 0x73441440ab8efe02aa0e6c62709f24eca0d6cc43077d02ae31681cd035a316c17b82c504ba4c241da8a4b0e321c041a280ab0ca1097617b82bb04b9266667f8e8f030e394a328c2d50e8e27944cc8497157e0ddc4148c89116909761c8876706222d1c5258989075a4bdc12e42f786220bdc0de8ca70ece0c4461a8bc485ef0efc1a0839105aa1c643808a4b135615f44c4837905ee202c46a8fb70eda194480e49ab9df60efa12ec379206506b60e68bad0c5a481c0d682ab18b60b144d59309076a2624055825c93570c4462d82c91356322c1ad49ab8622316c3b38b4684bb2dcc57e8679014e08d461b8abe835b07345d683110c5a3eb40de8b13194e2c4c98481bf0362481c3b383110e022f146188bd9017e05c412e80ab16e62bf42b280a7157e0df40d6882c84bb0b544d58999068a0ddc55f8cff1dda20a412a825c96274c240de920707220c44839834107620d6c7de8225045a087c62a8b1718ae1cb4311883715fa2c4c8194b17853e1e149c38271162d41ce62a80ab0f0a2e1a7d6c62d175a07347d6506f86f22caa62bc31123321e1462b8b8716b2467408c81e71b593ef616a8701157e20a44068785170e27e41bb91fc9f5b0c441df8c5b1916329e1ad822d0da1322e2c892a6988701d4039835a839b07346218ca698ab1e144fc4bcfa6562f3a621cc430f0a3152621c3110ece310c1d68c8a9df71b449e085e4994f18b4188876718862f141ab8359075a0eec0df878515be2484491807f0c821b42645c3910e8e2aec4c48a350f4a0df46464c5b8f0a2b7a621c7851885098633f905a839b2eb43168785188607341308c5484c7098c135866e98ab2b7c1628a18986f0df43cd825e84c30c443b383ad049e481c1c8929513120df468480a71519073631687850ece0c445e2835906ae073456f8767075a0eec0df8a19262e248c2c8849d00fe1b44927850d08321994277908922be15020e6c62d046a093c1888767240e0e441d683bb241e262461b837d10563bbc68487fd04aa3b0490381cd04c22a325ecc591093a2f642a04c4395be30d633d905a98631a0482d4bd98cbe416a5e2c3ad076d2eb63bf8ac696f717a492690da8c43225c86d43ef8c7a1cb435183ef0c412d1e1df83b905760eb259fc5670ac62722589cafd06f2266255fc391186e36644d543d98d0a40d41ec802c952f1a1c5d64a2d82ba05021ecc3d908a118b67de80a914b50f869ec93b0874b1c3c1d240ab868a04641bc8dc0815302a459f8b7b07c22cfc38c80a9071a1c0454b83a301561a0c8e8862d130102ae1f080ab130229c455f80a9071a1c0424c8ad1070248a2316ca7105aa1d2c38c80a9071a1c045168b13068a04641bc862d116d2ace38691d11f5a1d8254bcbdb13e6310c3a582d5093205cc4d9c551263e4cc4a0843e19f8602a41f0839d18a90f86054838d22c20e8c4d98bd907c22a5c56880a9071a159c1c0878b26b230c254bc2d50b3e2f148b98171152e22a44158829112e205484e8c490f16312a4d9c0a922c20e8c1c686a5276226045a38a710e962acc5eb89b2968f2d1c5a74bd5846e24a25bfc6b523952d1e2b38b3717aa2d1a1f0c3e113e12dee1ce8ad2967f3f0c77d4b1385aa2dec593849902e6154499b88a8948b316c3ae49b393e202a41c68511186a13f44d987a493df0d1417bc11906f20bda3d2c23705aa1c643808497116a20a4454835f032e063c3d245ef8d4e17ba226c5a10862113483749b38bd2312c35192210c6e0ebc653873d191524a61af88efa0e61d6a13bc6a32441097640682f4815302a458941798e024c82054c179136631548c98575015245fc37990bf05ce1bb48bc8fb3047e3ef4751817d011a097432d86ab04ee0afc92d926300f6412c1ad83b884bb26cc62a80a9047e22f20bcc9b318aa464c5688c551366463c3a289b3015231548bf86f3217e0b3c8bc87190b3e05e43c5907916fe27ba0bcc56707c102a692c89b318aa47d48c780a902e215f455f93650f3226044699011142102a692c80a9136631548fa918f0a5e1e2c9458acd217e1bcc5088981148a0e2408c93e4815349644d98c55232247d48de81cd2002198411892d105b24f2c8c7852f228e05e48c68fbd20f2080c8c988ef005a24a40548a11251a23443fe8b3f13020e2412e8f3504fe3b7259fc96f24262cfa946d011130124a61ec928e91df018c032892911de045c0e0923f0712159c973528b8ace260254bca97169d49664d98c5523262b42900c073059946f616c830d02064a3262acfc322c1124e651849318a9451e173817706dd44360b581c09df71dfc5684ef7a402233a5d9c2b317652dfe6248c3116fe04642f487a498b71bac29c4c4d9eee4c0c8d781df1f36009403a822b27b930de1be8ef6975b0acc77d49b39f8626ca160c67d23a20b141dd83b702d60d6c112883705810c6e0f38829102a0c6a373c5510dcd2d36013817a936726cc589cfbd14b52a16212914693672b444d98a71150a30da54bc78b16992a161c782d516262a5c3a58701208e2afc83c860d09322b445428ab29597233c46488b510fa46f2542c57d0b4a28b456582bb18b6440c440910d15092c4e7de935125152a5e7de8a5b16262eb456887010e960b5454b8c378f162b3254bd04720f215f42d08acb15662a5c24b8c038d324962589cfbd2516)) (q (ReplayFast.packedGroup 6 0x26cc1c6838f152e3f0c5b04f939f86280262dca2b071e316a565c7010e320b543a58647159615f41c6904698b72a0c558856326b12b2e38084990a9e48a2521cab126e62b024f5c6650a7122d60558a8e90171de43bd86e9092b196c3af429d892a290c14e878d06f61e2c31691fd242645842b3910a8c8f12642a78acb0eb6191c32588b511023e4a14ec80b14860a743528c5b092a0d14380871913122b1c17b93b110222aec46184fd0e86189c82f480ba2220a7424a834518b63e9405485030e021c644bf837905ee202c4088fb71186315c3a18b1314550a7662d89eb01521e4456f80a90f22290c24a871905aa1d2c2818ac3130a0a742b781190aba14449fe8ab693d7316c52184950e023e948e789eb06f20bdc4058fb718ae2b1c8198a3498b7290c80d8c5b0cfe290c352874b092a1c6437384990a3a0d1438080a90a0641cc88e896f071e493c364896d0c4e429288ecfc505761ca4896507385aa1d2c8b99121208e260c839896ea14b36648c08742a0e70e34954501b8e96125438c86e7203602a43c88984a037290c62dcfa5203530be1c687a495671c9c9d34a4381562acc3c58ae104c230bc5218ab30f1a18b424a837b01562fb48e592070ace4d6455e4bed81562b22559c0ab15ce290c05591111591290e3a584950e321b9c8e5477d8d7e320224ac77d15661e343168bed23fa484c2b38381092a290a559c77d14961df45598bed18b602a45218503053a44742b785110dd23f144b8855d194a1d2c50e90731481316e3be8fa514952fb63be8c5a95671df428e8c5b214a09f45f680a90f22292c5238ab322420aec896d1030b492fb63be90a518b6406c5f68fc4a14b1c6416a897113660e3c50e4c5b815629325f6c6e922592f3e0f38b7b071e1cf45f6477d979e02a43c885030f1a316c91091b9252e496456392970e021c6416a874b06222aec56f84970cfe1df4459886924c60e3483c904715b215f42d090a50995498e3a582610f4a28d23bec5e90efa2b6292ccac70b3e4a9456f51b9979e02a43c691b88efb1c3c31b877ca443316c5e780a90f1a140c3c8871905aa0d7428e854502fe46e40b989b3071a4a5c2ba8adf1cf2183428851b9a52e262262dcbcf01521e34055929715cd2f3e5e7878b18b647f4909856707024584885d221092b1c042ca910b092a1bc48dc9228a4432ac4561935904c20e3c5155213a3fa1e2c4bf898508564c4c2b586a50cfe49dc22b86cf249e4b528fec78b0e021c6416a91fd070205cc4d9936b071a0e3c2be9121208e28c28fec7010932153c3c589850d4a0984927896f12da0e3c1bf922898b72f3c3c580ab18b62b2490391cb0ace0e0455e9359071e2b841308a36a39702ac4c54c5b8f1602ac38c82d513162b844d98261185f0e3c51b4bcf8e1a472c80d91cf179e125424b90f3185d2f3e38691cb20362f3c2ca8ac6979f1c0438691cb203645cc8908ac722161bc482c8c5a93d70b543a589e513d6125c989859502e245cc89089f7179e26828e7d207158d406e380871905aa1d2c24c91cf131205cc2a889b3071a0e3c55d9079146a2b64890932b0afa406a8e7c4990e023154891859922e6316a8e5c70d238702ac57351c1871e4d628c8cff320464eaa32ac881110e22d483b865506c922464488829280a20b2776c71905aa27dc7768b54a2eb2dec4d05161a40e31545614c5b8e320b543a58c5aa28f17a43d250f38b2a442a862c62720392d264f08b490702315a844c6a5249d1df639386ab274e180431186031e063fc41d1877ca0e70e3c3d250338b2a448280ec6a520bd1c36386912c9f7b0e3c5184f5f95b23d7c51a46838d064bf214ec56f05393eb67ee83ac83bf0b140ef8bac9df718dc3024619a0961862559c72915663f1450e4b138c4e2c4a596c38f16593bb61c789b282eb02240ba4eb98e9e1ca437d84f71ff6322e0b192850279316e56f8ad9146a18a45bd4c5785aa431262ac59925492df611b835e961f2c3c9ed8b7c986f13fc60a4c0d8d4e11d25f4c69d25c92f6635391c0890b12142324b7f8d0243425a2c4310b2615024d9c173136515662ac855d1391195e3a68b7e85831d341608657242e0eb24d9c74b0e0212644d94af98cfe107c20d929120bd23664f7858911b12afe2f283bf21a21b4432f917511c308b487946578cca493a055cfc30efe1e1456f8bd9157e0df47e1877f01561a9c9278a1881572be405581731f861dfc1c8871905aa195c33f905b11c222a45a28b430e0212642a8931f1d71238605581731f861dfc1c8871920ee31544708551186d195e0558fc30efe0e4438c82d5138a31541b3865717d227bc2c491c297d32fa46068701239d3156055882d18aa1e6462b4abf957e2f667e1877f13112afe3bf8fc315f22afc4168799105202ac556855102e62f6424c940298af1b84a014abf87222afa055cfc30efe1e1c1ae80ab183131567e1877f07221c64414907711c22f6460c8c3793de30325eccfc30f0e1c6416a874b06ba1c04055849911692be63bf8fc30f0e0d7428e80ab155926565ec8af906f226525ecc37706fa26a25e2c2c5175b20dc9274b73847609ca45fc56d117d2d1e31488c4962f19f48684b138cfa42ea55fc36102e62b1a4f7c69d0b121db24d5c56d22ad194634e858b0ed90bde38082d513dd097633d90d0839b) (ReplayFast.packedGroup 6 0x61c7484c018d324092292c4250a492ffe3528d7097ef15a433a915c97eb04646cb482fa5ba0b648e392e122711b963a893448dbb1b9436e8393105e420221bc69907c617a432c8f97112a214c95f88c4874b10dc21583a497db0e8492841d5874207525efcdd3096a3cea5e8c5950ef12f3e3748778979329b40548a56977302a45314ba994de02a452c4ba197422ea25d9cbb901522f725d0c0a917a11f3602187cc970b0b8c56f45238dca148a5bcc5610f812dce3c58aa896ab0e041bf899a96a710ac2b58450969719b42284b4981522f7a5a1c71722b12d061d09078967f0e4c51a4b3d979202ac5d04b398d4e11c2599c5030c592c8e817876c962b10c49124b138d1a1142587c78518452c3677c8d5f05023b72577c5410bae14fa565c5790bb92a5e599839116712916079923a93ef162454d49f5896237324f6c23726b5278686c854f226d273e2ab83811f91228e3a3869d0842228c41588dd23b20d7a4e4c7e9103d26ce27d8c3c933f1e0456e49718f1e2b3a452c569114923be363866e915f161c64188ae91cb23541e248c38d6211c245ac471111b105c1fc47f3858a4f9a145c5570e8502c605880f6839308740e4828b03f51f361039094801b1f343f9800c90a3020c061481382ca3f8a408c0bd017e494c94a920f004201cc0928ce0901f3fdc86d480d817a494c12583728faf008403981248f4b10145bc47438936161487345a38cfe1b3a1f5c3eb0b4519460cc92e28c9b092493244458ea23f6a211c0dd11c904de0328136878b1c7432843618cfe4eaa17bc04721e90b067ec807f008e11ca05dc20d01750a761598b7281531c0421180a90f1a1e2c31682c10b2a45cc17b83610ace0e04819829d0cea1d6c46788c91f6e315c1e29047071a4d6451443c585aa2d249b98b52853b1c0414e842301521e2c3c6862d05820bdc1b08567070240cc2ca917305aa0f14823838d0c9a4d64409889317ea427459e43c597ee47045a043618582108c054878d0c5a16541b09047071a27b42b183c512e24d621e2c2f712f90d8617b82c1084602a43c6862d0b2a45cc3c587010e320b543a589e113ea125c89085e9179e267a17bc2c1084602a43c6862d0f160a743808c55276a4ec459f838d0cca30040b882f70cea26141c088ef06c10bde21182c1276a0e34054878d0c5a448c62a859522e61e2c14e89c9180a2d041c089b2858302a4055829d27221c048e58381058222d433a875b11923edc62b8a3685830b0433d80a923960e04055829d2722108c3a887010d520aec13b90d1116a19d43ad88d1119e203417b8adb153e29342f48699078a503450d42c1815202ac0d7c78b15c102a61609013035e108c22285a106ba0b047e1829d0e8615ec0e78b0d0152157428186a52762144433d905b07fa3dd43eb838f1f8606bc21182c10d4a4ec414e867b20b611142d08b0d0e8602a42ae857b0a22140c1ae81cf07fa3dd43eb8ca50e961e9455d47d796962d541f18b42888b2c343a180a90aba3f0c14e857b0a0606bc21182c10d4a4ec42888ca50e96411c2228c2f0fad1d0e58681af08460b047e1874b0b2a45cc823838d088a1d0c3ebc1af0582108c35293b10ab33f0c55d4445858219ec82d82f59f8628d2160cfc3035e108c14e82c105ea16542d080a90af614443c885030ab23df4603847d18210bd67e181af22e6448417a8a35071e26cc56c42f5835e44848b982f505823f0c14e874b06fa0de4222838f15761d0e8a38ad8888b2bbc6268b2a85eb0b047e181af08461c0438c82d50e9627e44f28791092e18b42ca9173224227dc967917485833f0c0d784230e524ec47e286650d5630040b88f5f15bd06be05589cf15ce02a428184230e0202ac38c82d506ba0c44522867d23a20b048e5855d111a22d43a180a7149a0d1408c880f05ea2af43eb8851035e11140b88fa1153d1d0e055867d23a20c441ae82c1111a1c0438c82d515fe0d1417b82f5102220a44618c570e862c4c578488d86f20df457f42f5901a223417a91950e8529160548791148702ac570480f82320bdc4078178939f470c4d58422916b0a7445a49b38e32315c18d882b0e7a188218dc2d50636315a3aec5950ada26cc3ae8a450dd2199494f49b38b2a196c32f8539a53e1bc429c4423853a1c0416a84230eaa1e343c589c50c5a26cc4e78ac318aa2a5c1c08a830cea1d6c4678c5b14861c9c7e24a97936625fa4e7cbed1367108c54b89b315960e044b8c37b06fe25c40ef896c93671c64380878b053a0b543a58985070226cc4e78647071e15f48908b40952f1c643808423053a02ac16a91cb0702273c54748918ae6455a211c4230dcf3f0c563442385aa1c6458687010846273c448829d151a0a7438c87010932154416a89b3071e0e3483c81730e961b9c54b877b0afa472444091d3150d2a5e32d86b323a22c8a211c49911221c0438c82d50e962a5c58686e71366108c1be838d110241e48e98fc3162a2e145d98eec961b3f0c4c44a97853a3f0c54649ed853a25da448c0ab15922a5c4f6870101561c6416a88911316273e24c874b02e6108c8d18c849123126414e870101561c6416a874b161a273c11a8bff02e6224254bc0ab152e3f0c62349ed815627b47c9837d1f862c724f6c0ab049e2a5c4f68c4706f22c3a54bc29d01561c6416a83111f26))) (q (q (ReplayFast.packedGroup 6 0x20b441586bf0c4123a603583a100721a0c4a5878b129120961bd8bd489571e2c49a406d8cda1152035c91b002e2594341896b0f1625a201bc03700d500e600b8914806f005c48a8921006e1e3c3c59109159d00de00b803b007a01bc03886e90e4e1914303401b8f1e1e3456e4019802a006400d807116823f2c7794017806e00ec41286831236005400c806f002e25a449d892d12ce0b8c1c28e8f03f62524168868312ce1d1400a8935007200ec01e867b127218144ae89630c4e1c8c0f38b7b1db612ac6d6401791f201bc036806b05c60d6c01b803b104a00e401e8071002e315428b88e911d60d147888dc11e2a23c425888ec91d700e44a1894511d64fea478c0391b82046448348e98d0623a4478893091d30e14474401792b233343c6806d00e2146c037835b0d0600e400b895f12ae2ccc1798dc6999b01bc036835b0d0601c44ac851b199a1e3400b4ccd8d0600e401e8f111b823c543c684b112bd01ae48d806a92b71cac1d08776929f06640c28ccc905b08dc4164947929e2b744a380a912b5359e77d8f1905e6372a6b1c1e71801031e0638d651ace11746b14fcba2e616641fa4fab8d4e164c9584f89872608dc7ea4f0188823c027b3c2f305e233fa77dc2ed1ecd3afe08c81789d1f1bfc383893a9cff1c142c489e0927319ec49c4da98726475a651c03900761c3c7d54939807600f477d48eb91d6046449c49618932236200ac015123724843bf891a92af01b401c803b00e2146c5998da91d8a0bbc75f49218d0624824aac73f0e7a3e22304c67b0c1125366ce8ce5031a38ea4a0c675227d1dd62ea8774926739fc1798e8e91f7367c9b18e3c80d701c4037806d00d64dea479c67b23f9005647d8015129a47644aa894123ba24cc4b48961007200dc4798ca319721a0c053896b12ae1e2c130896492a732e46cb81871b0d25068ec91dd12820ddc49948ff8e5248aa47dc015120e246c47f83ab015223ea49fc3e3202d24964a580a912a50056492903d124a48841d482450d6601b4035806f00e241e43bd8fcb002a0aa200bc94b127e0d144b3401580d6005c00a92050b420332910c6b323d125364a6896112d202a44aa49298cee24a2909d2f320b548261fb84f6a3fb1e2c4b246e58e621c3c16b86e4a3bb0acc98b46838e161a0a8ecc70f05ae4f2a8e8c04b008e19b433282a8a39f03bc9ef51cb805e00fc98251c78d8210447c551c3843a0ecc19a413380f201f488081230e1e04ca8dcc72b221126de05589b6a36309948bb4f6785e237623e0c72316f5144e1d08f3a818f031c7b4845f1ecd031e23184611ec9014e3e08053018d06de0db88b080b3070c02c80570fee1fac44581ed0a264cd28d5c3c107c907a60f4812ca347100c832511781de445a8cac1872745276e39f8ace93ab08b483449d193aa276c1f189d0983b306c3c58c1ca30308b47fc51758b9a2b3a8b7c15f0381458639d8adca2b30dfc3ad44bd892e12f28a3c15f23d544de3bf8ac4a26703c40e050ab8c5a2a922a3d0ab0a8d44b699d8fd297fb008493a455f8abe15845fe512381da070288ec5051666142288bc297229d442e062847d036943d607381b4a183010c106879ca14b040493a481990320d22847c259211d3e06023804b05513096935898a98170d1456e4929846a24a25f9c7db036527064e0838706f22f924e0ca0106f627024cdd0a513352eee391869b071e49225a4cbbb15ba2d246124bc398563e046124b2d965a2dc25cccb9917e6302c0548bc2a1530e0458550a5a14a2f941c489c0a14b0dfc1be8a00a12b08840fe508d873e42327d4c04125b53e063c58c289efb0bbc1788ec696f32de45674f798e620e9c79d4ca3a6c223ca62ed1dd184927fe4ff8b8d023230a2629cc530ba617447be4c539d5e17347544c1f93fe1e2c5004c19971e1e2c5c6499f8efe267a587cb0f184d124e60c8493159e1e2456e44938f0e124a60ccc1916f2328c3c88c5c98332b3c6298c5e96f318b460f47c196f2014c3e0855d1831275e32d89d692b318b44ac48f191e20e0c49f4ef79dee1d6a170c2e11f5135ce7c08d7308be3de2840c729093a420223dc43108f51fd635587270fe9406e03280690a2d3fde20b847098070e8c2cd911e8e6f1cdc39c8c028e6f1a641f18f9d0e6e300a566c03b26fd160e7fb8acd20362b8456f857d117e160a80dcae1212a406c84ecc1b0c5a2b7284acadf0ada421432f8762a103012402684f6959b3fdc8128ae08b072adc2c18acca0e71bcc9345033a2660312812c77f15b9406e3c38adc9fef29d41ce8a750afa463a7f1c0b9017e1a049ae4fdb862e07b27e4c101236117ee02685fa9f6f29841ca8a329f430b641b74d199e6a34640d28dde919b23346004f9782c247aa608cf3d1baa12c47a7482d8d363042325c82d0c9642a27c9c87d0dc2439a7bac22905993d7e33b83890eb53cee2cc87789ddb10943a1911708cd3a4662183bc9ae3032c8a791aa88f71ac423d4529893614a2652cd170b72346a642c1191be1320e1d1908c98b70b4c383892898031c8460044a58e361db21d2c4a3094a197c1d2431b8e460c6a626c49922dd311e37086d50db61b8c7e04c2fa0f207f236cc37f0cee08d441688d30aae05cc3ad86d906c90f1e3128623078e4822608c38f18ae079c8608286980f08b41ad4c059a02) (ReplayFast.packedGroup 6 0x40b2343c6870cdd40562a79365202a44d229cc66d0cce165429c50f781ae24ea867c14d01f60bbc08f50cd88064e1285cc0210195405e225923a814b1024052848a981703ec97f49d3a50a4b024d7cc0b14bd268e03c9200933b268c4e9899d135e1c243e04aed87c622cc43490168bff17fc21b4aeb95d62bb285bc1cb03fd42ae92980f69faf2b0c7c0c17314e930966128a7a84ab095450a4ba58e3e1c6c38e8ba4961739cc2e98e3a95db2bb45854f2381de01fa749cf231d2a17347494f238ba6174479146ad884e1ab423a4f7f8092012c19a4ecb8096088403f47c185a21f0259bc789148d25260ab894884a7094c59b4d1b834a067c6d0498d9bc23cdc68d81a51bc23cdc7658fd713193a762e985d11efd39464788a9496c734446eb81991d392636179898c965b2cb45b14bdb80ee01f41664b9197221b0c35f8e769723393435e8e50966f3b0c12a8d0a95e3198432d8f8095db2bb41ca8b0095d72bac5784b3196622f6c5db838f16a12cc65988b37072a2e42598c39307222cc284cc391146d422e1c9838f14c942060b9852496070094015824c95e32c0c1c78af095d70e4c1c88aeaa0fb1a9c96f50739d823c3c1788dcca09b0e744e550438ae64fca81bc7610ec61bb48ff50358ada4fd2817c227045a0c2a806c78f17112cb65968391072a2c82138c229044a09c216dc1e9060e0b6c0fd4fe981da4cca7f2c14f0a1242dc31041e985ae0c1a006c217238d0026104800d0f6e030c003800903d1217607f84c5025d214606b885d10a13f861c992029fb30edc111830686cf0b540b983669faf346c12c8eca8d2f1e0c61344a58d2e12927eacfc30ae93f2e10d93549f331d34351867d0cdd3e466a786ce9ebb19ec3674f5b831606247a14f3b88520f32788d1af1e0a112c8df4f05817a02fc01091e29e0302340bd4efb8d2e0f8c2c58f9c98830b4483a4b93872a2e4a42ac72107c61a642c284250936215423245478a8e152c62045fb829e05546bf4015802a17ea170c01505c11b4e00a86d2858300541604bd9802a2f621ecc01507b13bce00a90369ddb005491841f7802a07da3d7c0150f5d30e600a8c38979700545e54edb802a4b22747c01521ed38be00a91249c5b00548664dad802a42626b0c01520f9355600a8fd69a9f00548454cf7802a410a677c0152069333600a8f90994700547f24c5b802a3fa2626c0151fb100b600a802c80ff005403f4c458d3e22ba21ec43d188a3c2421f8f04988b110c780443d99f633e421e8cf69727079c622425384ae094c6774a97952e0e541c98b928873026c21c4c45980240bc1e24c2f8d661aac0fe4c1d875630ba0eec70b0ebd04b60a6812c826704cc03c81dd220116c623085b109163e649c949cf82e6273a323c7450c8d2afe2cb8abe894f1c3c2534943808a250a604c74918990f9610783e4904b0b4c4124bfb8c5a3072587c99f161d2fa62c28eec97ab0dec62d4b3d8df241ca3e6c0330f9906ee0ab81ba93db18b459e48af8e3a22ba4f0c74913d9258e38289e08d271a9c4b1466b8cd61a4a124c09904911bd637a87bc8a271ca4289455f8cee45622a5c54b0abd0f1e33283c68dbb1a7c36e431b871e0c6a496c0fd12592dee20091aa897f10cc25f49e98526473a47fc59f11fd272e3948f3a83ab1cac0ea447b8b4211ea428c0d710a125ae38791868c171c3c305458d8e1e1632186c70f061925a62cf908092cf0b1491144a785ae129a05dc407017525963d88fe092c7109c9c146938cc24552242c6930909257e3a38be892bb1c3c8de49598cbe4c624abc70323b5254600a841f045642624a5d1190b7a21724a4c21525b5251e2fb83c98c360f224a2c26910c1250e07391a291db10fc476493b829203ec264800b261524e61c48385135924de8558ace926b0cfc19b810d248924c632d865f08e9249e493890f0f0e2472043c4c7010d185e716845f1c5d092600a82490c2d24b60c7932686171c3c1854807830a456a27fc4d9233d13ee27f8b33159e13ec55c44ff954a2a8427f8aaa8f730054806904c8c7f18fc867455581164ee21f2c255100e44c2035c06b13fa31142aa8c0880d701ac2b4855313d1002e3dc8849018a002c1f2492582a60bc41a449218bee1bea48dc02f01c61e7a419c409006a039c0ab879c872f04b44198396922b0234297817c920f01dc03a864491971bfc38388ca91f325fc5518567158d23ce7ad8d6108be3d72478c58b156123b606f919491d70a0c1408ee491d335546a7827f1ac10c1e38783068f372b4c52d839114e11a0e38782dd061918860a7812e897f091c064809c897312fc36b84b889570ce4148833a84f3005402490b880e306348ad406f862a4c92035c9cb0aae2fea01ec67f00771a8c31e86c88073483c01bd2950775006632d866704f1005600a803b007a498401c8921002a1c3c01d803d00de01c48ec80370d721e2c3c78acf0c0e19149508018806f00dc33d89468073248448d88f312d100de6518014802f08cc1be92ef0f36315a00ac06b002a005c01d803d0c0e4694302401780d6005483c801700de01c4322401580d61a0c1d0839d002a259c492895e802b01ac1ce8039002a1e2c4a8401580720054474838d00d600dc47c86210f1e1e2c567801912c5005601c80150d0612ac49b48258e0e2092310c37b23ae)) (q (ReplayFast.packedGroup 6 0x1dcc1ce83a119c20ebc1918fa50d1a0994134866f08524e344994def83523d540c88e3692670c144bb8f0b1bde428c4998f551f1a117c7ad8e6ca14729243c58a4a99c33384831c98712f625cc05489749b47090428885d90baa1ae483c8d651f4a368c4bb4e19a0f20eac70c4da39bde1af46d144b78a2217542ec859b0b2a090427c8453079e455c45c898912fe25ec4be89790e0a4d9c24c854f096d3efe3c58986996310ac8cd4953949628141bf8a3a929f253c86b48eb9b7e2e44475818512a5191e3828646886f109421b48bb917623ec0c581a119612fce0728bf299a3069c0d48cd09dff06340c8818f1a1d3b7e13490a297f3082c76f476f92e22ed435c8efe84833f0c120432387460b32120c9770a2217547c182410ec64fd4345921b1c5202fc32842418a2217542cd85951f061d3c35c89c51d1638a419180bf0482196c355876f0f7a35946f78bf904d21812120c0b9012202fc120874f0d0d3e0e2ec92189ecb4c44716929495072a0c2b490df1505393614b905c99c333843618def9bde3932745cdbb1d163a6a785ca9d1d5b1e2c54d4d259d5a2a2a67cccf90d7e3492784c5c921593bfe3c891aa9d5b1e2c5464cab99561afc8d24977930e1e2c4c4485592f225dc4bf897d10aa260a754c74f0f793a267548e889bdf37bc7b28d9a97f32fe44bb4ea98d863aa26f7cdef1c993aa635e8f0a9d133c2435f8f8292a732ac36091a491f7254c47d4e4d9cea37ac0c28ea89bdf06740c58d8897f31b0c67048eb972236fc72681850d7e37ba474c8eb11d22fe477f4e4d9c9a36dc0c28e889b7f3ab46df4f8d9abe06246a04f55833a068c0c58d869e37186c19d4ecf9f7e032c32f802511693a7e7548deb0332348a694cd2903263d526ecd22d1d4501b6330806c9b7736ec78d8d0f030e397a0d5c1970356332a6ddc18903463a7a541ca8d0aae2a0a66dcfcf216e0c2a65accdb1b7606840ce8cb49b0705fc45c494f9b06253c0c38cb49a27398c6ec818d1a2525de4bc847f12ed334e0c2819919a532be6578d329b7733ec0cc8dba97f30a14767454b8a5e15da2a3c54b0a8e15a42ab8bf89ed31d3c9384e3d831e38f27b2c1911c7128b60808a2c9e970cf423b493b80fa24ea714c07700e6145a191c41b07ba145c01283229acb107c322893b80f2145a063cf651c52031c7b48d651ed6101c49d4de782c646f2617c1c5185d254e45d8d8d030e330245cc8b912a6379c9d48d809b07253c6c14f3f8336067c65e451980fa146278dc1a10316334275ac22b1aa53a7e0cf8cd69d17339c0c98e3c9aff33240cc8d7e937326944f8837b1371364e67181a71d5123ae47588e899d732f40d08dea99b73a2c66d8d92930326046758d13034634a2675c19f03423d524c0cceb1d3e06ac75a45b58b6a2602789c9830c52261a770c055017137d66e881851cb5368e6d18ee10336068c6fa4ee19eaa06746ec4da39d3e368c0d48eb490c7196c9f546519dc2218c3288cb30356367a770cee1033e066c0d18cc09dc34b9c0ce81a1197119460d4865119cd218e66f86511b2d04ae3a7812b10c53b2620b83fa9d8706346714ebd8d1a115a657c199033a32ba66dc1a719b533de67b84749c331acc1214e0d8d823d52259ce0d1e1e0c64768426f84de12ca6aecdd11e7e3d3470c8f4b1aba342c20390f69b4f28241bd8a189b2b292453b8377142d2f9e5f38ace9b2305448334933926636446ca82ed1b2d0bce6d382f31ba20bc47614d499d5635242318ea49b4f0bcc17782ed1b4d359e6b38ec885e73af46e282f31e253b5e20f9062974b44bc20f91dc91872e9476b43f987f2230a5d2c0e517493b5e5d280e901c2338a2daced71f0a16d47c14ed78b7a17247c6442f88e6105c2174ed5882e443a708c4d50c49381e7038f1b1c420c5c7704e079daa38441898e069dab0c5418c8ed49bcb0c5418c8ed6830709340138182969700c401a8de484b719845a540c581120312098c0e70082052c098825a9a6f010469b51dd8c8a089c9d2442f8d6211dc239842f07f134de021803f1a6d3a063f381d28097012c10e807e9bff38046ff82f31c1924ce49982ef05e23a02700c2ef05e2380274ec5bf1d39476e4b88b5d0f222d3a6a2c9711a89446604191189e4710241ea4d53808e3c8a6a2cae30f222b4206bc0d701c6354a67ec22304520c1267cccfd0d7a33e25d2cba501be039c67c4ba599b6038c7444a7d974a351406b8cda890f121c2418a7c9d1b011c075807e9b7f3a2435e8e8c995736fc35e8db6974b037c06c8caa92e31e2c4b8476d974a1db2123c24721fa0a8a8ecc6450fea01fa8e7c04d082a01fa8e3d0b71f9e0c32654c15103652fce06d80e11951031606287b317e546f608481409a4b1b0c69251ab959e006c5de51a58d8637ba7ecc3571fb1135e260845f09ae1eec5bd4e3b99ca064c71d500b838a402a8d1c2ef05e63aea8cad2951fa61a149ae40af842202ba8c3c29322b308740fd5155a7360d228a2c987014e285a45cc953033e22e25f3cadd090e120c5f350cb8e5a13ca6f3c18f032632ca4a9d0cb12a5002614080089387118c6f34443896a110c0d389c2a1ef118c87b44958de61bb424a8776a27f1a6494e51358d661dda898c49b228a1d0a7bac0f31ee944962cd93788e131c248f7502d8e1e1cbc94d4cef99de) (q (ReplayFast.packedGroup 6 0x11d26d1c047009a11ca6cfc49921910d7e90889fa857b2df41af823514050ade15b82bd00fd365e53a83931461364e32f86650d9d1b3633f86cc9b0711643674d818d4a168a6b6cf9f1fc12d360118b4c9acb3f0c5734a899f862b7a23eca8908fa2a6234ec69d0cf208d46cc88a320ee1b6c8824d5d8c46482214cc29920b9355e66583951441352620181b69a2b399468a818d1bb51ab632e866908a90fce1f986ac9a870f0420083e89a5b109c87749ff8f221e244ff4d25831a2e420d9c14b036533ae07f92fe97f72fec5674cd3893a3e9a4bac987131625d405589729297039c4a549358df224d2668c749271502be0a980ae99970e3c84c485d82b22172478c58911e12496108892499670d4c8e14c4f92e2313a14dc095053531ce0a4927a854f03c41534c2f82ca44ca5f1c6a7224d1bd637886f4952f086c61747b99efe1ee2543c0d922150036074800c94471c1c77b49978f1e2f924c8cc43022d263e4cb89910156263a505c6e9277927b656789ed16f127ce18a83131c1125de2e490f48acb35b45468565155923e647c8e8891f723ec3c78789140123ee4f9878113e123e665581a719f123ae22e84611a590a6e14d8fec91772a5c45d8be3071e2efa45dca9716bd195e917931d270e3fcc21386568ae315c473a48558cb61984150470da5ae45ac19b411d82a204722f8c0f70be1180e301870d10aa367c0c48d8c90ab3d540cb8d808e1b180c6f7819b1c79180e3018d971eaa3752301cdef1d36061472f45b582ae052c709458f9f6645dc1ba41a38b1e06240d18c748b1f326c0c58c728ae3393c3608e7c86d30da41d6453d90c2194223cc8fb117611e466581a71b0111e60ca8191196510ce2198d931b3510ce6758199033a348a217c38106fa2862120c19119a1035e7d9917706e100e61209173007205a406b86b11c52145c2178ff70866448406540d78482035c35c803902d2145c20d8e29127644841668f772201035e1209173007205a435c85111aca11e406b85e31e22440206bc03902d21ae412091731aca11e491f80d70a224b2c2ed81291d121c34221897688f3035c01c81690a2e106c28886b9048245cc6b28cf908a64dbc2ed8571172236fc0c3897681af38a401c8169261e035a153d30124e9035e01c85110d7209048b98d6509f233e41538dbf26de2e440c380d6854f00e435c824122e6359428885db1d123f440b4874f22021ef4378853b27ea2712146ccd31edd031e5058a5114462a1c5338a8d06fe20b201cc2a700721ae412091731aca031c23c844f08920a3422580f312763b7c16642a7818e11e401c86b9048245cc07980bf0172359401290931dbd0a3688f828d054d00e601c82410bc6144223cc0c7048245cc3a78479250610ba23cc479007209048b986b90a7a359428885710ad625dc475893302fd14f60638da30072144435c824122e613e46b288eb01ad11e601c824122e61ae42f191651b7e32ac744819d1e2616d2221c8f90aa2155c5564039888609041d9877b0cca196c063816d2432176c01c90af08a100e61d987790ef6196c3748039262209a44a88602888714f406382412432176c221808d126605fc0bd842b08f1110e35c824122e6359490c85db1d1244842218ec9018e4c743b38b91116a163c4c1897d12f23c4c1f18f728a7b09048b980c701e21ae405c920f011e14f476b92888a7b031c078923b048202e404892190bb614f48b99121088613e442a88b599563a240c88b90818f22d406385110ad615c42ed824112ee360c499c39d231d22d612080c70a22178c0b68932818f09040638bed233d031e12091732242031c358874f085e38a476744438d6210bc07680cb004a10cc45a40c7818e110c28886b9048245cc76484f91aca035c69291930eba360a692ce4d22e6035c7858d2508fe352479f8d5c8887090406383b322e644843bc86e901ea05b435c893b1aca145c166841b25d9031e120917309f21ae42888d65018e350c06bc8550eba25da063c241224238a406885110d7245cc6b2893b20363b240b685db00fe33e46558e890836035c0d384431aae031a73bc61f07793936726911f20b9355e35e86c31e1a39dc9198d568b1f1af43618f0d0b1e355a06bc0e101ad39de78386c31ed52fce22e90cc94fb2fcc53e4d6d8ad2159c53f4cd388c635b265eccbd1b12334c71c4cbd9cee334c0c38cbc9cef3b0c6cd45f1a5f201fa120c5f126de09022f8c5f1048239dc71481169cef14442ca82410be202340bf817d021e39c61ce917e9b4738a491d4ce18d1a3fac0bf45f1848217c428885950b3605fc8c6913a956707fc1d581fc8be33384120874f0d7214442ca85d524b6114c5598d650bea17c46d14ab38a22166c12085951d464e345598ce10baa114c20d925b02fe47a493690e123f23e0c3a786851276145c33781ff02de35841ce8e2912761ae415483bd22fe0b326d1c7270f623da26a1cd431b7d3386670824121f614426a1ccf9033232aa670c5110bb20e742cd9079232617542ca84f910aa3c2c6928a8308fe3a7a487c6bd0d863bf2172c2e5005912de48782658f1e248a120c26504821dc4754424184ca12dc1204933a15e114a25bc6b920f235940b485172202106c8df44299cee350c22f8e7084cb14442cd84b7245e17542ec82410e9e1ae449d8e291b46) (ReplayFast.packedGroup 6 0x2efe5e08bbf0f1a2eda31fc63f03f533d633090c296c32f1432a8b1b26ea3be25aecb6119ea2d725b0c7870f1a2d8267ac78316bd09d636886811b0617e413a463f8c7e080a5fcc21917f1338e0798ce2999f3a540d08d02996f32dc0c981a51b0932de65b818f199d339625983150626380a671cb1d25313376340903a998b186c84a4cbfa202049c0399148834f34240d38dcc995f37944f98e129847370467f81a71e2d306e78b8e57032634125d8cc1b1762337260dc189033e333a5f4cd791b560c646e14bc788c202925d8c1931c6901b62fc806c973f09fc5f44b6982b6054c6e94b2585063e2a586cb69178e2c92584cdd51e2e3df45864afb8dd21bac27849a59a1e2c2472f45fb8bf62e7c2ab8ba28bf7159c2a88bb080132bec2fd8cf3195e002450041ab9d1636ec0d589a48c5b18b460d4c1589b6431a146c28d08ba11846b549c391d6270c69749bf937e32fc0c38d8a937f06640c28cd48337066c6114939906e3d2a32ac655127226fa596ce99182a3972129c2531de92bae575837d07062cb261ec4611ad1309e72e8d0d031a374a611cdf51d2d2c061bc8383160130560c38d0c981f468c6d282ed1b852fa61418d4c9767396c6e8818d1a152e860c98ce283372e840c4819b1b112e8671c818f1b352e6e7be8dd4971f2ecc6114b8d9dba3cd41428d5e826f4404093921b026d2e2e046865096eb103c2844b2596d22dd2586c9bb161a2c925bbcdd305e23b125b2cf51098e387a5acd2d31aa12c867308dd7031a344258ec0f3236249e2584c18d1ba9072e39583350672072c60e4aff9b6a33d40c68e4a927f1c8449f4afd96ee29cc0548b648b97170c2e58ce5034e367257dcdf11d5e066469349e193c21e0c3c38b8a94472e2c1c48afa937f0e044df49e1971e1e345c649a193420e1c1c08b208dbb1b747c44655927219545b7493987060de41c38b088dc71b8c49c838715fd130e26184c91c3523968068b8e8faf372468381a71e5102f605e87d7017d233691d8e290bc9215e983865084631c7411845ff87c617fa3dbc67720a5115e33f84568f433314684474385a219d451140c18b0a1d2434c80c084631c7c11846e3971e0e0c58e46e18232367a36acc0f01522e6a293c6d50a4d1b6e61e8ba118290c2e16b830a8d772d845ac878516b919561bc837d15f918ae1c78bd684631c4c5d340c187c617a424d90e717d23a6c44180c10462225c72682a88a530a148e245278dc21b6c37186550a4d133661380ab174512163bf8b06890323944644467870215a46b644658aae1d0c0f388cc84730f8c34c87210bd2126c2c284250a52220c4408857112e21ac2338465090a231426584cd0d76120431587a113c233443db82390185385e7a28f41098a385a294c5850a513aae1bc88b69d5345a40bc4b69870e0e045b44be386c2408c5f14ea78aae3a7e24d87170b0a0f8c87391311106225c39d88c4952f2a5c18547c189361f0274ec5730ec53a6e21290210e853a16940833e8cab1d2c32a452982e614a2739c73b0e7a3c72732c67f21ca46445f14e4d83c6300271bc0bf1fa649e4223867f012211425a7c77f169d35b662388a49a3705a476a48b7872635b445b4ce983e649fa661c11919552d8e5b18d1b19d2066c6614e318d4e368c6f18ff70da5378e32f86650d9122be1ca88ae9b9f39646e6818d1a1134766f181a51a392d3e1c98b4e9a4b33fc6e0818d1ca533e66558d2519f130de3a8865f0cca10ac94c49b3843e471c1ad4871858a21c2281cc370a0626ca61bcc37184d3686018802f197133b611281e0830732e47b38cec813302640c14487a56e35c223ec48708f9328e6d08a32982330446514bdf8ba22f7a608ce9d1821328e74e8eb10b763a9a58dcca3163a1e3458d4ca38f0e1e0c58c49538c86190403f4135994604d21bbc37712a507d6045931d03ea00b26d3c41d1d95337e16b8ff490b30aec42c4c118b9a16e47554bdf8b9a38e2096c31502592bde2e98e7293e31a9c15d82cb229e4b7a1bbcda706ee0e1453c499393e22bdc4c947f3847e1fca5c0c5f90da126ee4dd8c1096f316fc49b4b51959e2de43c2909c95ef27c41c3838915ed26e656889b907020e1c5b54b1196a21dfc5a749a599be065471b4993934a0e144c949f1962227c41c18b8096db01e48f549bb97be12b42578dce8ddf1bbc37b833891f738c418c8eea86bf23ec1af4995932a26ea582c995160a0e0c5b64d979b2e2b825e3c379178d27064e08b7107022e3a71ed19d135227e41bd89ba9b2f297c1c88a749b1f365c5704bc9946e422c53d4b3f95422f2455c41ef848a0e6c0f74af586aa0d4c03f49bf87122bd24c7c37f131d26de4df89b713f92cee59f8a78934326848378b3a98a7363c57145bf9c7a314a2d9c5b30b7d38fe11a88a28b7f38fc2dc85bf1d5d38f62e385cb0b863a9a2d9c5b31c7938fe7c385d11d65031606c80c49c7b170c2e58eb09bfb2b9453d8a6501522aba6dfc681208936865138a1f015228826c7ca790156298a6bfcb6121362f926a5c6a71b7e440a679cd7f1bf932be6578d4a940333cc6d981991d0926de4db8a0099b333646d08ce9031a38fa66cccd91b1e061c6614cd98332061466c46978d2e1e1c3c68c2a8d2f1a5c6144e098d4a492a6f7c169277d376e20f86d09b0719fc6c14dbf851e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d347cb9129169641e496c89370b960022120cb5104a60a045a7910d076203b467a921327ce3f0c97b86551b9e2bfc53e8240969f0a0497b8b4e96bb0b842d54b4f9172094e140806b1fbe14bc5a68b5d16a244340768b4b27e633d490993e719da33fc0d38ad304a62d82569cacf1eb22d3c56941a7834e3cd25aec2811fbe01ac29783bb16970ec43284b258eca1a2c94c428185020a6a4ffc73b0e7e3c82227c44f1781186656e8c210c59151e6798ef885030a0429fc6a51eb90a067e1828086772c944ff428189260efc035833b0c3203c48b7883f03820194283852b1f860a0490793bb004a19fc1db910320b6341c5ae85aa850301ac30c83bf01e207042a381470ea245bc941883f050114061c3838114750a0634083b70da2492c5d6905b0d4617e41d683110bee075c66e8d3705024e7c4f086970b9a04642808b33169636dc6e28d2f01b6441a140cb11273e278434b81191b7234c41408db08a0f1d4461b85070a7e1a9c7f1867f271235548bb46199f861862592cd2110e234524ffce671a2e06346ee461986760efc2a38a67173e19545d9861901da20fc61388718e7e45d230cc65515fe2ecc0748a67042a368435c82410c3200fc5b48c27081e3e2c592827d1b9e0eb4188873f201d186632a81950c322692120cd2b195a063469f4195848232e40ca8d86867730bc780810f077e046c078916f27fe2d340358537232e1d44438826704de36fc351833b076d21c603585370ea20efc617811b1e02465c90b810f01e220fc8b793ff011a2d3429a88371a4a0edc43885ab06760eb44ff8f1b2195323e33f939496374da441f42539636171c1294c2f80d614bc2a38b9f27e619545ecc2eb273e1a5c6ea811913c12e7e431924e965b14445bc4b178f1a2b9a2b0cca31bfa23a42b08c5288fb11f449b49ff8e623eb2377cae30f062b922a3d309077d113e3b28127269a440219dc5ab1fba0cea035c17f00d6151c1da844f25ee22e2227c06b0a8e0ed41d78229089e1bbc7e18d108ddf3eec8a18167004e04144ff835a889f01ac0798547076a05fc2d486ef1fa645dc05f8023003a00848a18603089e34443a68ce317b21ad47ba46ef80d60b145a842a995660aa22a3c5470535044e0898a768d1303d4a00419f965a062671d819f031233522a3c06b02fe0b142a386ef162e1a245cf8fd527592e7e2d2860d0b512c5e1d988b88ddf151c223806b058a0b2c0bf8fd3017e19fc58b83b922de2e7c15d82c50caa30743a786ef1402323a60ec2c5059635a25cfc74d26b92c5e16582c522ee111c1d986031c6e1d342ba490786c2109c8118d4a8a8f01ac1659401058a32fc7e1817f0aea06aa28cc4fb129902f628c861e80d7151c58b806b017a05fc45c910d0762310c9cc873116a241e43bb890710c633e456e8b051a261cec9b48c2696a33f0c2494547962e01ac05e817f1172465c0b5854705c60d6a58bd2f700d527fe1a993990e620cfe60e833e888f1a9435385a880d70a6c0358447017a0edc34485470ee6168a035cc2f00d522468a28a8a863728c456a831b14e90cee1d681fd0e620cea2a3c25d0b5101ae22380bd1a9a01ac7e185468d13410c2a3c17f0a8d0fce3c8893680d701ac14dcfc3178101ae6c08d4d088e02f42d483bf107e01ac58b8891017a111c82591970b5201ac344874d0b4e05fc5a889ff173e19147f3904105360fca5cfccf9173d2c5e05e84471a9a16a41df883f162e01ae0bf865514ce309c249873f220601ac2bb89a49a9b50041df4cbb9412286c50380ab142d30be0399100888f111c7e18c2e888f3f0c6a6411382e62b1205eccbb022602f40bf84471abe2c263a783bb0c060e843b98c4322ee49e405f44478e9e0efc1db9197241e4eec1d087730746008c0fd84470d124d72223d1972776008c0f080f122ee483c41f8ff30caa15d41758447161135a68bb8e3699773f0c65d4d5f81e24432688c17f0aea180a65dc0bd185f38245e0cd452645044e61792f7077d02f62d480bd232e412c61780f1221a20fc089920f22ee440c249874d0d123f9c3228b5113fe32ac5cfcadd09e7344439f8bc0822702f4078916f107e443461785a70b5205fc6a6874d0cae47849fb83b70dd21bac376857309e62e7c08983f1197535362d48b7f092502f67e185a902fe353405e86031abe15da05ec0bd1abf440c2494d4d8b5205fc6a686030aee501c2494d4d877e16a48a180210926349686e9103017133ce7068f48996f04fc0a1802702164aca533ccb71a49151e2bb85470caa2692528ca8f1516299c0558a50997702cc213927908ea08f4026802c98bb328c6fe83950726293a5cfc46d0d6a2d76279873107592d662ab8e5e9663243c7a686bf1de91f565cf8b5889e3005427842af8faa0aba53ec2831621002653e8cbb001232d2588cb5d16222b3a500cd4d166100266798009063228024ffc9ff15ba1e1c62e4d518d46493a6a6c8bb0f0e1e346bf4d219b8634040c68e549a23371c39d8dca9a1b39546e1818f1e1d342e35482b70d9d341e36886cf08321a8c1fb45098e7e1422672cdcd1cb2064479a49bf847e45da259cce50966385418b8ed890234fdc3b18689102125364df894c95ef174c2e88d21030e2bda681cadd1692267c5c7427599ea09d267fc99316360e0c4f04b1f85e22c7a5e0c73d1be5) (ReplayFast.packedGroup 6 0xc5c78e43f18e1e249c2d484470a964d7427083f10f5d14de24e85368a9716a4223869326f914de7d393d687bb14dc39f83dc851f1a9c14786ce888b1e8c2a5439780120e5c33f83270889191636288ee8c5b124c15d8a008aef314c57343278dca0c9a129c0090e1e16a42d58751099e094a055ca6901562a7a154c2b505510e5e1cb85768c330b2c33386610a0f254c36444cd977e1e0c3c38bbc87b313345e642eb94be3ef453a41ad8ede297a004c50707b20bac004862d206e47ec0d686ed222a18620d6d1fb0ea620341b98667049626fc58e93bb035918b600483d9242a141a30cd20f0c0b02fc94a81ac8b970e0c52545c39f664682283c3d90012141c19d456fa41e02fc94a8e908a9716a466985aa8a8f1b3c925867f24a50f667e1861d00120bac2a3811b27fe44cc032808d0a960e74968917f021e0f622a5c49300120bac2a380f1137e2ffc19d45479f862f0417580090a8e152c1aa839d27e60cea2a5d3ef13220ee22a3c753091e0b8c92988610cfe440c67a8d930da211142d487310a5e47942fa84508a6f3a8473381871a2d14d68fb84fa8a3303d416642eb89e60bac0048507873a47d2281c67b24ad13ce7e1833a895741b419d447597622662222c5a720ae16aa219c4330e321c7c572443394c21c4c53243dd980a39521b5ce850671026e04d853702f90d56297836b06a90bae7e1861d05d50dae3a9839d06d60e5e3d185a886ab14bc821854a85d7002442b88132096465c1cb83dd08660ed407a8faf107e124c8c69079059a191411f88bd0d62496c175835508ea2f9c4aa84f3034a34121aac355184510ce00483dd232e3ebc1db849302d63bc41ad43dd873a2d421cbc857232e204c004835d0fe64fcc21992d1088a0b2c15d8859076a45bc41f81c1089e051c0fd83dd0c1a0bac68c84ab1c3a37542598b8d01f60e5a255c9930a0e140c47d84aa8a0f0e1c3c68a228957140c5d18c8516cd0f7600493f30fe6204c1ee44458866215c222800888fb0e1c1c48a0488eb37ac0d28d22889f0cd467881fc888b465c1db816b06b633d48ef4433a7e600243f9885710260e741eeccff17b10d567a788711e910cfe36286c712c90cee9cf86ef0f0e2c5a191cead15310b1e6588474849b100c1f3916d092109065ef8b0a834f1a0435282c72531066e0b98a7680d71afc8b040098012066c3448241034e32fc035921b22024bdc03c807313460ee40f0839f064627b2035c06b033609040d38cbf1f761d4400482cb0576500490d81ab0a5a0cec836867d024e4bdc37486ed004e00841268f990cde078425586a513d90cee03581a70336090465f8009059650040d5852d24360aec3a881270af6009c010867f049a19bc35282e183c24e7a161c26d0e7e3c62140c6c50d8e1ec2136c73d0e763c52120c19b00d6002416281a7089e066c00482c32802069c90d893703c3067c7a38af717be17345d041a7a60e066e14d806b0336002407a81a7048207040329197058a4a548bb81e10d4a11120f0cfd30046078494a867f0ea2141c2258ce30d8a1812120c29b0012066c0d380f5107e0ecc03582c50482487c2cf865509f6309a120c009058a0aec0cd83b5034e299c07a883f22de0ecc120906d0dd21bb419c826d15d60cea136cc271b9e1cfc45d424180120b1415d819b076a069c53380f5107e0ecc32a8c271b9e1cfc3778ad2834f002415590f9034e21844088203858a2f020d3d0f90336002407a916f0766069c5a891f31781069e5a680f5107e0ed41d9919705760b1442c93f30caa078461181a704820b8c83c820305d627cc7638b8d163e3752120cad313c22ddc2e18b9a833709040358009017a09b414085a103360b843b2847c85c3002403580bd048209b45e0428180d6002405e824116a209b63018751058a4a542b7867f0336195467186a5273e1a5c4f085d317e90906004806b017a2184162826d0a5e1d8c5e040bd917214bc328400980120a046af92f700120a0403580bd0482310c17080bf0eca2c24193c9ed1bfa1e0c62942e18502090403582e10012310c05e875107761dcc7048b2517810c7e18d8a5e85c3090405e806b0ea20eec30183ad0a5a0b8434581dc85c3485c249407b80f601f41ad4273946a28dc3bf8a3284830eec1408355074209045a886d11f8619546288f47126d090603580bd0502180c295831f064e0e843a88b510da224845d640bd80123c04084810f169a01ac297828104e6167c1708241188602f408b85bf27ee2fea120c3a104810b861718c431c12045a139c06b0a5e0024139849322224fdc929427380123c0400f806b0a6a14bc29b930d05021d441dd82e118860eb491d81170d5208ec33f826f04e50b8604686d1067e494c33f910308a216ac2fa82e0867f1b445d68d250bee2d72129c5bf13d9002614092f7001109061a9872b067d0026004806b0482167c140825307ba465c825910d0762495462190790e5619143bb8cf910c62c1430c8c2687bb253c65e86c30a2218644a64253801201ac120859f05024c342978b4b20f2094c8cb904b221a49543228c4323e61cac3bb886324b619541ee82eb1e7a26ec6878f490a8e10fc5f7425380d614bc00482410b3e32d421986c315ba14442df862c80130a0497b828104820b8c621910d00d6167c05e8519221a0b8c2d0859f0a5e)) (q (ReplayFast.packedGroup 6 0x27c1b08ac70bca027c1b0856b0b5a15f42a1867d15c62b7c33f91030d4e098425e817314f21d4c11d9013120d12f651a869f15762ab42b991c9188a220459d886506123afc52543618ad616b42be913704bf1e0427090252206501c130825f0efe2ae212fc2ab0d4e150c3bf8aab142e28cc3828389202219dc11990151f6223444678a770ffa21943a9825f047606341b083cf0979027e573856b159215ac2f285ad0afa150c33e8ae515c22af45579103280e09841558a1b0ac228dc80886770466405446888cf02e21ff4432809f024d19f635c81ae8cf31bfc3828c288cd725fc4c38e9f130518fe33583728c0b198433386c88c072b0c3c58ac48b6316c43c58f0b14ee24645628ab904722b5a2e5c39d20f21acc12282a9855240aa2d8cac315ba2adc54c8e9f15a916a61c08389160d169e1ca8a568b3b11f42e58a188ac3169c573453587760efc9c083ac8a5b14d47db452b804a00ac21a8ccc8923212c2484485858a2e044b34481971e2b72222d12b1d2244a21ecc10922be4ae409f4037806e17942ca8578817b0e2405e42cf846e08cc5044037806e262c4c481798efe261a01bc0370b621792093c4fd02f204544a640378af21d442b085e50afa14bc29585930a5a00dc92782c5242e199c35186d10c4e049c1ec418989022b92093c2c527de123c1c68373077e0b3c1a08127146e2b6c83a8a64824f16a422288dd0efe225c55c8a9b118a2b5a01bc5790a5614bc2a18127186a00da05ec381141100de2be8751090a14f40c480bd1e0a00da0c4c1890efe29e454e8a19151a314c59d859d0d3a292a29ecaaf153e2b9c5478a7b146e1c1445285e920262b6a0c4cae514ee28cc1c98188890b0e341d68189090a167432a90130a791676816853d017a3c14255453d8efe29e454e8a19151a2b6411a86790bd2228a242caaf153e2b9c5478a7b146e1c14233418995ca2b8c53b8a1715162a6c2428675188e38fa093c5790a5614bc2a185ff024e06242ce4481955e2af45738a8f149a046475491b487bb2b945718a49142e2a2c5198a9b0e8e19d45fb8233084223449a4901315ad06261cc8602824f3c1497b9101024e01cc01080cd03de0f740c48bb123f61cfc2e143dda20201cc0938021019a07bc013807925ee3c1498a81150902113c2e1853d07ba14d63bf85348b872b947db8474890344040398127004203340f78115071a0e6423a84810a7b2b9c5478a4d0a7a1d0c5324481a0261dfc222447595ca2b8c5248a1715722a6c24091ac87b30b145e283bf07760eb42fb9380817b19540c483d9090a0df439f80bd06a22ec21ecc5c308e902f636d84fd07b100de01b80bc8c07181405e45ffa3aa182c809873286fb2f841be8b18890b0e241c084848b870e2485442c393fe39cc7b1426d84da0b0c7a945b18b2215e22d5c44515cd16a63b684a50d3e28ba00bca0d144e295400b8a6a8b4f0e2450d459da81e170c45c457b870225022bac7210bfd15ce5638abb14c622bc51a45618af217942ca81af835e267c56f878515c5151e55b8a5f15be2aa45eb8a748a7b2934572834514c90b861708add13f61dfc4fc42e185c2307a29bca770722298229aca63072a28d2270c7130e3a2ae2255c35119bd11d662f8c3f185506be57281af15cd111654e8abb146a298c5c98ad88883456431f41f5808e07d21b4c44106d1109e378893487e3052c7d443978832251a1b4c0e30b610d5629e8602867f1c2c5d243278b0a44c217ec77f16750b864cf878513f9099e297857884a70dfc494423d8bb620fa0f0c4e90285069e3c08b3a83470424780412b8256068c352874f183a068c09581e100121c3c35285a320da1d3c2bd8603034e3c120f0c6a50a8e0b1443041cf803e19f20d1c1e1025600240d181cf05b24b741b9808f25aa33d20d1c74d0ea215d40d1423b81e62c747f141cf82560024387906d039e15ec11d80f3058a45dc1cb423b80121c3c83681cf0aea0c9c11d40ab953602ac529423b839e0024387906d0af6440c2d541cf83c204ac30181cf01e60b148bb84451e09073e0958b2d03c2180c004870f20da4a0c0e785a9088e24dc129867f0f46109c36683f104ce08ec11e8c0d198a16341d6856084a73c147f18073024600a498141cf99a6073c98185368347068c63d8c6f032e31e20f0c12b03c21d4c941800905b21c3c129852f0b4e16a42b984e108923032129c00905b21d4c387906d165a133c2df939e83c304ac046800921f205fc0bd82dd165a1b942ce8252833f3ff40f483350e5e4f1a095c0090e1e41b409582e103c218340d58511033d0b86004870f09550786344812b25c20ee2095c68900121c3c83681e10e9e1dc4801812b03564ce40cfc535033d04ae004870f0ee20e743b9867b0255078617083af0d120024387906d067e06ac23a835505fa07846f793a10d5a15ea0f0c19f03c2276a1aac00905c20ebc15d858d060e0b641d6433f875e0aec16580090e1e040c8a78355110a026c19f898106d20bf434985bf159e1cf439d8ccf1e490da62c68369060d0b8617083ba86030df41c48a7885c31a2c0d5868900121c3c836857b0aea19fc2158751060211546f782e086031dc418083be8d27133c68d8c0d0b551a2e34492e1077d1a26004870f20da22e430e865086ab0d5487c467d80ca048a2a5cee31c46) (ReplayFast.packedGroup 6 0x2b2222cc2bb073e484a22ad14f10b242349e086d0888b38a40b1813f0a2e04540108ddb058a3f4a068c261263a03448098be2886b05a491f86f525d6378c2a040258b5a175400b80251266097e3aa81ae8463087c93e40c78772445c1df4025802e16b44cf85d50eaa37f48318039224211f200bc5ad002e0094118893b018e175427a87530eaa150c2bc85ef04760b1422282c51c52175427a825f26de045c4b5816f0229097e16c836f0bfe0ebc37a896a8463175427a8753046108ee36893c1077d08c633c85d50eaa150c2bc898b0bde15243018883110e1e6444b907711a611547af8a1a822b42bc28b8459083e417a04fd1b70736425c1de40258b5a005c01287551bfa14fc352874f0af205fc831823b203a139c45c4025804a1dfc5554025804a005c3b382310eaa150c2bc8975167e13a404f858704bd009600b875504c215e200bc5ad0baa005c27a8025155e00942d685d5002e13d42b584f90a86262c55e84970c6e1c3c779936f12d605bc9e090af27d100963bf856b15562a2c2d6893b002e031c2b585d5004a3bcc46687f3130e0e2450b40258e0a19d47db85d509ea38a42b587550a861d6c08a8025005210d425180cb01724ce45f8907d0fe6145c0b7896b08e9045646488d51f6e2ae41e28a9b1f56404c44640c7857646dc1cd8e76802f15ac2d685d50a86149c2a3856b0baa1d543258017173245cc844853f0556031a00bc5d50c9604546fe90890a7e0aac00b9062822b150c2ea856b022a37f484480bd20c5045659f86750e0a1d6c467886511a2225c2a684f90e8a125c25d81151bfa1a9482c91730ef61ba43798711111a3eac3358a73265619ec29f8601075e189c7fa88c5097919ae1c684970e0a4d647e082d30a7e0ebc7fa8a388c9744846fe45478efe30d43258547167d192e3b38c35075a0eec16285a920c5151e3aa9013111a3eac2a34637951e2934382873517ed18466128a1b155e22b453d4603953e2b2486c8aae864f0f8c19345e5892e3bea2a4c5491ca2152447885871525172e3bf8393149236a432588248a0f19ec28345c38cf6273431b90d10c822f2a2d8cf611eae12c46f04367914e1afc1b345ad9f8600da21cc5331d4610e22b0cfbf1309151e5198ad715362aac5458ae314c246d44478d628987385c2618b648a5b29e45718bb9155914ae11c8aba8a4f4c342954503858a0efa252c77f15162a6c5558a7714661c141c9846686133b6c83541898612123c2b08188888b1dfc2e14385a26e2b221b3c5e9046e203a1b0c58915390ce60b98a7882f31dfc53b41398efe2a2a04fc49b0efe2a6c7db88d880db0b7c1cc8af50e620ef419b83390272012a01bc037013e01b42b5897e80db027c4c481790bca16642cd809f006e15ac2a1806d12fa25e48318b410cd501b62f2859b0afa1d3c3a4856b073a111483c864d06c225bc4bd84991f7e2614352901d2112168c313896d047619dc119806d133a43644b18883070a33444d34179813e262404f812782f2262a04fc367024e027c01b856b158e17942cc859b0ad6150c252850305c62d042d845038ad613a65d48ac4894b15ac5514367824e00dc2b58ac7024e027c01b85e50b32166c2be856b073a41e45588aa3152a2b0424b83e30d322b1430184fd203a189c7ce4323868a3102093c09f006e15ac2a185e50afa166c2cc8127153a2ab448f8abb21fe2204443886b20ee0c8c5318b4107422e1456c8445047229e2191c32315b21c9c35590791f8a4af41c68a3514f208dc1b3432387c62d0c5714127813e17942cc859b006e15ac2a1812705c62d041d084450b61049e04f85e50b32166c2be874f006e15ac2a1832302fe2cfc27485030d4a098484485a3094a02f411d90d912c6220433b8865024e285a281c503074641e42d84503967e13a423e8671094a258c1c0878b14ed12965348381094913a624d874915222aac5358a55084a439c37f8717070205cc16a852722a112965498a6914a64704512447d85d6151a191c5e50b32166c2be874f0ad6150c1ce864d20f20d8419186a5203a422496285a30c4e1c4411d806d119611f42528647097a43644b188830cee225c5038a0321b6284a25eca5305a228f2252c749154229545538a270f8228fa191c4a5064643644418799112e234c80884bd1462297c56a8d63156d12f6338915d0f16428c8bc8a16894b2dcc55544458c9a0b7c1d3872b1ef20eac8f390791f2a0dac5b681fc80db40047d0806d12b90d861ce903d0b9646dc222409f806e15ac2528ac7094a12f404f80370a860d842f2859715c62ab40d78a9d0e2612641308b3b11b10d8625284bd013e00dc2b585430bca165c5718aad0b5a06bc54e87130932220433f826111b221941c6852d27de1934398830905be292c38483cf2026140c1b586eb09d204ec79d8361005a092c83545ad955a4f2454e44a5897a027c01b856b0a86267c3bf85e50afa165c5558ac515361c1486c879911a6237c7af8a17249e1a8c56b84a5071a4fba25ec4bd15cd15ce1e083e8897b00dc2b58ac9013e17942cb857d006e19e42b58543155e2a7c87f8883110e1e6444b907711a63d7c50d81af08ab2b94130924f058a28dc34786a30da209d456d8627245e1c5486d861114ca078c2478c2514f60e0411b87d506c50d8604d891508a9027e01b856b0bca))) (q (q (ReplayFast.packedGroup 6 0x2254029887f0c2624dc1ef8c110b7e12942be854309f61d045f589df1556026487f818084830e841d9839d088a0b3c06380171f8614b48b982c5018a11f456e40c581522dca04cca9b01522a42029c895086a16b42cd859927ee2cfc2968d6326e62a4200bc017126e014c28884fb07460e741d08ca3018e0b3c1d783b31e8e3a4c06281f901321292062cd9501520d1451f4099859e031c1c682ab07460e741d08ca300a62cfc39282370c4e139c25e80170766138449b8511182204ac3b8857d075e3a4c16482cb0d4a0a8c2a184fb05aa1d2c3a783c70c4a116c25d846907be31340c08645028e126c04c84cb048221b4434880310fe14843278653050e0a244598317018a1bf497d8dfa89cf1a6c0f3902889c3005c14d44a5a65212f40f38ee90ba63a0a151c017126e014c28883b30b7d005e1d18053088a129449d8e29059a1a9400b81690a0d005e22283a300a61294714893b059a0ecc1d0839d054614b400b84e0894b11141d985ad0bcd014e06382cf07460e841ce838d17d6014c95293d518aa15f449b8181094a2aac7e189370f1a14b2252c2d50152151424c8a9b142e439c4439077057a3f0c1bf852c80a72fac06382cf07460e841ce82ab071a014c2528fc30b3245cc2748ca3097a20b41bf8a0d0152285a25ecad701522a9a029cfc307462f6c4d182cf018e0b541d0839d07660e3425e859f00a6146c2738aa515a22844382825289cf3d1c273852c89d31d2c56f8a19146a2a745638ad9046a19cc21288a689cf0dfc3c78a14897b0e8c5ed89a3076640fc49b851b097912ee35884bb0b424b7a25ec773182112ee1d19117089a4172252c59522e611141d0839d0e522fac27483e089471e3459343f586f60dfc57440c78742128c25280c709460b3c22283a107660e3425d82c514b6315400b83f509ce15f452c8a53140e109433b89cf12e512ee25183a114be1e2c53040c7897645cc2518755088a0ebc1d0839d076612f406384e70e524f541f081ad09d312741d984350a1a4cf4293920889cf296c01285e289c30d5483140c78d62113421880c708ed12f625d83b3182216bc28884a30eaa0e849ea81ac897716541d08a5b0742128c252c78d14c10a8e35282a289470e8422acfc314c50b3e1d0839d059e293a151d06d27e61ba415143f58b36178a184d1730d563842167c39d094a29cc8b984a3058a11543a28755075e0e8c1d083b314ee2884167878d14e23154950859514da29a453786a109360f1c0f181f9061228ec1bb8801068a32244ab43c78e4e1a943a793290c4a0f1c31e83f516061912252c4a3058a11541d783a3073a0ecc252877114ee2884167878d03ce1a6c1848a711002442462a889514d2358c53644a58946115422283a1073a0ecc9528a770f1a29c400b85e2894711541ce847488fb25c42cc80250072179a23aca770f1629d20fcc21d03f1116635582a327ee2f6c4d185170bcd11561ce844f9f8629e2222c39d12020ebc1d183a10766111447e87f500d211241bd837f070225bc227893d125e140c83f91ae889f11241558455058a113a22ac23712562eec0f3869b0612200439e934a889f1e2c48b44499f86248a222c3a30556112422288f688930e8447e44458fea20b448944358b5a177a1eec403087e4bd45bd437d8e8a1eda1b2c5d70baa00da184c3b9077e0e3486942d7809243a212fc72104bd07560ea872b0742256c9f882d706a2428454b42db87023f1c11a86d906ca1e6429142a38eea16b2069d17b21fa034a12fc3e30bd21d2c24d84251166460c3d388530a5219220cfc351033d08ee2d4837c83f33fc416d41898d76267c5ad878b16bd04561c0817316b1002e06e845f001501b6012806d0b5a02c6286850f1a9d01b62d68cf50da20094287850d0baa04540c487310eaa150c12e80b10ad6168c351806d0a1e07e413a80b512a507e61dd838d077e0d44308877f158a2aac54d8a3314ee16242e540b19b2615e424e8541227608ec6c9849d0a8233d436887310a4e07e492980f715ea0efa036c2df073201b4326906b06d63a8c89d8109016200b211dc48f215601b20fcc6810be2341c0d184f68313423415d905b03f21b4447085ac830313a455141158b5a0094287850d1a9e364c36985d5031215ac24e8541186a04541df9097045a0b6403f8abf248606044ae418988661d542a1857904c2440c2d186a303122b145728aab15363edc4b041898c4e13e43bf86ff14ca28dc56d90db112e23049fc83be830317e407b8f7724a504561d683ba817f33d41514025804a02fc5f680d18baa16b205fc25f0b5a38a42ea80250a8603442b580bf23aa0c2422a81ef20fa049c247875503121dfc1ee40bf9c5202fc22a907d08b2049c3aa84a50a7902fe21a80bf1172049a05fce29017e0b1411d40d18b5a24ec71480250eaa15e4130844501a20b7c1cc848f0c9a113c0b78115022e163a068c0250b5a1d542bc818101a2049a0c0ce2902d2486c08a83510a0644b2068c17f0b5a17543aa85791c520344872854904c2150c66c81811bb600f41628475017a13843bf8273158a3ec453b41818eaa15e422485ad0baa38a406890e5004a150c57a85030a92098433f8e29017a45dc7e9802303021a8c64f866e830324ec0fe925f071a11d43bf8ac514ee060455c4475953e2af45728adb1d3e) (ReplayFast.packedGroup 6 0x14f61948c7f03da1fc43f38fbb026b0ba417f813480530c44028804f00b631842f685eb0bd200a46368149029a31ac644854518fe07b43f887e70a7a31c407f857f8026158604480850a93319c2a3d28318c514f62f68813113e14f22a2c02918da0534644814918d63184195c32b0f7914f6174813583a631f2014c31100a2013c02d85ed0bd617a40148c67026a03e4084810118e231ac0448153002632243f8832903da31fa09ac31100ba016c0a38c610bda17ac2f492c124823ffc26084d3192647341f4884d0fee07b409a402980ba016c0a38c610bd617a40768029258249047ff84c109a6324c8e683e9109a1fdc29e813598fe0ca46448fbb02a631aa014c05d00b6051c2f685eb0bd200a4010813b21720404066827d18d6116c0a98c8906520cb463f81eb0ff2213c1f38c93082e0a2409a453d8bda17a40f581ed04fa0c440658021203114a64fa8f2c8a4f147c0c589e68a4723945c14521a2be0cda283c3792279140e16984fd09f7125c2f4872115d913a639891cc88930d449f883350e62428201dc03b0d461122273c51303a9138624e85911b26150225cc567023212e2093cfc31312049c087cfc3131215847e1898909c225f462a810f126d1386270893712f63f0c4c482e3130e418c962839d09ea1c9c892857d0b2a260c4bc8a8512fd13867e18989021f1e344c3401d803a043a26fc01d09bd0a3e00e828e81a300740684435803a10d2063c01d018d090600e824086cb00741b2406d803a01b225bc01d0a0d120e00e85c288ff007468540b1803a02c223dc01d0a4d112600e8f90888b00742d64025803a009201bc01d006d10a600e86188753007467b43a7803a254a15bc01d056d0e9600e8cee85cb00744ea4249803a092216dc01d18250b5e00e8950858f00748c0428d803a0e92143c01d0da509ee00e8ef284cb00744ac4243803a3bb211cc01d1871073e00e91128303007413d4087803a41a203fc01d1d1d01a600e8e2e80cf00747164065803a36b2031c01d1ac1013600e8d4e809300746664047803a3fe2016c01d0059007e03f801d808e01340318473120a0b6c3fa801d05ae090c473801f126e1d7448b88e31216244c48682392326240200fc2db05ae007c2c085230072012200fc2d71215007629184e905ae007c00e890a803f011c026806308e6241200ec52305ae00e43fa88e700ca24dc031804d003e0074023892312260ea433883e3051a019c7b8847f120615ac0e7818102fa37a40c78e6e80cf013402384e7098a13ea032c2650a450126031804d008e01242418087050d018e032806305ca090c48b893700ce01a4290806500c60b940e082d71216090c48b8937009a1fd401c8913058e241424183e31d4a17447b642c785ae0b941d3804d008e24c4358847b058e3a721d3c243122e12dc172c2d70486239c032806300ce01a4222891711c6242c9bd87f50b2a140c489890d120a08e41d3890085af0194033806300d2112412189170a52239c0328063009a007c00e804700ce01a43fa859912d24764281891305ae05f4486891d120a18a40e789090aa210a427082e5051a23ac230845d0bb606146a345299f86090c6a289168a47090c48b45218f124dea232c6f91fe911269bd84458a4211221d4c8e70ace2422121c24305b71124032806300ce01a4290937a84870b6c12188e700ca018c0e0812a85b7090c2be86a50892239c2ca83a9120224342ab817305b6493c47a43a9848616542cd85990fea0e9e22483a70752239c47e89131216241447b84651219090e27a88e7009a011c86a9047071a1a942248905123a240412184450dfe23dc2d18467120514863bf891c87530ea429044e980ca018c033806926f61e0449143a78e560e9c2744521a3a22bc482745038b36368a265c5850936132a27dcc3d1ed902fe35480be89d30b7c87142c7809a011c16385a489cf013402380491c56118469d4087810e3dc2270c04d008e3dec6ba845f1f090b9602680471ee6118c6b7424385c61a943fa804700ce0aec1d18242821f043c172817a851b0a346b944df8e1e1ebc37d44bba35e3ddc89c83571f35097e11b825e851f0e6481c8d4f0775091e218828f162903462eb80d081a7034c12380cc894b322c26f919e88fb0aec29f446d8212461209ec15f1f9218bc09e44698bce178c26793c088b3062c85a42cf8202050460b82ce87bf100c78443c788da3c0a18ec2ff25ad0c260a59226859f134c8be42cb82de175462842a3838215ac0be817f021e45fa144c22d18990a1e30b8d3c848306fc0de807e830324244b1890c818f00dc2f340c5895e1412029c6b50d5e0c3a00bc017058a031c1678445075e0e8c1d0839d07660e3402980c517d600e455480a915b9031665182c50556026412084bd0e4e06040f183090a2200e422c8adf018a2b720c0c72722e6328c350823705aa0aac14387ff10fe209c454817103021c64054881715520d1401c8a3f03f20c220c0caab15ba00e41f08599030215fc49b42418d4208dc16a85e90e46079c5dd84e7050e086440087ff102a2254413831d1ac622a40a680ff167e04bc0b883e10fa206044108241015230241a7424195521a445554053859e0e8c1ce83a1194608dc00b80c705aa11141d982ab071a09047e684bd0e461a6c0f38bbb09ce0a1c31388010ffe)) (q (ReplayFast.packedGroup 6 0x28b42608fbb07d20ba417f884718fa1f9c10981d28177325c64a85cf01ce05842f585e9028e318c05d8c6708be1af412640bb805a17b40458143263a130414980bb18fd051e0cc812680a3325401680290bda17ac06a80f501de03cc63b8c6718c600fc041802f028e325c20780510f2a1e4c07c914a828f05840168c61028e0b3c6354147810600b401481991296040627f8c9c80a303d463b822902c2325401685cf00a231fc15c81fb233200ac011802703ed01461038c7d00a231ac080907a80a303cc63180ef18ce03d463b8029033207b41d78c8c805b00a40168c9700a231fc0a38161064a32340ae8c91034631ac0f48205041a08246508c81010e03d407780f3192a31dc6338c630b9e06640f6c28510a107a60168c9703d2103c64a41e9862217b42f4805118fe07b40a381a30ff222843fb8c6b006205746488161008600b464b80290f3e03541728ca10e7618ca0d1c14700a231fc18885ed0bd204047dd907b05d231f4103923682bb057498a8c6a82bb00b464b840b028e0c94646816100a231fc18880290bda17ac2f484b1014a210441c88430fee21143e381ed03e20834104827d050a32846408c671d6a03bc20c914f192631c41f3923d08b6033c631414780a231fc0168c97062217b42f48c89041607b43f8883b262a31ac0a38c9102af102c0524147862232240288c7f041617b42f481ed0fe200b464b87f911420364650931518d61f9c09dc1350bf231f209ac5ed04a10436115808681b317a43a08219082618ca028c329191200b464b8311005217a40288ca10e82086420986331142208c1a640a58bd64f4a028c0d90276325402884e5093e324c05280dd01c6319c0fa8c6280a30364028832919120ccc197831118c217b4274810d0df50366028832919120ccc197831118c217b406c86fb239a04362fb8fbb18fa31ac17881d30fce206c49240d986660cbc63086eb01b202946498419079103661998c61192a039c4e98c76814b00b464b8405008a01441948c89005217b40528c910bf207a463e8fbb006631ac3ce82f11d0102960168c97080a011418880290bd617a401a932d00c2207c427884307d20f5427e84b1069631ac1748fba80a308841948c8906660cc4197802d192e318402b814704220854375810d18fa32040e285f9052a324406c8397014a324c46b870d02ba17cc02880770c820b344f490ed07521ee4337828d21e1036608686eb005a325c0148c610bd6130427184eb193a324c64a87a507a216dc2588c99126e31ac93a8444814b098c13283ca80a317ac75a801f192a319c07a80f308be31dc63185cf087e0292016c163005a014463f83291912051c10c84d325d63282028c02d18c2082c103820d00a2322463e8ca10e62134c190892080a3082c106804f99124f04650402d809e31ac0188163062200a42f685e9005a31fc02181ed0fde014463b813502ae319c06c879507fe145a0abc135062217b42f4802d18fe07b43f88043009e31ac01885eb26a631c407e8013010a318c6309282826b0c442f685e9005a31fc0f687f9109e17ac09a4051862217b42f4802d18fe07b43fc884f0bd6014409ac4c109b2137464e8c9309523252028c3110bda17a40168c7f03da1fc4021804f18d600c463085eb228e31c407e857e805b013c6358163066600b463b8051215e32448a38c61026a1bac4e9413598e214442ed85d9193214ec64e84b50a3e2a8a028c02d18ee0ca46448333065e013c6358031062200a463085eb0bd2130426984dd0df6324c0228157192210041f48847108a20ec3ca805101aa12d409a41578836055c2fa8ca082b3087403241578062058c02e814b109a0354410801f124a086c63e414b89ba324c022802900ba101c1eb402d809e0ca46448c6b062200b40a881571922106c0ac8ca90fb61f7c422881d124a31f402e814a82b3058c28b415782c600b40278c6b0062055c0ac804525d2324a0acc15100524bac833840d1941055e0278c6b006200a426e8c93008a1004833815181ce3252016c04f06620cbc6358185033a06646388c9918c604249a981a3011a4904269836d25a248748d0802d0cda112c1e6414b8bf232820a3cc61041608641088c7f194231f41978333124104d641f85db193101762f585e909821374649840707d1016e104820d19020b5c65040518bd63c8c64a404f80a2013c6448c610416016a028cfbb062231842f685e900a21fbc0f6805b98fe0ccc3de4051809e0ba4644831100522062027cc61065a1ef2014c5ed0bd2016c0148c7702a2055c0a58c6b191231b402783110a79013e0148c77029631b40a88c6b02ae32240ac8c97028e318416740298052013c2368c6d02923f44635404f8052013c6448153029a31ac7e48c6c809f31c4028804f18c217b42f5805d18d6055407e8c97026a151444d815b8ac21e4a09ac14918da055464b802918c21c3c252405d8052017463085eb0bd2056c423813518da28b47dd84c10e1e0bec1f484eb192504d6028804f00ba016c0a385ed0bd6053c07f8c970b0204d43f287ed0f26210c044808518ce318c076938708760f4c648841b05ee04cc00f458182b622742a2c02900ba016c2f490971942187c31882290ef9056e02d87e725ee04d62f681348053016c2f685e9062200a464b8155029e056c6358c6d1912) (q (ReplayFast.packedGroup 6 0x4304109845b18fe31f489482931fe231c41888308808b001c64b804f18d605a40078c77107a1eb441c8845006a0144649804501e6318c476936f18e101462f585e900b1013e01a8843001e31dc0038c9710761f7441c87c9108a00b46368041005217b42f585e901f61e4c45884c100a20184027804b18ce32040418c6301e6015c6448239192a105c649805988be0f9a02bc02d18da4c941888211041601bc63e8c7f20163232028c00f02a231da027c02d18da22c42608041005201840258c81009e323488b8c71030a32a2027c0ef005a31b4992831101f604b418c8c8918fe0a4c62d8ff11942084c63e404b842a085c0274007801e31dc42187c7005a31b427c800718d603ec258811d033a325464c803f8b9e00462228936800f17a40168c6d107221140288c93006a210c0078c77002231c43e487b31082222c3f58041005200fc039816719120364650804b00c20844105821518fa31fc64081c50c363314148827d05263234633812d000e030a028c4c71a85012e2f6805701ca037c6408c63022e251412781d118f900fe01a8839001e31dc008923f18e100463e4802d18da01042f685eb19d603fc42e84c70f2632746498089010a319c2468c62801f00d4021800f0022325c2588c6b02ca48fc01f8c708023010c41e87ad108620e401a802d18da010401485ed0bd6325400880d501ea03b407880611902319c631805b042a083c056808318fe322463e824f0f260c7407d8c6a802332540b680431072211401a802d18da17a40228c930022350c64e84c11f0501164218841005a31b402080290bd2105c00a820500c203740748c6719023ad402582390446328463f8c8900b231f2021c4091929003e42187c71076216c41c8845006a00b463680410bda17ac2f4804318d603ec0078793008a31c40288c630106028c0508c6705f203b422d83e719264ccc64e8c95091616bc2db883f192d014602188430f8e00b46368c6b001e17ac01a8839008217b407d879318e60114638883b10e600a463092830236319c028816b19120bc463e82691902085406d806080a3011463893ff087631849418c67079e17ac89985af00a2325c2ec8c9d192a03745e34051808a31c408d913327fe3e942d7868d005a31b40148505098a32742eb8c9916a6110a022cc6b18c206340448548808720e401a802d18da010463085ed0bd649d407c81030f261584638403f907200b4636804118c217b42f580ff02b500b6021802d214a31aa016c02d0086014464e803f192200a42f4920d0982011442388731a86324c26e8c97081612c428285b719290116016804308da31c407e803f192200d42f685eb1076055c64b84dd19260114200801307a60224042843b18ce155463140518086057c01f8c91005a17a40f08fc9241a13fc6498c6b0982325c202857320920292021cc77005a3f246358043192e4cf40288c708087010c0168fc918d600fc6488029081612c4052883b108621cc3e3850524ce130402e4043992a00b4021403f805a325405d803f18ee010e2e785bd0202325a01fc0bb0b5e010c638802d1f9231ac01f8c8102be46140a08ca1028604ec64487e90bf21f0c63e80712266318a0a0c02d241a13040af80bb1f9231ac018803f1902325407485eb0bd2085c20886c1029618c464b889b0b6e211464e83e903c2324a05dc02d1f92325401f8c810bd202ec0af91850282217c3f4813b1942085c20886c10c6104ee63581431912085409d4141805a02ec8c2802102be010c6388fc918d61f0c0a08ca1028632242fc8c7d22b601c40c88c63278a32620a1cc070bf21a0a0a0c877005a02ec90684c11f9231ac018803f190232540748029042e052c64b873b16e902ee021802d1f9231ac6388c7700a306140934043805a3f246358031007e320464a80e9005211b48a6933d0a2a31dc6448c970982173c10a840f00a221e443b87eb1116250c832813501b2324c0218c7d194231fc0e284a080bb1454638405189f200a488e80c5088a326201fc0511912017463b80bb007e13040a0931518d606640c2819d18c631c464c80f3202d050663b8c95192e173c20780e7005a3f2464b8c77005231ac8588c99088a447443a87df037500fe02e8c77192a02ec64b85cf01ce00b401485ed0bd628b463580310286319c01f814501f204246388185011205020a2c02d0289050e0168a2d18d6017463b8c950176325c20780e700a232240a28031005a009c084918718e231fc0c28043041636420a0c7930fb606d205dc05d18ee01446448c9502c6106c05d8ca104563ad40438c6701e6318c28b85eb0982136426e8c9d192644643dd84a88177058c073802d005217b42f58219082202ec63e8223003e354c0798c6718c600fc017926f0106052c3c980f9028102ee10c802d0066052c6f38a2d18e231ac09a9235100d01760288c89005a02ec64b841b05ae01940ac8ca117f2088c63f8c7d233e00cc2f4805d0296016442640bb81ea057c0288c89192a00a42f685e9081e02ec025801f18fe081411582230086328463e80d90066226c450888b00c21fbc48d80dd03d6318c633827d263502ee207815f005a17ac2f4841d082a328464980d9276e226a028c161045201441728279239e328420d8c9301760ed463b40bb845209e41ff802d0bda17ac2f480bb18d6) (ReplayFast.packedGroup 6 0x149a01fcc95001e31dc01489770fb6211407380071922002c64b841b005a31b402085eb0bd2100c1ef83e7040a012c22d8e8d1902033c0b78297052612ca00ac007007e3242009c00700863242008c00f18ee00b463680ff000e324402080290bda17ac00987dd0022318c075808b002a010e0c5803fa786326200ac00f18ee00b46368c9501ce06ca008c1872009003e0038c910016325c20d8c95005a31b402080290bda17ac0b6801518e203fc01f8c63005e038c04280130f261ea40218c6701da007c102800f0f3a31ac20180112559010e0168c6d01fe0162007c5eb0bda00b4636801518e203fc01f8c63005e010404280130fe2325407180071922002c64b841b005201d4102879d001e1044650403f8016325c0b680071922106c63080f105b600fc635812903b604cc3de82e5248d00fe0038c910016325c0228c9908360b6c00a8c7102da00fc02185d90a35010e0c880071922002c64b841b192a00b46368029193a147c458803302ea1f4c6498c67106a0f0c1a3845b271a033c18784d109b6014c31d81f31ab900fe0b680071922106c84f4015800e32440058c97083600b46368c61002a130492a85db0bb232742648c9311123c0c342800325064bc200ac02d18da001c648800b192e3f4463580fb0062325402085ed0bd622c43e587cf002600540198c9311121a1401f804318c64bc404182f918cd010e0038c910016325c7e88c6b0062106c64a802d18da01040148c6105b64a0c1028c6701ba419201fc007192200b46368c950016325c7e88c6b0066324c444843b11621f2c3d587d10fd617b402f841119420b5c2fc8c8118fa07441f2824f0236318a019c5eb0bd2352200ac16d0bb6015c8918c66802310ec4448c928017004463b8c95002a31ac0168c6d001603fc027400b992a004463b801518d6103c630800b18ce03b401f80331fa231c40428546807f00b463684c5007e3272019c165000e32440168c6d008217b42f586210f961f3c0098849006600bc0218c7d00c2318a005cc95002231dc00a8c6b02ca103c0038c91005a31b402d8059006600bc63e8c6301e2017431087cf001601860ed8415192501760088c77005e318c078803318fa05940038c91005a31b42638c93239e2b341118ca10da201ac640405981ba001c648802d18da010401485ed0bd6004c02c87cb08b6117c0978c9309823c0a02dc01518d60224027cfd118e100560038c91005a31b4020803101f6005464e804f0982131c01f8c9318ce105478183c71fde037422d80590106022402b8c6318e232649ff811b0b8233842c9893680b317b42f5903280af001c648808101064f14631404f802a32740168c6d01f600c42078007192201042f685eb0bd222c40db87cb0fa6324c009887b0102013c2e08c99278a318c041808518ce3fa4638404f8052447406285d7193100560168c6d01f6103c0038c910bd617a426285b711623f940db87cf19262224425843b0846319c39f873b19120bdc6504011992a103c0168c6d01ce173c00a8c6b00223274262804e802313e40038c91005a31b402b8c63009e131c6498011095e22242258c98802300b463680fb0362459c0088c98809f00b463681b10b8a22c464c804f0fa5015e0cc802d18da03ec0188041005217b42f581b50fb61f243c988b1010600fc633404f89f200a443d8445223900fe0038c91005a31b426084c7265e324a00acc95002a13e401f8126808717ac2f484c707d100fe0d88445193206840c58c6318e248fc081930700e6045c4178f00802b173c5528b33159d001e2f58007002a325c205815707a60f54635843b095a326464a843f18c60a9c01f8c76802b005464a4035991204d463e4015802a31ac00385eb08123c8c1e984b5087e326463180431912011463b85d301ce17ac003840907a610fc631843b006a00b46368041129232045228c71030a079499f834302610116078823c808717ac003840907a610fc631801518d63c8c25a8c99008631dc07885db2219010e0b785eb000e10241e9843f18c600546358f23096a32640168c6d01ce010c650841f059608b49e0851b003e3a3464e84c10b5e03cc6338461181632043e786c30921010e2f5800708120f4c21f8c63002a31ac01a843b005a31b407d8041005217b42f5938718ce010c05c923b010231c400981850fba1ed45434043805a31b40799369190216bc10b83f0802b001c0148c610bd605a400a8ca1081a0f4c21d804318ee01146448c95087e039c631812324361ef4782802700420ba417f824f017238a463e87cd00ea1cc439681ff18fd011600a8ca10432010c63b85eb000e10341e9843b02d200d40168c6d008217b49b7812318e203e464a843f1066318c00993870112319a021c5eb000e0054650840d07a610ec1538c63087e325200acc95002a324c2f5800700860f4c21d8169087e318c91f8c71270e319c26b92ea802b05a463090b30f79001e0218006801f00b463685ed0bd205a41638ecb19123f6c63f4007801e31dc0a8804f18d600d44218007192e00b46368041005231840308015190208541048217041e322463f8ca118fa316c17f832b188500560168c6d008200a4421803500c208140038c97009e31ac0b4800f18ee20e43e48845107617ac2f48c95008a319c0778d53002a107c6498ca107ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1341d38e87096e120c214822f1bc64fa49078299013a0764024841b1595018603081ae80cb1be437984f1167901861d9805d005e03d43bc9079208e1bcc7ec84bb0599017e2968b3f09860e0423a405d876a00bc0fc870f037a0ecc0688761024e01747d0805f00ca01842968b8d017a0e04162847480cb034407a931d2416032c00780970b2600844e2812308ae3af467e82cc80c315942218fa70856041c232405f876601747d0802f19450176093870f01a21d841da802f037a0ecc91f8ff5060a25ac16e894502fe026c2ca80591a3206bc22b856480b72f2459d8d570702293a02cc8bb17921dfc6294055834e2f2200ac0150f16044a008cc2500220052029c9b7131e266a01fc4b304da26d2017cfc3076600bc15982bb037a01a41da805300aa483c02c8127035e46a417489cb226a448427390790b2a48349238fcf02fe271476e8c1b1cbe3cd470e820b007d0166159802f1f860ecc09391a9017a0c0450c40558d0a0f6c228845301224eea029c3b301a2447c7e182bb035d00be7e1802e80a32c144ca4033949222440c1402fa61200cc07a82b5037a00bc626810d05ae0acc15d83b3035e1d3c89289cb0d66448483c8595231a03440bf89bb232a2ab45518a6b08a604549a789d11e85012e5878bc2808b1dac020cf331e6237347978f2d02aa14a41e087a480670acc15d8032805f0acc15d802f00670ddc8c682e10063462c37187850f0229241c18b18805f0aec1d9802f05660aec1da83b304da2b7452480311026010496880328083204c5a68033986600ca018c1bd22020acc15d83b5076641441bb812700624eec0118c33005e09b456e8a4900670bcc35e8d66805f17640174031832a2694068802fa23e06ba014cb91032e3a22009c7250c29003e007800d270e4a0c98e8657245e1d4c3a78751184a0054a0480118f023f5a007c00d18ea4a0a006c02919ae00bc00893151bf201040d580ed02ca50040068e490062393c070820900260ec472b8e5f029a0c5c12b800f1c8600cc13e80cb004239d409286c305d20ac2019c809055a0ffc4028241103a089c1a6873d1cf9004e01480110356003472480311c9e059498a8df91cd2004c18c827f0066008404a81250892011490582a120aa1acc6cb8e750d86393a022c4bf143d00ce0148031002206ac00680ed28024f8c065912510aa416c01940358d86365a019c763035d00c601480110356003472480ed02ca4c546fc804119ae00bc1d983b50066397c243804b066a053410592750042032c03482b307fe2c049a080e31ce900360768165262a00341d982930196008c0109187033e0492006c0ed02ca50042d793151bf2010466b802f1c9e038473a80351cf217640218e890da239ec73e8411001a053472b83b11cd200c49bb4035805e4c546fc80ed02ca500472780e11cea16bc020814f081e00347658da7083239ac73684c707ba116c01a400d9cea393c73e8571042e0034848827d08b6482a014c029035500b60b490ae805300a400880ed006a00b41cf8bfd019500d65fe93e2805b03b401483b10022059460d9315006a05341d994010b5e00b40288059008a017423585970b3611bc0298405098e4c24174830700aa0e6c31f4055808a016c1d682270192021c02a8a81087a0854284873f20c1017607680110bba500202dc0451a521d040cd8c2c80b301440768165076650041d885d9261249d4183802101960e6c02c8e311d123f5a02cc41f044e0b02028c0510dda015e379928680a73d0c0c98d1e80a331940c98c9a809f3b94025ccaf1c4a0c5c78f4029805206aa022cd2703263d3a01ac0351991010e20f8eca807f03fc18a814d22aa04b2014c011002600b40188029184900d60c98e1c805300a43879308806303b4018940080670ed460d4031a24a2ff4066402d81da500443390ef020d00a608987850efe00a47c093d1067100a656393d11585005619c8ac6802703b40b28fa1024a008417391f10195004600889a51dfe064c66040119b1a335c0d289a4801f082c0e182ed115627241a4400b8886049a003c22300c9000e0038c9118c217a40058c970836000c018891118d605a43de872d0a2d000e64a800f18ee039c0058c97000e32440168c6d005217ac0018c63006632742de801118d603ec0cc81b50fb61f743f088450f921f9c4258bf325fe324c26080148023004c00840338006318c0078c770016325c01985d5193206840934033801e31dc64a85d3126d000e64a800f18ee00440038c91000603ac80b8c990b92002c64b936f18d606740168c6d01f6039c01489770fb61f743f087c90fce212c97f9325098200fc64980159e06222422d843b0fc64d7c02f8ca10bf24f0401a40038022003c63b8c95005a31b4633801318d603ec02c808318c6005464c819d000500560058c97192a001c648802d18da112c80b8889192600cc26484c1193a17547dc4003805a31b407d800f18ee319c64a80071922002c64b841b0052150c2e489770fb61f8442287c910964bfc260801519263c0c444845b000610ec8ab85110912166c33e401588060142009c00b26de325a008cc95005a31b463880ff0022319c04480588023003c63b802d18da31c464a80e7000e32440088081010a318c0758013002a150c2e48459267e130401f8c93265e3c0c64e936d0bc6) (ReplayFast.packedGroup 6 0x1646d783171af9016618a83131aed015651c838714c5013e09383b3076a03d40de802f0092004400c85d9007a35c40688faf25a24564020846d0066440401f804f16ce0e2457982c514be1e2c524404f870e2cd45d181191bbe34cc1428db2807f32bc027403381a24404259803300aa26c44dd810d007d0156531856714a901067d781bd22023ecc06b81270b3a01a201ec03d0032034402483b3008244944e5907923e616541bb82c51c7a049c586850114f22b6448f852b158d010601e8049011100f600c85d901a206f40249101002200bc2d783b5076600f47988f351e1e3734799840f16d212bc39f850b10f221cc41087bf015e271c7608e591fe211b4259938f1db100f600c80d1037a01248808011005e03d40938fc3007a0bac1628c5d0e9e1654352817f1ad201a201ec02f0022049c00c80d1076a0ecc02a9125139641e42ca905d241a001425985fb00672e3450f4019837a01248808011005e0ed41d98033007a015c033807d057e088c10e804100b23e9403788bf0ec61d847b28c5d02fe196c37480230c46292400c8afd00d22c143148d1c80cf00cc01e8011009200bc1da83b3048214649fb80670a1a48340d79079231e00e40028a5f1c7a12ca033c0330bb9015e16b85dc80830ecc043803d80660044024802f037a0ecc162804d27e6411c1ff85dd05ae106c57c8e310c0a15bc82e803d25a20db461986ed0c0d00f61bb8c5d1e6e356c7988d0906d23cd2019c3b30082019c02b803d208e3f0c019403d80ae019c02083b300e23f0c9398bcf006706f40249101002200bc1da83b3006600f2038c05700ce01040de80492202004401783b507664f847e1805880af00bc07a822300ae09ac33d82cc80af012400883b300ae272c0389185004e30cc0ee809a80e30ecc4e58223002200bc7f885db15f6011403840579f86015c008920d005e3fc411183b300e2411c0eb851880e3019c02085db002201241da83b3006609b4038405780920ecc61981dd058a01fc374805680ff012461982c50446004490680670082176c0de80f5279a473c0414067812a0ecc03f85db0082019c04e86ed25a201240508c331c6502861d98fc3231e026a04ec02f00220ecc968915901ea35c43a986fb22fe0dbc1b6846d0cce19b43028afb0c4611dc5ed83fa80cf019c04ac6f30129019e1d983b50022176c020802f25a2456403f84ed241a028404a86ed037a012404e8fc30af2025c8a98066813b0ecc1da80110bb6010401792d122b201fc276920d013a028613684b309862e9a04ec3b3117e463c024809701370b140d740978b3a049a04ac04107660db43028087a31e018203fc6eb0df21bc403f836f0a6247b2022d1e120da1462020c22b048218e407a822b037a313408685db00924404008802f0766021c022920d08da3fec1b78c5d008202267e180328083010479b4045810e00bc008800501ea08ac0de8c4d021a176c0249101076a0ecc27780890966130c5d58b9d165e169c02285b08113021c07a822b037a313401783b3011208ac320824081130b347e180890ea64b446b88fb322fe08fc23982e70d6e0e9421c8686811301240194087802203d411581bd189a176c1d989cb231e202c823920d0107017c09340818a02428c1bc8a7880e312cc530403386ee00cc1bb82c500c901761b782e7230901661bb803d139648342598a5f007209b4530403d80b2008c7878f3900771cf45244033858a0b82008c011024d008e6079072803326a452487851359004602e81bd00924404019802f01ea0ed41d9801900220b1402682c902364eec9079177004600842168fa5007a19540fe83351ffe4b0419b80b1240e1bdc322826d1492044c7208d8705e2394a008c02f006600640de83b50766004401d80619f8606ba01dc72b00c10046017931d006601240de83b300fa0afc10e8cb31eca046c9dd8fa50042195496089cb240e06240088e451a7e0a1472c4033805e06f41da83b3243a0b7c1b780330a324f842908cb28067477c33083b305be0dbc968802f037a0ed4164803b01024d1c19b401980ba06f40249101005e03d41da83b300320b1402682c900e2176c0198049058a0ecc17180d10bb60ed45338083010b3f0c1bb40839642373c613876b0e7e2b92019c0d1220205fc5a688bf0ad6195404181fd0c7a00ca041c17f22020cd41ec8c4d006501c600c82c9037a0134162805d0092440401783b507664fcc32a8069169a01c4040d15f0e5e4972038c17f191e2d34880807103fa277431e83ef22c600ca038c335066e451c08486f90b22090a00cc04900ba3f0c00c403384da00ca037c80b01a247ca00cc1bd220206bc4ad8bed003203442ca865502fe01a60ca89a480bb06f4024802f076a0ecc111805d0e1a0b147e18061035d019671e89c1133e1e14524837917c101864e59079196e072a02ec049005e0ed41d986e90e621cbc3958fcb066a4b040138c33058a47840d74049805e0ed41d980490b1a129c25584490e5e3f2a024c02f037a03d41da83b303f204f402e8049110a48fc7fa830512d633f437986f905ba071c032817f261a137c81a82430bb6018416289f1050242f41fe81270a5a2cfc05e84c280c33fd437980578ef206ba024c70f005e0ecc024874d25864f6c28c8cfd00ae3f62024c05d0e1e06f407a8061058a)) (q (ReplayFast.packedGroup 6 0x8cc2c5893f10da21ac44b895f11b6300454683c503c62d4c1c6841b24bd010633d8033153a404c56c84f90da2189c020850f0bca2aea020cae30da2189c6ed901315b219ec0198a9d20b628d434d803d024e0e9c28b84e10b22481c0b8923f227603dc92981df1496046402080490c1e22543b58044809311742318d2e808b292c6ed88290a0e29e41df828f212d010638d869b1bda36f469a845f05062c8c307403f95c614fc57387130cf6434454e905b024e33d401e80c709f21b9c1b0842500162ab43808499007e2364525838d20022cea01fc5510dc100f60de81bf000e0e9c368403b95ca27dc56240338ea2091a017c3b7000e0ee2011c4450bcd004633f8450800f3f0c02d800700220ecc00cc33b00aa411a003c01101ea0ed4003940119bd001e003801101ea0ed41d980232586006485f86f328023fd2011c00700223f0c0d64019899a2ed49ce8bb6800f001c0b2803c800f0ecc00392d10622004400c9159057646345a84019800e0ecc1da8011003201044b5803300760dc4376802f0046088c8b58fc3040500be1d98311005e0ed4259803f1c1e3b4c00880f51492011441f82c2808b292407d814907664b4400883b505ae08ac78e8b33023e1f0c3e287e91062012402282031866046c75d908f1a0101261d992d106ba00441da82bb05664634619811b189e3aec6808259071500fe1778a490e7a1cfc02783171c460b5c713403b8de61bb433086670ebe1ddc19d40338082001c1da896b00660ecc968836d22fe30cc1b78fc3062200bc0088311039212cc08d92391326381c2e385bb007e14bc4c640339f860ecc188802f002203d41da82e706da45fc0e4883f0966264c70385cd0a9500be236805c800f001c15d80110766412c0178fc320fe41e4249402f81ea00440e0815f107e001c159804106220ed41d982c31f8600cc7fa802f0de608ec89a8053137900ce18883b5076629241bb8023006612ca003cfc30092010418883b50766001c787803b20f2001476981e700ce0ecc83c805900362b6202cc011189625c4624403b80220cea003c04900820c4400883b507660aac003802f00760b545be882b100601bc02c81e31fe2409c011869f1499016607a805880df0c4407a9079000a01668b784b280770c4401d9079000a4624539403b862203d402c802304463fc401d849280b32dac5b7878316e100ee18884b31db2057c90681e7003e0fbc5394007802203d48b78049000e0c4401d800500b20b141bb4059876641e400889b91c7a0d7c3c489c080770124003801905de01041d9803b062e013c524403b85de016401d8e2680b30bbc16b8e230e7e2922003c04100320c4400883b5076607e409e830500b2381410581e7000e389c16b8e2310e23882003c2ef02a61cf41a7881b103e1efc42f892d1bee4b3469c806f1c4605b4003913307fe472c663406f8826351431a405985de054c07d8317009e2b3c02c8ee704320d3c40d87bf219e4c9c496855d034a391c58d803f128a1874652405985ae3b8c4388e06809f1cf439f8ee705ae3b8a024c01900de3f0c024805905de2884008804e809301041888011076a0ecc01780711492008c7f884b3230a009c61982c5009101c61a284a3165501be0208019076a0ecc787806f00e225bc0bf81a522224ffc680407180820ed41d98f0f00b226844b7405980220ed41d9805880df01041da83b31a1a25ba02ccff50de62c4485f8048809f2c9c59583f50f1e0b145944049a3b62d5a020c05b00920ed402083b300b200447e1896b009e0b1404b405b80220a6a02cc3b3076a00440208049009e0c4402c806700b60baa033c3b507660b1485f921f0de63fd41bb405b926e1e3c227838f05e901661888058809f016c02784b280b70c448ac800525a241e402ccd571791013e18880f508da48348c280270042042c8ac80cb06de3b446ac8285144224dc66590790c1a0c6c3c88a328093004415d829a805f0c441da83b3027a00bc2594041803200441da804105760124177804f12d6463402c8fc30a45016659b8936809f0ed40208011009e44847e286f31fea01560048126809f010402482b305760c44008879b1b2e3f0c0278789132d013e1c88b5515cd012602082bb06220044027846d241a414488d80490f36365c1c8878f1ac9013e02082bb00320c541888011076a0ecc259802f006637fc49b8a470f222922020c31500320c441da83b3009e0bbc0208e011fe212ca027c011076a013c4b58fc3126e292c3c68a48809f0c4400883b5076601541c78ccb126e28743878ff519fa0114379804f146901561888011076a0ecc5108395147624dc53d8ff5092a1bcc53c804fa17e1e3c175404980220aec88d879b1b2e1e3c3c48fc317c9006600c804182be00f600890828033006409340339fe20acc96b402f843a00441da83b3006500661d983b500b208741888011003200bc019c1f919b60aec83c8b50805f0ecc1da8dc3002203d441f8ddd0e7e002456785b91bc100661d983b500320164188802f1f8600441d9803325a2456415d918d092500ce1d986550566001483c805a805f087400883b5076625ac66d90791f8618b200ccdc11b9a0c546bd401181ea0ed41d981bd005e01240089101003203442ec803d25a235c47d79159008211b40198127009e06a402a805997d2) (ReplayFast.packedGroup 6 0x2c4270805109ee01ac24183f680d701a4058827680d3016c52f8b4915ba290c4cf89ab17b9017e903859108f6153402d86e90e5a01a452f8b4915ba290c4cf805e80d3143c286849d0ea202c46c990850bb60a1c29a83bf11c211fa031c287044202fa02fc33f17b9017647f85db279d016e02d805f11fe0174032405f80be176c03140658b221772031d3cf0d72455c0d7405f8b22178c2b686b900be2fac0d7405f8b22178c2b684350a1a016c24e867d0e5245cc27b83f7257611ea02ec56d0cf9016e02d856d0b2201441f0867c80b7164495a846d267a177a028c46d267a10d2027c5991d71012e8f58079040100ee8908beb0d6210c4226847b00ba4b7a01ac0a9155100c62ca80088043009c0118b79004e013467a82d906e6008c961893700423042013c04d1bb60b6467a83730da2364c961870f0ea64dbc7fa816f278231442678c1508d22ce4817801f004e46dc89d80f700621f644179252806301b401f402986b20d5c00f402798aa146a00cc01514923f0c57183870ece14740d7800b04ba00ec00c80270dbe10cc3b4848f1e5629da013cae3070e155c3b381af0016097454d8019004e23245fb8a8b04c209d401e8d93146602d4059806d116e3b842428a76804f21f446a90810a4a27bc53b81712061006654d8ae3142e19dc73f8aaa802b1d9c279400182d6001c1d880150032046c07893ff22660234151802700020b9436840278d1a2d4c589825b02fe018c1b6402184ce14bc22385a28033000400386d10042009c1168d9319ea00641d89087173e0054409835b00120b8c95581bf01a20b949f9845706ee26ec53f8aaf1f6a0bf455540278bb20022010c0011f860ec4823803d06750006000801506b600840138fc3203e47a40d74027801205fc2ca8060804300041ad8bed00c1006600a83b1000e4b3407682f90096070489286b506a60c0c0bf80670a624024299859308e2313403b4015802a03c46af8fc3004e0b9414480192506022c9c3922f1a5a013c1b28ee080330054078802705120b9400c800103023f0c0e783b101ae357c0038029006a272c0188667106e231c9078021252604fc2eb8bed00bd00d67e18019035d00a600a8027003200047e181cf0052071431c8ab3035d00a600c8fc3035e0ec400a80f11f86006406b8029010238f2014c3b1002a357c3a78007053e03c401382e5003200040c08fc306b62fb439585f706ca048467289bb0faa289a013cfc3002a006400080f10762035c6af8007005200d40d7874f20f2272c02892830172386404880271f962bbc213835a8053001c00a801900020ec401480f101ae3f0c01a81af00a303c41d880d71abe1d3c98992831c32009a01ad2f70069009e1d88b31004e3f5c5f68e4b1cc601ac2ec8e5c805300540788d5f1f860ec400c8001039e035c003920f270e02e441b8021011e0a9409280290063256c03d4029806a00a42eb8939006100d671e8cab031e2e42018cb311b1e356c7988f3708c22a62014c8b5233a363c6724019800e1b4400a80f1074d00560038019194e000400c835a800300541a98fc3000100561168007002a2cc48cb822500ea0ec4003802902364ffc9b8808d05460cf441b8ce11f4a14e40d74029800e0ec410f835308da005452f8029044a3adc13882550f4100a67778e0b06323b3200ac813045a465c11280750762001c00a827100523f0c8c58031231e4d0c47c4029810605fa00ac00702364ffc9b8808d05460cf441b8ce11f4a08fc29c8064800308b48cb822500ea0ec4003800101ae00d400a83771c7a20dc014806506ca1dea00ac015186e2bbc3788bd1035d005601380151721009e1758fd71cb100061ad822d18860ec41a0800704e21674028914300b6000401a81af20f20c7c48786bf1e9900667e1807f076200641d5872b20f22fb4004836500d2450c7dd8105004e0daa00cc1af07623f0c01e801880ff47ec003807f173e021203fd1fb000e01fc4318fc312b6019203fd1fb010901460348aff047a309c0358d12806b0ec40038075044a465c10f822d06a60a7c42a90bb053a3fcc02880350e9e447c359859b01a501460038051261233e201acff3000e4c2401a404b8762001c025824506b601d4118404b8096310c886404b876205fc0258595223d012e003881300fe012a041c9ab06ed01fe1d88cf520aa0d6c67489b280970ec40df817f000e0d6c025821f117e0a7c2c9912880cf05fc17c80931f4604440bd404b9026001c1ad822d1a06012c6618066806b2bfc6e78035176501f656e85831e4d01de36881ae80e31944093406f935e2e244cf8b8680cf29243c28c1880bb453c89d807707f1016e7ef9143020a0dba029c4bd14e50136093800b80a6002c162800706aa05a4026841b083e378c02d80112529016e0298007058a002c1aa936f0355014e005800700a6179c09540538016001c2f085b3126d002e7e1800700a60164005833a80b3005c823400b800e111405880250015014e068812a809f19a433184708093007c1ab896a808b0ec480040338efe2922005cae3000e031c0588abb0e2e13e41628127202600cc56c8ac700160c9c54e848302d201140688354808b178c7328578806700cc020c595208e005c29f4033955a2b9c33d8033153a404c56c85e920b628d427c8041058a02c450c8abb0b56))) (q (q (ReplayFast.packedGroup 6 0x1667e18aac80af3f0c56c40539f8630ea027cfc31495012e7e18a188087001c018404182da010a00bc01700822b3a00bc01700262b74530804f00262b7401882c5142e0dfc025404f99460aec0184041802e004c56e855b007601041c690790e0a125c3a28a611946013c16a8c312656285c467855e808300ec2ad801315ba1c1453082d504a6328c6188a16802f005c16a8a60802f005c382849715ca1c7429b8041136a0e042b38fc080832b9429b8bd7024d005e3bf8dfd0152004c52f878d126e0104054801314be014c3c68937015213f438b801706fe422450340538efe37f200bc705092e1d1435280530afa166c32386d509f62ebc83c838d002e3f042d18563172d014e3528705208e01641c685a31f82158c2a78b9680633f0c29f801315be2b745548745234e00d41ae904d073a2adc83c9125024e13f456a8a990ace3a7c56185950b0600c48d984fb14be0b4452340359f862b7c3a28aa914ea00d452f91b90a262d045f681d515322adc56a857d0a06291a027c05314b900fe50b877f143500e67e181af000600fc01c9084807f00f4036402b9f8615da00ccfc3186a06ba001c5990b2e164401f8047009e015c7e1800b06ca15f413983850aae003c474800315ca2a6c00c8cf500564004479839314ed000e2ab800f001623a437f877f153e000c0bf8c2500b6393c1418d40800710942ab864d00d2286c7af88d106fa0e2400140698d02123c2204065884a46b446888c91f260df202bc03f0b32165c02b805d95361dfc54f40579f8600fc2c88599009e0e140238273071a15f4212803d00ae1dfc02d8399004210cc5328a4d070e0b443238aae80b7155c6128a7b070208dc7e3836280af2b9400c8021022629dc1c086dc808f013c01e859900c23f0c01f85990b2e0d942c8857d04c2015c02380ab14a2108433a838500b62b946128a7b0dfe15ea02dc77f0a6e273c53b4047801607bc82d91b7073648bc1de8855188601ec10f9129008e11e202bcfc3211a031c354850f0a1a135415b8f8f0d9e2384368404f9f8616640d7404582722a3a01fcfc30b3206bc2c8800b1f8600fa01dc0450f1a2984093804f003600ec352878d18ae20ac44b800b0cf609dc36591bb15ad013e1c0812680970aac00b882d20f22b5a022c045003501263c78a98808b0b8c01dc5af0eaa0cea01cc5e31b26015c6f14037958e0d84573402b8da210644ec8f5d005617f201ac03514e9004e025804f00ba19c44b88045098200e402d8a3300262b142ca8bed22e610d45308ad7006e079c0878a9b1802224c3cb803b22ba29248d98a770c562aaa01dc04f00ba012c08785671555004e02d804b00ba25c40278a33008a130433887450a3a004c5308bed074201245a091b90afa29dc56b8a9b046e10da009c04b00ba013c022867100262a6c212858500762b5c39386ab20f24af41c68a77139e049a01dc585084a19c43a2857511060a2c09340138a3a016c025805d12e2013c5198045098200e4950912515ae0e341ce81e714ee05fc08782d5046e05cc1c08f2b0026131472e40378b2a00dc01d405b809e0e8c83c805d12e244842ca8c030d660114338804b15362b1456b810f0aae0302022c04f0096011488d8ab8808b012c519804f0096011454d8beb15710116027804b00d20e84530805d12e2013c0328069074201ac02d92a3071a1a543388745009629dc562804515ad01ae0258ab880d301744b8804f0096272c55c406580ba25c4027804b209a2ae2018cbed03aa00c202ec04b00a33f0c57140278dca009a007d13b001d013e7e1867c80971e143c58fc315ce3f0c3c5804b06ba14b4025874b07e63f0c3c58bed1682144c27391b90b2a2b6455d90a3153a2b1c2f48715168e1c0c169849b2499012e1f98fc30f16013c028804b14f2298c5f683ab0b2a0122028c78b1f860fcc027871914f22aec1ce912520f22a7456c85e907c62d1c449889910fe21bc028857d0b2a2b1c3a484250996126c9638739116605c41688fa1214501467e1878b126629e2027d04d14f1012639590790091012e1d0839d1729012616f91e70c9a3e54025836a808b109411b8366806f4424378859b26f21ac45a290a7259a275a013c045004e164421a805100ba22fc01b802700b6164421a803d1a05011601b802700b6164424e90070a8215b4222865f0cca0f8400386cf1a0500de2c8827b006e009c032403782ee16447e18027006e49d402881bf037a13bc022804f024d01164b5804907da0924022404f8b22009c028920709de222457d8fc3006e06f40df800706ba016c000804f159a18248268060809f1b4403e4027809e41347e18027202606ba013c04f0b2209ec2c8804f1f8641341ae81270a1e143402d920726de009c8428069000e4ffc0df80490002364c2c1806f0fad01a62c885e2804f14cc2ed804f209a4dbc03584db0de60d74093850f0a1a016c2c8920722e201dc1df8079004e01a203cc35d0ea2160c5b19387101a48ec2398c430d6e09bc186407780163d942c18b6280d7013c035859104f501ae0278fc3209a143c0358483035d01ae2c8849d00a213dc0278fc30c16413428683f71bb2176c0d780698a1e1434058828700bf425c1df404f8a1a164424e847b00be1ca4884917307c20fdc99e8a0b009d017e2c8847b0a1e143424e805f00d2) (ReplayFast.packedGroup 5 0x144381800700c213cc0258d650e2600f41df83bb06820e341cc844f0da2008c0e68d98803b0bd400384550056007401280490086013a024c00709e600f40104043800e35941ca805104ee015c19186270da10096026801c800f001c00ec0131511001e00482e300f10016034805d003a24dc00283a1000d0076034878d1535001e0038a53073a0264534400780d2001400389370d4a012200bc39d0009002602192c4800f00143bb80550e5224dc59f80790f1a2aac00b8a76800b001489a80090756004c0038add00fa469c01a400788fa00160188007004a1a949cb801d00f2007401290470b2a01ac2be86a5272e41e44e59125000a28845148a2f1456289450f8a3309360b5437f8e9f23a61cdc3ac8829058a0af2002c02520f21a949cb8005208e1654068912520ba019408740258026007489290791396009452f939724a21a3c2be859514ea28c45448ac315aa2a6455b805309ce291a029c37b0e0e0b4c12f40258026007483c89cb224a2a24012805305562a243a2831105d629d45188ac315aa2a6411b882d084a1d5c453401d80861de40688595024e010c3bb8667200247d41b6802f1d463f7c5c5801c80a716543bc877b0de227aa021c39d00131bcc1b7801300862a2402a872b208e0344393805b005e4664004404380aa010c3798e710e521cac02a802f004a01bc6218fdf022e01c2004c05509ea165435286f3224a016c029810f00ca0022038c651021d01be3948055004a1bcc738802f00b6400404383bb049614e47ba817d020601c2032c00b0b4601bc474400980b6004c02a912500121c9c17a8a2f144a28cc5188ea726ae13d202dc055224a1c9c37986b3048a4abc3fd859500b6024c894907100ea1934559405b80aa1fec2ca864d048a1acc39382a880ab004c1ce893700aa411c00d40558026015449b801b80362a2202ac08700a9002600487290de60e748bf8a0e80a7021489d837480131bcc8a08009126e1bc4394805b150243cc1ce91250e4e014c2ac8a29156a2ae45498ab10e8a19dc11985e90d36109432c88952816436c8628ab680b7002449b80090e52016c27a80870afa0fac2ca8a410ab228a4558855300c9016e3948013156d014e395872914ad0026029801b010e16bc27a800900a61ca43c689e280a716bc39480890026014c27a800900b5022639480870026014a043c39d200233d401083b5005d00060008126810b09148bd408394ca11543bf8a60803f107c0b7801e806f3f0c01b40819f8643aa03fcfc304e501f67e1848080f73f0c21740799f8614b203bcfc30ac901be7e18a8280d73f0c5e940699f862a7202dcfc313c9)) (q (ReplayFast.packedGroup 4 0x31a200fc22d04ea02d400f85e6804f00640ef801d00fe01345bf800500da049c31383bd071a009c02285a30bc64a4c35185e700060f3c27c91d7105620a443284b9112e2a9c4628aa0804f19d42b48467104a1bfc5244021809a00c200ec0331499006600e8019000e20bc62c802a80330074340804d16fe001c6b280510e26013c010844f003201fc0138eab024d009e003802b009e00146b2857d010200dc3988059026e049c23d811909c2341c89d89c28043013c00e8681000e35940288627091e416c041807f072a0c8c6a88056803b007400c82f4803b001c6b280510e260134313827d003a013c024844f024e01ec0108fe11f6223743738897004e15647ae86a30d4e015c46280048043001c6b2825d0102009c01b400d801a008402f400d883e00341d6802b077a01b40b785e3024e00a60018516804b05e453d400d801a0aec368809f005601b42f18ddb004a01cc09380470a2d003615d8ddb0da2098482d8c31037a06fc9078241047a0104093806300ee2154006839b00cd009615d80231bb61b440128c8305761b440118ddb004a027c2d7905b0cfe197461886b904fa00ac65d8a5100da178c27f8127016e15a405388c319ce33ec68285b50372085415740258052425a00cc00700310076012801c800300bc00083ba804b) (q (ReplayFast.packedGroup 3 0x182001c0071ac90006093800100161b42000c021024e0064001801d003e0094007803f046a19dc0268001071a2f542a18557007a0e142f383bf00724f02001c01f00320094026862704ee19ec321864121a20904002806d024e30d403f8d93001a179c2f1835109f215f400183bd071a008c2338045002217e4016830a80471b5c37f8ad7227e2ae200fc04d0012007c01e801900120134093839900da179c2f183bd083e05bc014400f809a003c004848f003f00f4006c00d0045003e00781bd037e0e9a007cc31024e077c0268b7f000a0064010802500fe01b400e8707004e007c022856908ce22940078c870506) (ReplayFast.packedGroup 2 0x6004c000400389e60014004893700061e3453b803b001a28ca002c9370f1e000e003800300160052000c0010009003623e80048013002400980059552006c49b8a890e0a001456e803500c100160028936801700040304005802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31575 : (runProg 6 (evenMask 217) (s31575,get4 s31575 0) p31575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h94 h96 h104 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,(R Z4903 u78 78),Z968,Z968⟩,⟨(R u4 Z1822 4),Z5691,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7205 u94 94),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z175,Z3737,Z175,Z175⟩,⟨Z1135,(R (R Z4993 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2036,(R Z6453 u94 94),Z2036,Z2036⟩,⟨(R u117 Z2783 117),(R Z7401 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,Z5088,Z1329,Z1329⟩,⟨Z2253,Z6830,Z2253,Z2253⟩,⟨(R u57 Z2949 57),(R Z7661 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4744 u15 15) u78 78) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2406,Z7053,Z2406,Z2406⟩,⟨(R u64 Z3266 64),(R Z7837 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z4923 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R Z5783 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u113 113),(R Z7259 u104 104),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z230,Z3799,Z230,Z230⟩,⟨Z1177,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z6561 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2822 53),Z7456,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4114 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1370,Z5194,Z1370,Z1370⟩,⟨Z2316,(R Z6869 u104 104),Z2316,Z2316⟩,⟨(R u57 Z3013 57),Z7703,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z667,(R Z4782 u78 78),Z667,Z667⟩,⟨(R u96 Z1586 96),(R Z5466 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2441,Z7079,Z2441,Z2441⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4943 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z5821,Z1939,Z1939⟩,⟨(R u114 Z2704 114),(R Z7310 u94 94),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z281,Z3862,Z281,Z281⟩,⟨Z1221,(R (R Z5031 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2189,Z6744,Z2189,Z2189⟩,⟨Z2878,(R Z7522 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z543,Z4310,Z543,Z543⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨Z2347,Z6928,Z2347,Z2347⟩,⟨Z3072,(R Z7749 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4825 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z5508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,(R Z7118 u94 94),Z2465,Z2465⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3696,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R (R (R Z4963 u15 15) u79 79) u124 124),Z1101,Z1101⟩,⟨Z1986,(R Z5914 u94 94),Z1986,Z1986⟩,⟨(R u117 Z2741 117),(R Z7359 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R Z5053 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6784,Z2226,Z2226⟩,⟨(R u57 Z2926 57),(R Z7599 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4586 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z5312,Z1470,Z1470⟩,⟨Z2364,Z7005,Z2364,Z2364⟩,⟨(R (R Z3207 u94 94) u128 128),Z7788,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z911,(R Z4872 u78 78),Z911,Z911⟩,⟨Z1770,(R Z5584 u124 124),Z1770,Z1770⟩,⟨(R Z2503 u128 128),Z7142,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z4907 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5705 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7223,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3754,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,(R (R Z4998 u15 15) u79 79),Z1153,Z1153⟩,⟨Z2051,(R Z6493 u94 94),Z2051,Z2051⟩,⟨(R u117 Z2787 117),(R Z7428 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),Z5113,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2267,(R Z6839 u94 94),Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R Z7674 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z655,(R (R (R Z4749 u15 15) u78 78) u79 79),Z655,Z655⟩,⟨Z1520,Z5414,Z1520,Z1520⟩,⟨Z2415,(R Z7062 u104 104),Z2415,Z2415⟩,⟨(R u64 Z3272 64),Z7844,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z4928 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z5787 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z7266 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z249,Z3805,Z249,Z249⟩,⟨Z1181,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1181,Z1181⟩,⟨Z2140,Z6716,Z2140,Z2140⟩,⟨(R u117 Z2836 117),(R Z7475 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4164,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨Z2321,Z6879,Z2321,Z2321⟩,⟨(R u121 Z3037 121),Z7727,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z671,(R Z4795 u78 78),Z671,Z671⟩,⟨Z1594,Z5479,Z1594,Z1594⟩,⟨(R Z2451 u79 79),Z7090,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z5843,Z1959,Z1959⟩,⟨(R u53 Z2723 53),Z7328,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z323,Z3873,Z323,Z323⟩,⟨(R u96 Z1226 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,Z6760,Z2207,Z2207⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7529 u94 94),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4358 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),Z5281,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2351,(R Z6940 u104 104),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7755 u94 94) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4845 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5544 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,Z7125,Z2469,Z2469⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3718,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R (R Z4968 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2014,Z6085,Z2014,Z2014⟩,⟨(R u117 Z2749 117),Z7366,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3978 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,Z5057,Z1288,Z1288⟩,⟨Z2233,Z6790,Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R Z7618 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4726 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z5329,Z1485,Z1485⟩,⟨Z2368,Z7017,Z2368,Z2368⟩,⟨(R u64 Z3218 64),(R Z7805 u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z938,(R (R Z4880 u78 78) u124 124),Z938,Z938⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7155,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z4914 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5748,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R Z7242 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3784,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1160,Z1160⟩,⟨Z2055,(R Z6537 u94 94),Z2055,Z2055⟩,⟨(R u53 Z2807 53),Z7435,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4101 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5176,Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6845 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z2999,(R Z7689 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z659,(R Z4754 u78 78),Z659,Z659⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨Z2428,Z7068,Z2428,Z2428⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3603,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4933 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z5798,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2689 u50 50),Z7283,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z258,Z3833,Z258,Z258⟩,⟨(R Z1208 u32 32),(R (R Z5021 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨(R u117 Z2846 117),Z7480,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,Z4182,Z517,Z517⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨Z2328,Z6896,Z2328,Z2328⟩,⟨(R u121 Z3041 121),(R (R Z7735 u94 94) u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z758,(R (R Z4803 u78 78) u106 106),Z758,Z758⟩,⟨(R u96 Z1638 96),Z5486,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2456,Z7102,Z2456,Z2456⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3674,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,(R (R Z4954 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z1971 u104 104),Z5848,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2729 53),Z7341,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3877,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),(R (R Z5040 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R Z6769 u94 94),Z2217,Z2217⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7578 u94 94),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4410 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1421 96),Z5297,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2355,(R Z6972 u94 94),Z2355,Z2355⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7760 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4849 u78 78) u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1734,Z5557,Z1734,Z1734⟩,⟨(R u64 Z2473 64),(R (R Z7131 u94 94) u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),(R (R Z4972 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2024 u104 104),(R Z6253 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2755 53),Z7381,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4042 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5072,Z1302,Z1302⟩,⟨Z2238,(R Z6808 u94 94),Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R Z7644 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R (R (R Z4735 u15 15) u78 78) u79 79),Z599,Z599⟩,⟨(R Z1497 u94 94),Z5339,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2388,Z7028,Z2388,Z2388⟩,⟨Z3256,(R Z7820 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z943,(R Z4887 u78 78),Z943,Z943⟩,⟨Z1802,(R Z5670 u106 106),Z1802,Z1802⟩,⟨(R u114 Z2598 114),Z7163,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z4919 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5766 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R (R Z7251 u94 94) u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z218 65),Z3791,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z5008 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u57 Z2089 57),(R Z6553 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),(R Z7448 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,(R (R (R Z4109 u15 15) u79 79) u124 124),Z459,Z459⟩,⟨Z1358,(R Z5190 u124 124),Z1358,Z1358⟩,⟨(R Z2293 u124 124),Z6852,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3003 57),(R Z7695 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z663,(R Z4766 u78 78),Z663,Z663⟩,⟨(R u96 Z1580 96),Z5453,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2433,Z7073,Z2433,Z2433⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4937 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1919,(R Z5811 u124 124),Z1919,Z1919⟩,⟨(R u114 Z2695 114),(R Z7301 u104 104),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3840,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1216 96),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2158,(R Z6738 u94 94),Z2158,Z2158⟩,⟨Z2859,(R Z7502 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z529,Z4254,Z529,Z529⟩,⟨Z1390,(R Z5232 u124 124),Z1390,Z1390⟩,⟨Z2342,Z6908,Z2342,Z2342⟩,⟨(R u64 Z3064 64),(R Z7739 u94 94),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4819 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5504,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z7113,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R (R Z4958 u15 15) u79 79),Z1093,Z1093⟩,⟨(R Z1976 u104 104),(R Z5869 u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2736 53),(R Z7353 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z5049 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6776,Z2222,Z2222⟩,⟨(R u57 Z2918 57),(R Z7588 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4562 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),Z5308,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2359,(R Z6982 u94 94),Z2359,Z2359⟩,⟨(R u64 Z3174 64),Z7777,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z4861 u78 78) u106 106),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1744 114),Z5570,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2487,(R Z7135 u94 94),Z2487,Z2487⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3730,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),(R (R Z4977 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2028 u104 104),(R Z6312 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2763 53),Z7388,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,(R (R Z4058 u15 15) u79 79),Z387,Z387⟩,⟨Z1316,Z5084,Z1316,Z1316⟩,⟨Z2242,(R Z6823 u104 104),Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R Z7648 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,(R (R (R Z4740 u15 15) u78 78) u79 79),Z645,Z645⟩,⟨Z1506,(R (R Z5379 u106 106) u124 124),Z1506,Z1506⟩,⟨(R (R Z2399 u78 78) u106 106),Z7042,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3260 u128 128),Z7827,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z961,(R Z4899 u78 78),Z961,Z961⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨(R u114 Z2602 114),Z7184,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z4904 u15 15) u79 79),Z969,Z969⟩,⟨(R u4 Z1825 4),Z5692,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7217 u94 94),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3738,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z4994 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2038,(R Z6455 u94 94),Z2038,Z2038⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7418,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4076 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,Z5101,Z1330,Z1330⟩,⟨Z2254,Z6834,Z2254,Z2254⟩,⟨(R u57 Z2950 57),Z7662,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1517,Z5402,Z1517,Z1517⟩,⟨Z2407,Z7056,Z2407,Z2407⟩,⟨(R u64 Z3267 64),(R Z7838 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z4925 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5784 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u113 113),Z7260,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z237,Z3800,Z237,Z237⟩,⟨Z1178,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z6585,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2833 117),Z7457,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4116 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1372,Z5196,Z1372,Z1372⟩,⟨Z2318,(R Z6870 u104 104),Z2318,Z2318⟩,⟨(R u57 Z3014 57),(R Z7718 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z668,(R Z4788 u78 78),Z668,Z668⟩,⟨(R u96 Z1588 96),(R Z5471 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2444,Z7080,Z2444,Z2444⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4944 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z5822,Z1942,Z1942⟩,⟨(R u114 Z2705 114),Z7316,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3864,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1222 96),(R (R Z5032 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6745,Z2194,Z2194⟩,⟨(R u64 Z2879 64),(R (R Z7525 u94 94) u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4330 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1396,Z5266,Z1396,Z1396⟩,⟨Z2348,Z6930,Z2348,Z2348⟩,⟨Z3076,(R Z7750 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4839 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2466 64),Z7119,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3707,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R (R Z4964 u15 15) u79 79),Z1103,Z1103⟩,⟨Z1995,(R Z5989 u94 94),Z1995,Z1995⟩,⟨(R u117 Z2743 117),(R Z7360 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3898 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z6787 u104 104),Z2228,Z2228⟩,⟨(R u57 Z2927 57),Z7600,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4698 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5313,Z1471,Z1471⟩,⟨Z2365,Z7009,Z2365,Z2365⟩,⟨(R (R Z3208 u94 94) u128 128),Z7789,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z917,(R (R Z4873 u78 78) u124 124),Z917,Z917⟩,⟨Z1782,(R Z5585 u124 124),Z1782,Z1782⟩,⟨(R (R Z2504 u104 104) u128 128),Z7143,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z4909 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R Z5706 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R Z7228 u94 94),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1156,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1156,Z1156⟩,⟨Z2052,Z6513,Z2052,Z2052⟩,⟨(R u117 Z2788 117),Z7430,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4088 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5114,Z1338,Z1338⟩,⟨Z2268,(R (R Z6842 u94 94) u104 104),Z2268,Z2268⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7683,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z656,(R (R (R Z4750 u15 15) u78 78) u79 79),Z656,Z656⟩,⟨(R Z1522 u32 32),(R Z5415 u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2418,Z7063,Z2418,Z2418⟩,⟨(R u64 Z3275 64),Z7846,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z4929 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z5788 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2673,(R Z7272 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z250,Z3806,Z250,Z250⟩,⟨Z1182,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1182,Z1182⟩,⟨Z2145,Z6719,Z2145,Z2145⟩,⟨(R u117 Z2843 117),(R Z7476 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,Z4172,Z493,Z493⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨Z2322,(R Z6891 u94 94),Z2322,Z2322⟩,⟨(R u121 Z3038 121),Z7730,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z672,(R Z4797 u78 78),Z672,Z672⟩,⟨Z1597,Z5480,Z1597,Z1597⟩,⟨(R Z2452 u79 79),Z7096,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4950 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u53 Z2724 53),(R Z7333 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3874,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z6764,Z2210,Z2210⟩,⟨(R Z2907 u128 128),Z7536,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4362,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5283,Z1418,Z1418⟩,⟨Z2352,Z6942,Z2352,Z2352⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7756 u94 94) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4846 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R Z5548 u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2470 64),Z7126,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1115,Z1115⟩,⟨Z2018,(R Z6129 u94 94),Z2018,Z2018⟩,⟨(R u117 Z2750 117),Z7373,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3990 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,Z5058,Z1296,Z1296⟩,⟨Z2235,Z6791,Z2235,Z2235⟩,⟨(R u121 Z2933 121),Z7623,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5333,Z1487,Z1487⟩,⟨Z2376,Z7018,Z2376,Z2376⟩,⟨(R u64 Z3221 64),(R Z7806 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z940,(R Z4881 u78 78),Z940,Z940⟩,⟨Z1790,(R Z5664 u106 106),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7159 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z4916 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z5757 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z7244,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3786,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R (R Z5003 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2056,(R Z6541 u94 94),Z2056,Z2056⟩,⟨(R u53 Z2809 53),(R Z7438 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,(R (R Z4104 u15 15) u79 79),Z436,Z436⟩,⟨Z1346,Z5177,Z1346,Z1346⟩,⟨(R Z2290 u106 106),(R Z6846 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7691 u94 94) u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,(R Z4761 u78 78),Z660,Z660⟩,⟨Z1568,(R Z5428 u124 124),Z1568,Z1568⟩,⟨Z2429,Z7070,Z2429,Z2429⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3611,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R Z5799 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2690 u50 50),Z7295,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,⟨(R u96 Z1210 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2152,Z6733,Z2152,Z2152⟩,⟨(R u117 Z2847 117),Z7483,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4186,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1387,(R Z5219 u124 124),Z1387,Z1387⟩,⟨Z2330,Z6897,Z2330,Z2330⟩,⟨(R Z3050 u124 124),(R Z7736 u94 94),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4806 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1640 96),Z5489,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2457 64),Z7103,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3682,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1087,(R (R Z4955 u15 15) u79 79),Z1087,Z1087⟩,⟨(R Z1972 u104 104),Z5849,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2731 53),(R Z7343 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3878,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5041 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R Z6773 u104 104),Z2219,Z2219⟩,⟨(R (R Z2911 u104 104) u128 128),Z7579,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1425 96),Z5303,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2356,(R Z6976 u104 104),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7761 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4854 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1735 u50 50),Z5564,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u64 Z2474 64),(R Z7132 u94 94),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),(R (R Z4974 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2025 u104 104),(R Z6256 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2757 53),(R Z7383 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4046 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z5073,Z1305,Z1305⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R Z7645 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z609,(R (R (R Z4736 u15 15) u78 78) u79 79),Z609,Z609⟩,⟨(R Z1498 u94 94),Z5361,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7031,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3257,(R Z7821 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z950,(R Z4888 u78 78),Z950,Z950⟩,⟨Z1808,(R Z5671 u106 106),Z1808,Z1808⟩,⟨(R u114 Z2599 114),Z7165,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R Z4920 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5770 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,(R Z7252 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),Z3793,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z6556 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2819 53),(R Z7449 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,(R (R (R Z4110 u15 15) u79 79) u124 124),Z461,Z461⟩,⟨Z1363,(R Z5191 u124 124),Z1363,Z1363⟩,⟨(R (R Z2294 u106 106) u124 124),Z6853,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),(R Z7699 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z664,(R Z4767 u78 78),Z664,Z664⟩,⟨(R u96 Z1581 96),Z5456,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2435,(R Z7076 u104 104),Z2435,Z2435⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4938 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨(R u114 Z2696 114),Z7302,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u96 Z1217 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2159,Z6739,Z2159,Z2159⟩,⟨Z2871,Z7513,Z2871,Z2871⟩⟩,⟨⟨Z535,(R Z4302 u124 124),Z535,Z535⟩,⟨Z1391,Z5233,Z1391,Z1391⟩,⟨Z2344,Z6910,Z2344,Z2344⟩,⟨(R u64 Z3069 64),(R Z7743 u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4822 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5505,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z7114,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3690,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1095,(R (R Z4959 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1977,(R Z5870 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2737 117),(R (R Z7356 u94 94) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5050 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6781,Z2223,Z2223⟩,⟨(R u57 Z2920 57),(R Z7589 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4574 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1444 u124 124),Z5309,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2360,(R Z6992 u94 94),Z2360,Z2360⟩,⟨Z3183,Z7778,Z3183,Z3183⟩⟩,⟨⟨Z901,(R (R Z4863 u78 78) u106 106),Z901,Z901⟩,⟨(R u114 Z1750 114),Z5571,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2493,(R Z7139 u104 104),Z2493,Z2493⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3732,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),(R (R Z4978 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7392,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4062 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z5085 u124 124),Z1317,Z1317⟩,⟨Z2243,Z6825,Z2243,Z2243⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7649 u94 94),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,Z5390,Z1507,Z1507⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7043 u94 94),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3261 u128 128),Z7830,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z964,(R Z4900 u78 78),Z964,Z964⟩,⟨Z1816,(R Z5684 u124 124),Z1816,Z1816⟩,⟨(R u114 Z2604 114),Z7197,(R u114 Z2604 114),(R u114 Z2604 114)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z4905 u15 15) u79 79),Z970,Z970⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7218,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3739,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z4995 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2040,(R Z6456 u94 94),Z2040,Z2040⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7419,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4080 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1335 u94 94),Z5111,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2264,Z6835,Z2264,Z2264⟩,⟨(R u57 Z2952 57),Z7663,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z653,(R (R (R Z4747 u15 15) u78 78) u79 79),Z653,Z653⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨Z2412,Z7057,Z2412,Z2412⟩,⟨(R u64 Z3269 64),(R Z7840 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4926 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z5785 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2665 u113 113),Z7261,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z242,Z3801,Z242,Z242⟩,⟨Z1179,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z6673,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2834 117),(R Z7468 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4118 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1373,(R Z5198 u106 106),Z1373,Z1373⟩,⟨Z2319,(R Z6872 u104 104),Z2319,Z2319⟩,⟨(R u57 Z3015 57),Z7723,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z669,(R Z4792 u78 78),Z669,Z669⟩,⟨Z1590,Z5476,Z1590,Z1590⟩,⟨(R Z2449 u79 79),Z7086,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4945 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,(R Z5835 u124 124),Z1948,Z1948⟩,⟨(R Z2717 u124 124),(R Z7322 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3866,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1223 96),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,(R Z6754 u94 94),Z2196,Z2196⟩,⟨Z2892,(R Z7526 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z545 u79 79),Z4334,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1398,(R Z5275 u106 106),Z1398,Z1398⟩,⟨Z2349,Z6934,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7751 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4841 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5535,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,(R Z7122 u104 104),Z2467,Z2467⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3710,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R (R Z4965 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1998,Z6016,Z1998,Z1998⟩,⟨(R u117 Z2744 117),(R Z7364 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6788,Z2230,Z2230⟩,⟨(R u57 Z2928 57),Z7601,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4718,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5322,Z1472,Z1472⟩,⟨Z2366,(R Z7010 u104 104),Z2366,Z2366⟩,⟨(R Z3209 u94 94),(R Z7797 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z922,(R Z4874 u78 78),Z922,Z922⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7146 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5715 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,(R Z7238 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3757,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,(R (R Z5000 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2053,(R Z6533 u94 94),Z2053,Z2053⟩,⟨(R u117 Z2789 117),Z7432,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4092 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),Z5137,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2273,(R Z6843 u94 94),Z2273,Z2273⟩,⟨(R u121 Z2979 121),Z7685,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z657,(R Z4752 u78 78),Z657,Z657⟩,⟨Z1553,(R Z5416 u124 124),Z1553,Z1553⟩,⟨(R Z2423 u15 15),Z7064,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 Z3276 64),Z7849,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z4930 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5793 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2675,Z7275,Z2675,Z2675⟩⟩,⟨⟨Z251,Z3823,Z251,Z251⟩,⟨(R Z1203 u32 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2147,(R Z6721 u94 94),Z2147,Z2147⟩,⟨(R u117 Z2844 117),(R Z7477 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4178 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1377,Z5207,Z1377,Z1377⟩,⟨Z2323,Z6894,Z2323,Z2323⟩,⟨(R u121 Z3039 121),(R Z7733 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z676,(R Z4798 u78 78),Z676,Z676⟩,⟨(R Z1605 u79 79),Z5481,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2453 u79 79),(R Z7097 u94 94),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R (R Z4951 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨(R u53 Z2725 53),(R Z7337 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3875,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1231,(R (R Z5038 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2215,Z6767,Z2215,Z2215⟩,⟨(R Z2908 u104 104),(R Z7568 u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z554 4),Z4366,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z5294,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2353,(R Z6961 u94 94),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7757 u94 94) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,(R Z4847 u78 78),Z864,Z864⟩,⟨(R Z1706 u113 113),(R Z5549 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u64 Z2471 64),(R Z7128 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3721,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z4970 u15 15) u79 79),Z1118,Z1118⟩,⟨Z2020,(R Z6193 u94 94),Z2020,Z2020⟩,⟨(R u117 Z2751 117),Z7379,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4010 u78 78) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,Z5059,Z1299,Z1299⟩,⟨Z2236,(R Z6796 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2934 121),(R Z7633 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z5336,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2377,(R Z7023 u104 104),Z2377,Z2377⟩,⟨Z3237,(R Z7818 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z941,(R Z4882 u78 78),Z941,Z941⟩,⟨Z1793,(R Z5665 u106 106),Z1793,Z1793⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7160 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z4917 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z5759 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,(R Z7248 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z213 65),Z3787,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R (R Z5004 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2083,(R (R Z6545 u94 94) u104 104),Z2083,Z2083⟩,⟨(R u53 Z2810 53),Z7439,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,(R (R Z4106 u15 15) u79 79),Z440,Z440⟩,⟨Z1347,Z5185,Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6850 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),(R Z7692 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z661,(R Z4764 u78 78),Z661,Z661⟩,⟨Z1571,Z5429,Z1571,Z1571⟩,⟨Z2430,Z7071,Z2430,Z2430⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4935 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z5800,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2691,Z7296,Z2691,Z2691⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨(R u96 Z1213 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2154,Z6736,Z2154,Z2154⟩,⟨(R u117 Z2848 117),Z7484,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4242 u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨Z2334,Z6898,Z2334,Z2334⟩,⟨Z3062,(R Z7737 u94 94),Z3062,Z3062⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4810 u78 78) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1649 96),Z5492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2458,(R Z7108 u94 94),Z2458,Z2458⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨(R Z1973 u104 104),Z5852,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2732 53),Z7344,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5047 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z6774,Z2220,Z2220⟩,⟨(R u57 Z2916 57),(R Z7582 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4418,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1426 96),Z5305,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2357,Z6978,Z2357,Z2357⟩,⟨Z3158,(R Z7764 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4859 u78 78) u106 106),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1736 u50 50),Z5567,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2481,(R Z7133 u94 94),Z2481,Z2481⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R (R Z4975 u15 15) u79 79),Z1125,Z1125⟩,⟨(R Z2026 u104 104),Z6280,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2761 53),(R Z7384 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4052 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z5074,Z1310,Z1310⟩,⟨Z2240,(R Z6819 u94 94),Z2240,Z2240⟩,⟨(R u121 Z2940 121),(R (R Z7646 u94 94) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1499,Z5371,Z1499,Z1499⟩,⟨(R (R Z2397 u78 78) u106 106),Z7034,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3258 u128 128),Z7823,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z954,(R Z4894 u78 78),Z954,Z954⟩,⟨Z1813,Z5675,Z1813,Z1813⟩,⟨(R u114 Z2600 114),Z7168,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R Z4921 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5772 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,(R Z7253 u94 94),Z2658,Z2658⟩⟩,⟨⟨Z225,Z3794,Z225,Z225⟩,⟨Z1172,(R (R Z5010 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u121 Z2121 121),(R Z6557 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2820 53),(R Z7450 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,(R (R (R Z4112 u15 15) u79 79) u124 124),Z462,Z462⟩,⟨Z1367,Z5192,Z1367,Z1367⟩,⟨Z2295,Z6854,Z2295,Z2295⟩,⟨(R u57 Z3011 57),Z7700,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z665,(R Z4773 u78 78),Z665,Z665⟩,⟨(R u96 Z1583 96),(R Z5464 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2438,Z7077,Z2438,Z2438⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4941 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R Z5814 u124 124),Z1935,Z1935⟩,⟨Z2698,Z7303,Z2698,Z2698⟩⟩,⟨⟨(R Z279 u78 78),Z3860,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1218,(R (R Z5028 u15 15) u79 79),Z1218,Z1218⟩,⟨Z2161,(R Z6742 u104 104),Z2161,Z2161⟩,⟨(R u64 Z2876 64),(R Z7516 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4304 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1392,Z5249,Z1392,Z1392⟩,⟨Z2345,Z6914,Z2345,Z2345⟩,⟨(R u64 Z3070 64),(R Z7744 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4823 u78 78) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5506 u124 124),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2463,Z7115,Z2463,Z2463⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3691,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R (R Z4961 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1982,Z5871,Z1982,Z1982⟩,⟨(R u117 Z2739 117),(R Z7357 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6782,Z2224,Z2224⟩,⟨(R u57 Z2921 57),(R Z7593 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4578 u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R Z5310 u124 124),Z1447,Z1447⟩,⟨Z2361,(R (R Z6995 u94 94) u104 104),Z2361,Z2361⟩,⟨(R Z3205 u128 128),(R Z7783 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u114 Z905 114),(R (R Z4866 u78 78) u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1760 u106 106),Z5582,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7140,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z4991 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2032,(R Z6361 u94 94),Z2032,Z2032⟩,⟨(R u117 Z2781 117),Z7393,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4064 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5086,Z1322,Z1322⟩,⟨Z2245,Z6827,Z2245,Z2245⟩,⟨Z2946,(R Z7650 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4742 u15 15) u78 78) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1508,Z5396,Z1508,Z1508⟩,⟨Z2401,Z7044,Z2401,Z2401⟩,⟨Z3263,(R Z7833 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z966,(R (R Z4901 u78 78) u124 124),Z966,Z966⟩,⟨Z1817,Z5685,Z1817,Z1817⟩,⟨(R u114 Z2605 114),Z7198,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z4906 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5703,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7221 u104 104),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3741,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,(R (R Z4997 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2044,Z6477,Z2044,Z2044⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7424 u94 94),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R Z5112 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2266,Z6836,Z2266,Z2266⟩,⟨(R u57 Z2953 57),Z7665,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z654,(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),Z654,Z654⟩,⟨Z1519,Z5413,Z1519,Z1519⟩,⟨Z2413,(R Z7058 u94 94),Z2413,Z2413⟩,⟨(R u64 Z3270 64),Z7843,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R (R Z5786 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z7263,Z2666,Z2666⟩⟩,⟨⟨Z248,Z3803,Z248,Z248⟩,⟨Z1180,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1180,Z1180⟩,⟨(R Z2131 u106 106),Z6681,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2835 117),(R Z7474 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4120 u15 15) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1374,Z5201,Z1374,Z1374⟩,⟨Z2320,Z6874,Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z7724,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z670,(R Z4794 u78 78),Z670,Z670⟩,⟨Z1592,(R Z5478 u124 124),Z1592,Z1592⟩,⟨(R Z2450 u79 79),(R Z7089 u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4948 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,⟨(R u53 Z2722 53),Z7323,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3868,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1224,(R (R Z5034 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2198,Z6755,Z2198,Z2198⟩,⟨Z2898,(R Z7527 u94 94),Z2898,Z2898⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨Z1409,Z5278,Z1409,Z1409⟩,⟨Z2350,Z6939,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7754 u94 94) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4842 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2468 64),Z7123,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R Z4967 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2003,(R Z6061 u94 94),Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z7365,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R Z5056 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6789,Z2232,Z2232⟩,⟨(R u57 Z2929 57),Z7603,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4722 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5325,Z1473,Z1473⟩,⟨Z2367,Z7013,Z2367,Z2367⟩,⟨Z3211,Z7800,Z3211,Z3211⟩⟩,⟨⟨Z935,(R Z4876 u78 78),Z935,Z935⟩,⟨Z1788,(R Z5660 u124 124),Z1788,Z1788⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7152 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z4912 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5729 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z7239,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z5001 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2054,(R Z6536 u94 94),Z2054,Z2054⟩,⟨Z2806,(R Z7434 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4096 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),Z5171,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2275,(R Z6844 u94 94),Z2275,Z2275⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7688 u94 94),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z658,(R Z4753 u78 78),Z658,Z658⟩,⟨Z1564,Z5417,Z1564,Z1564⟩,⟨(R Z2425 u15 15),Z7065,(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R Z4932 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u117 Z1909 117),Z5794,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,(R Z7280 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z254,Z3830,Z254,Z254⟩,⟨(R Z1207 u32 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2149,Z6727,Z2149,Z2149⟩,⟨(R u117 Z2845 117),Z7479,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4180 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2325,(R Z6895 u104 104),Z2325,Z2325⟩,⟨(R u121 Z3040 121),(R Z7734 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z677,(R Z4802 u78 78),Z677,Z677⟩,⟨(R u96 Z1637 96),Z5483,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z7098,Z2454,Z2454⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3651,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z4952 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1970,(R Z5847 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2728 53),Z7339,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨Z1235,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1235,Z1235⟩,⟨Z2216,Z6768,Z2216,Z2216⟩,⟨(R (R Z2909 u104 104) u128 128),Z7574,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5296,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2354,Z6967,Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7759 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R Z4848 u78 78),Z885,Z885⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨Z2472,(R Z7129 u94 94),Z2472,Z2472⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,(R (R Z4971 u15 15) u79 79),Z1121,Z1121⟩,⟨Z2021,Z6236,Z2021,Z2021⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7380,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4024 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,Z5071,Z1300,Z1300⟩,⟨Z2237,(R Z6800 u104 104),Z2237,Z2237⟩,⟨(R u121 Z2935 121),(R Z7643 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),Z5338,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2382,(R Z7025 u104 104),Z2382,Z2382⟩,⟨Z3254,(R Z7819 u104 104),Z3254,Z3254⟩⟩,⟨⟨Z942,(R Z4885 u78 78),Z942,Z942⟩,⟨Z1799,(R Z5668 u106 106),Z1799,Z1799⟩,⟨(R u114 Z2597 114),(R Z7161 u104 104),(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z5761 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,(R Z7250 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z5005 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z6549 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),(R (R Z7447 u94 94) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z453,(R (R Z4108 u15 15) u79 79),Z453,Z453⟩,⟨Z1349,Z5188,Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),Z6851,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),(R Z7693 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z662,(R (R Z4765 u78 78) u124 124),Z662,Z662⟩,⟨(R (R Z1574 u15 15) u32 32),Z5446,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2432,(R Z7072 u94 94),Z2432,Z2432⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4936 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z5801,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2693 114),(R Z7297 u94 94),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3839,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1215,(R (R Z5025 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2157,Z6737,Z2157,Z2157⟩,⟨Z2857,(R Z7491 u94 94),Z2857,Z2857⟩⟩,⟨⟨Z523,Z4246,Z523,Z523⟩,⟨Z1389,Z5228,Z1389,Z1389⟩,⟨Z2336,Z6904,Z2336,Z2336⟩,⟨(R u64 Z3063 64),(R Z7738 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4811 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5493,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2459,(R Z7112 u104 104),Z2459,Z2459⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z4957 u15 15) u79 79),Z1090,Z1090⟩,⟨(R Z1974 u104 104),Z5864,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2735 53),Z7349,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z6775,Z2221,Z2221⟩,⟨(R u57 Z2917 57),Z7584,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4510,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R Z5307 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2358,Z6980,Z2358,Z2358⟩,⟨(R u64 Z3173 64),Z7773,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4860 u78 78) u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1738 u50 50),Z5568,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2484,(R Z7134 u94 94),Z2484,Z2484⟩,Z3454⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z4976 u15 15) u79 79) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2027 u104 104),(R Z6309 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2762 53),(R Z7386 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4056 u15 15) u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1311,Z5081,Z1311,Z1311⟩,⟨Z2241,Z6821,Z2241,Z2241⟩,⟨(R u121 Z2941 121),(R Z7647 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z644,(R (R (R Z4739 u15 15) u78 78) u79 79),Z644,Z644⟩,⟨Z1505,(R Z5377 u106 106),Z1505,Z1505⟩,⟨(R Z2398 u78 78),Z7040,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3259 u128 128),Z7824,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z958,(R Z4896 u78 78),Z958,Z958⟩,⟨Z1814,Z5676,Z1814,Z1814⟩,⟨(R u114 Z2601 114),Z7179,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R Z4922 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5773 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,(R Z7254 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z228,Z3797,Z228,Z228⟩,⟨Z1176,(R (R Z5011 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R Z6560 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),(R Z7451 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R (R Z4113 u15 15) u79 79),Z464,Z464⟩,⟨Z1368,Z5193,Z1368,Z1368⟩,⟨Z2299,Z6865,Z2299,Z2299⟩,⟨(R u57 Z3012 57),Z7701,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z666,(R Z4780 u78 78),Z666,Z666⟩,⟨(R u96 Z1584 96),(R Z5465 u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2439,Z7078,Z2439,Z2439⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5816,Z1937,Z1937⟩,⟨Z2699,Z7304,Z2699,Z2699⟩⟩,⟨⟨(R Z280 u78 78),Z3861,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2162,Z6743,Z2162,Z2162⟩,⟨(R u64 Z2877 64),Z7517,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4306,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨Z2346,(R Z6922 u94 94),Z2346,Z2346⟩,⟨(R u64 Z3071 64),(R (R Z7748 u94 94) u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4824 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5507 u124 124),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u64 Z2464 64),Z7116,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3692,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,(R (R Z4962 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1984,(R Z5872 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2740 117),(R Z7358 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),(R (R Z5052 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,(R Z6783 u94 94),Z2225,Z2225⟩,⟨(R u57 Z2922 57),(R Z7595 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4582 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R Z5311 u124 124),Z1469,Z1469⟩,⟨Z2363,(R Z6997 u94 94),Z2363,Z2363⟩,⟨(R (R Z3206 u94 94) u128 128),Z7787,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4869 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R Z2502 u104 104),Z7141,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1134,Z1134⟩,⟨Z2033,(R Z6409 u94 94),Z2033,Z2033⟩,⟨(R u117 Z2782 117),Z7400,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4066 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5087,Z1328,Z1328⟩,⟨Z2248,(R Z6829 u94 94),Z2248,Z2248⟩,⟨(R u57 Z2947 57),Z7656,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4743 u15 15) u78 78) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1509,Z5399,Z1509,Z1509⟩,⟨Z2403,Z7049,Z2403,Z2403⟩,⟨(R u64 Z3265 64),(R Z7834 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z967,(R (R Z4902 u78 78) u124 124),Z967,Z967⟩,⟨Z1818,Z5686,Z1818,Z1818⟩,⟨(R u114 Z2606 114),Z7204,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31575 ok31575)
