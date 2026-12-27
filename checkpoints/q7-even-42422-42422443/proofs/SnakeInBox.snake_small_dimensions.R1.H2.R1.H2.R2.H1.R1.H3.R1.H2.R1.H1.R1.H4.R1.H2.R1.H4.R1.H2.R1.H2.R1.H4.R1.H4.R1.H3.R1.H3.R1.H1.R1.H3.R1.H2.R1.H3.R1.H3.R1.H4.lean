import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s34683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 846777896827027504) (lf 90117)) (node (lf 3422904355) (lf 113258624057422) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 1026916380874407982) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491))) (node (node (lf 1646737) (lf 3375461) (lf 1044957174105440350) (lf 1646737)) (node (lf 3959791659) (lf 126452897923174) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 102262098264122) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 124809335308356) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 113254932381701) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 1026933971449659420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1035941171509903438) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056403) (lf 846767998940528654) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 95666572345390) (lf 12416393365) (lf 12416393365)) (node (lf 12819308695) (lf 1026915279752036396) (lf 12819308695) (lf 12819308695)) (node (lf 1549287205720621080) (lf 1022407284762116108) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260681) (lf 846773497035620374) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3375425) (lf 7969876242132420296752) (lf 1138823)) (node (lf 125906229436579) (lf 126450682986501) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 918833288352202804) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 1022418281489170468) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 963864884028997660) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1035930176393625658) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 127558584336488) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 9060614172) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 117656066375708) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858316945) (lf 125351842578516) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 6789122476433113088020) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 927843786745823290) (lf 14698111115) (lf 14698111115)) (node (lf 1515689) (lf 1035922480617537580) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 1022405085873045518) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 990888685379911706) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3457357) (lf 999903583498125374) (lf 1220741)) (node (lf 127004935774371) (lf 117656670568534) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393167559) (lf 8486466143189543338036) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044962122311188646) (lf 138001327194160) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 95665028186140) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 112158642438220) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 7969732107153134878732) (lf 8523735143) (lf 8523735143))) (node (node (lf 83572884127876) (lf 963864887183458348) (lf 83572884127876) (lf 83572884127876)) (node (lf 12148170899) (lf 6862972516317008347180) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1026938371106963542) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 990888684977258516) (lf 1007707) (lf 1007707))) (node (node (lf 14966595739) (lf 102263507877946) (lf 14966595739) (lf 14966595739)) (node (lf 103916399583387) (lf 8412553062806469427246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576312102422495310) (lf 1022421578950361108) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3490077) (lf 990888685782564896) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335889) (lf 3211609) (lf 8560181070686570725444) (lf 335889)) (node (lf 3825606697) (lf 119855828156506) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 8486421110491804434490) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 1044959920468590648) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842263877932630150) (lf 95666437472263) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 963872580610506780) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 981897974504915022) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312604388730732592) (lf 8191210129628363997196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1761431) (lf 95663149137925) (lf 1761431) (lf 1761431)) (node (lf 134702859493557) (lf 8486340038001930223660) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 119855224062042) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457101795695841518534718) (lf 990896381558767636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771900466610318) (lf 112158642372613) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1432213954964701230) (lf 963865983540953134) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1827033) (lf 1022435872735952918) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 990910676015448096) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3309881) (lf 855787295105073200) (lf 286727)) (node (lf 8338730055520019054755) (lf 113258019799047) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1035923580263383086) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1130504672277626912) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793767374980) (lf 3506533) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775267) (lf 8926511216) (lf 3959775267) (lf 3959775267)) (node (lf 5167996995) (lf 8412679170193105797178) (lf 5167996995) (lf 5167996995)) (node (lf 1958091) (lf 1022435875957178438) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 5637373959) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 113258154016796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 113258154295374) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 8191210130727875624974) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 98964972666932) (lf 14564139161) (lf 14564139161)) (node (lf 12013854871) (lf 8486466138791496826924) (lf 12013854871) (lf 12013854871)) (node (lf 14564384969) (lf 124807187365900) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 891816090379272214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3522881) (lf 990910677089189936) (lf 1335435)) (node (lf 125906229502117) (lf 8322187269) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8043708256622689763380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 1022435873675477028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 94565516541980) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 102263038017594) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 9060712476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 119855089664028) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432081) (lf 126452159529044) (lf 14027432081) (lf 14027432081)) (node (lf 2007257) (lf 990879888884105236) (lf 2007257) (lf 2007257))) (node (node (lf 981886983751221386) (lf 963872580610506757) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1022424877082640398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 120958896783386) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3490127) (lf 120959568150598) (lf 188423)) (node (lf 127005338427555) (lf 117656670683222) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 981883682330198068) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498665) (lf 120958091026480) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 918833285130780700) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 963882478899740748) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 846773496364531724) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 1035922479140667397) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 783720901484331052) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 1035945570495938646) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1711436586065756268) (lf 7969822183543728963604) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819112079) (lf 102263037575175) (lf 12819112079) (lf 12819112079)) (node (lf 9224227824150619963546) (lf 837765196658720814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1022435872601735188) (lf 1827035) (lf 1827035)) (node (lf 3244321) (lf 990893083829141536) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3342681) (lf 990910678431367236) (lf 598057)) (node (lf 11879653543) (lf 125352647884805) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 927843783457488954) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 15235514556) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 8926494727) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 102262903357468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104534087) (lf 8043744299713359953998) (lf 52232104534087) (lf 52232104534087)) (node (lf 958515) (lf 6051198666989325418510) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 981880385204600878) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 918828887621337132) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 125352647983204) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 7674737328758622568468) (lf 3260675) (lf 3260675))) (node (node (lf 999903581619536014) (lf 113255335444485) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1564847) (lf 95665968021550) (lf 1564847) (lf 1564847)) (node (lf 1826977) (lf 1022405086678351898) (lf 1826977) (lf 1826977)) (node (lf 3440941) (lf 7231916400593078714404) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 972880885416919088) (lf 286739)) (node (lf 55528894341157) (lf 113258154016775) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128323) (lf 7600896326860307644468) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930162274341) (lf 1022431475360464928) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812062219) (lf 3424615) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 8926511228) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 963872583295090746) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 1022435876628267088) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 117656804573212) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 126450682986524) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 117655261069396) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 7969885230639977381902) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 1035926877187244037) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167016493206) (lf 981879284283686956) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232909840411) (lf 1022431474018287628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 990906277297782806) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3227973) (lf 120958897029176) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8456404999) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 963869282075836468) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022418281623388198) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532859376786292748) (lf 837765192095219740) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386436) (lf 927853680941187148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 846761401736445964) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 9060728860) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 125352647884828) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8456732756) (lf 6107603027) (lf 6107603027)) (node (lf 16443449529) (lf 7010501419716539875348) (lf 16443449529) (lf 16443449529))) (node (node (lf 18143888187405) (lf 981886982274367546) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 810743597954924590) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1044959917650018318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 999920073890840602) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3260753) (lf 999913479102775376) (lf 1237127)) (node (lf 1384489) (lf 1035947769988956250) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1035926878664048692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 1044959919931719728) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 6936768500368374268044) (lf 1026919677798285340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1026932873548824652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 8560081960708442816524) (lf 16040714415) (lf 16040714415))) (node (node (lf 1252047976952643590) (lf 94566321848325) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11363716797751741530148) (lf 8412526040109193527340) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12544308436063486509076) (lf 8486529214475047567450) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436586065756268) (lf 891816090245054484) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062935) (lf 112155823800327) (lf 12819062935) (lf 12819062935)) (node (lf 12685099188) (lf 918829989951537198) (lf 12685099188) (lf 12685099188)) (node (lf 122610245099727) (lf 1044959918052671508) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 936852087324147744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3473755) (lf 8191327255104513048646) (lf 1384583)) (node (lf 12416524453) (lf 125353386295396) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 8486430117691059191866) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 1022424880303865918) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 95660598853637) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155303) (lf 963882476215304220) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 963883578277150798) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 8191020979543525720078) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 918828890439909420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962077846) (lf 126452293828710) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3449251) (lf 1044956069761974292) (lf 3449251) (lf 3449251))) (node (node (lf 2214830097) (lf 963883575726948359) (lf 2214830097) (lf 2214830097)) (node (lf 3825606689) (lf 963865985285799982) (lf 3825606689) (lf 3825606689)) (node (lf 1810641) (lf 124807187480602) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 891816091318796324) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3211583) (lf 7674701315354766327856) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 119852807913477) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 837768494254080052) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1022439171941974048) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 810742494416699420) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 981886981804605498) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 124809335472216) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 125353386082332) (lf 10403094675) (lf 10403094675)) (node (lf 7583703081) (lf 981902372551442460) (lf 7583703081) (lf 7583703081)) (node (lf 12396576851988690042896) (lf 1035947767908483156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 6493947549655459119124) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404369013426299748362) (lf 98964972994612) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825639465) (lf 1026915280557473836) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 1044959917515800588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 846764701210902554) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3211591) (lf 882809993186279486) (lf 172037)) (node (lf 88859811084653856798556166) (lf 1026938371710943318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 98963563380788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 124809335062566) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 963865983540641820) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 1026932871938080844) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 990879888347234316) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840614172431630340) (lf 918828890909671468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 126452293746716) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 981902374833176662) (lf 14698602707) (lf 14698602707)) (node (lf 15638143161) (lf 7010555462912068419604) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279039888305586188) (lf 102263507779642) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104749883086422042) (lf 7600896323561772761134) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 1022408384810631188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 6789194540624220913696) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204805) (lf 3490133) (lf 990899682912272446) (lf 204805)) (node (lf 7046766631) (lf 119855828140122) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 98964503232564) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 1022431476971077688) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13892722831) (lf 3441023) (lf 13892722831) (lf 13892722831)) (node (lf 8707709974640019669132) (lf 98964502642716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 112158508449868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 120958896668684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 837765197128482862) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740197) (lf 837764094328520748) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1035947768579670106) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 999902481302142996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819030159) (lf 1035940071326973957) (lf 12819030159) (lf 12819030159)) (node (lf 4228341807) (lf 8486430111093989425198) (lf 4228341807) (lf 4228341807)) (node (lf 14967087321) (lf 1022408384944848918) (lf 14967087321) (lf 14967087321)) (node (lf 3162407) (lf 1044938478381236256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3277151) (lf 999920077514719312) (lf 1384581)) (node (lf 15637881001) (lf 126452763689062) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 963872580610719802) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1130525565012131902) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 102263507337244) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 112158642372636) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 981897976920883278) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007267) (lf 990876589946519566) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 95666572329006) (lf 10268893333) (lf 10268893333)) (node (lf 12819308723) (lf 8412643133699505373228) (lf 12819308723) (lf 12819308723)) (node (lf 48934106603545) (lf 1022398488668962828) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1026933973664432206) (lf 1335331) (lf 1335331)) (node (lf 175926021586976) (lf 981880383795314734) (lf 175926021586976) (lf 175926021586976)) (node (lf 14564335777) (lf 1022435873004388378) (lf 14564335777) (lf 14564335777)) (node (lf 3309873) (lf 999920074561929252) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 7010591507102250238000) (lf 155653)) (node (lf 11208532131) (lf 113258758275150) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1026916381008625710) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1022408385615937568) (lf 843875) (lf 843875))) (node (node (lf 1384601) (lf 3391845) (lf 1384601) (lf 1384601)) (node (lf 3020251147) (lf 8322416645) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443769540) (lf 102262903570490) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 113254932381703) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 1035941172315209806) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 846773496498749454) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 14563877013) (lf 14563877013)) (node (lf 12416508055) (lf 94566456393772) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 1022408384273760268) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 990888685111476246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3408193) (lf 990899681972748336) (lf 1204359)) (node (lf 99517413531813) (lf 126452763508820) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 918833288486420532) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 124807187562532) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3539307) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 981879282806915100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 1035930177198932026) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1044959923018727518) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 8321728517) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 117656200593436) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 125352647884884) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 846764700808249364) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 927843786880041018) (lf 14698373275) (lf 14698373275)) (node (lf 1515673) (lf 94566322405420) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 1022407284896333838) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 8191147086930162090010) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3490125) (lf 120959433932868) (lf 1351813)) (node (lf 11745435815) (lf 117656066375685) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 963869283820683316) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 1022424879364341808) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 95665833492508) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 8043744298613848326220) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 8191093036038052151308) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 981879285692973100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 7895990184446622285868) (lf 1532083) (lf 1532083)) (node (lf 981902380672499858) (lf 1026938371241181270) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007675) (lf 8191147083631627206676) (lf 1007675) (lf 1007675))) (node (node (lf 10805764239) (lf 102263642095674) (lf 10805764239) (lf 10805764239)) (node (lf 105015911211163) (lf 8486340039101441851438) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576329145188302926) (lf 1022424877485293588) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3522845) (lf 8191147090228696973344) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598033) (lf 3227993) (lf 990906280384790596) (lf 598033)) (node (lf 7046832169) (lf 1035953265466703877) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 918836586081779770) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 124807724630084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 119855693643783) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 981886979388424220) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 113257214541902) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 990899679556829196) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 95666437783598) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 837764096207568940) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 119855224160346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 8191210134026410508308) (lf 3162371) (lf 3162371))) (node (node (lf 999887088542466190) (lf 112159112544332) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12819325103) (lf 981880382318870574) (lf 12819325103) (lf 12819325103)) (node (lf 14967054497) (lf 124809334931478) (lf 14967054497) (lf 14967054497)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3326265) (lf 882808892869345328) (lf 155659)) (node (lf 1351717) (lf 113258758373454) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 95665834033198) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 124807187529760) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3539301) (lf 1138699) (lf 1138699)) (node (lf 3959775243) (lf 8456634375) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 8486466146488078221370) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 124809335324742) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 9060384796) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 117653516222492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 113258154393678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1126034062429536434) (lf 7305793436785970806798) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7969822190145161576596) (lf 963869285229969460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819161239) (lf 963864886579478572) (lf 12819161239) (lf 12819161239)) (node (lf 1777865) (lf 1022421578413490188) (lf 1777865) (lf 1777865)) (node (lf 3244301) (lf 972880883672088598) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3547567) (lf 999920075367235632) (lf 1597579)) (node (lf 6641602578041397330052) (lf 8926494804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 927840486801653812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 124809335046180) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 94566321848348) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 102263038115898) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 6493920523659648335884) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 8455946245) (lf 1220629) (lf 1220629)) (node (lf 97318457376912) (lf 119855223881756) (lf 97318457376912) (lf 97318457376912)) (node (lf 941365585509941392) (lf 126452293746772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007225) (lf 6493992585651732906004) (lf 2007225) (lf 2007225))) (node (node (lf 18143888236565) (lf 963872583764852794) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115755) (lf 7896017207143898185774) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675162) (lf 1022431474152505358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 990896381961420826) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3178833) (lf 999907981544636486) (lf 319495)) (node (lf 15503515811) (lf 117656804900950) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 981883683135504436) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 124809335144496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884133) (lf 927840484519739420) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 981896876469731404) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 7231916387398939181068) (lf 7449731119) (lf 7449731119))) (node (node (lf 1252013892092182534) (lf 1035922481221517356) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550824083) (lf 783720901618548780) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 117656066588758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 990893083023835156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595727) (lf 102263642112058) (lf 14966595727) (lf 14966595727)) (node (lf 9224218816401005428890) (lf 918829987132964910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967038159) (lf 124809334915092) (lf 14967038159) (lf 14967038159)) (node (lf 3277089) (lf 8191183119025716002848) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 999920076709412932) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 125353252061284) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 7896134307331279798330) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 16846127292) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 8926511111) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 102263037575196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104534031) (lf 8412679181188222074958) (lf 52232104534031) (lf 52232104534031)) (node (lf 974947) (lf 6493920524759159963662) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 981880382318559239) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 8412634126500250615852) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917878962176198) (lf 125352782200932) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293443) (lf 8191246162823429537812) (lf 3293443) (lf 3293443))) (node (node (lf 999903581216882830) (lf 113258623828046) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4228325425) (lf 8043744282121173909550) (lf 4228325425) (lf 4228325425)) (node (lf 14832836817) (lf 1022407285701640218) (lf 14832836817) (lf 14832836817)) (node (lf 3457325) (lf 7969786163542802956324) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 120958896963632) (lf 548883)) (node (lf 88253503491431971867082756) (lf 113258758389838) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 837768492375031860) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1022435873407041568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885902347) (lf 3457383) (lf 2885902347) (lf 2885902347)) (node (lf 12550774955) (lf 8456732679) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 8486484160886587736122) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 124809335406672) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 119852807454725) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 7516880924) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 117656066375764) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566517) (lf 990910674807488526) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707987) (lf 1035926879268028468) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954029718) (lf 981879285088993324) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696389844703002698) (lf 1022435872064864268) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 999920073622405142) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 999902483718062136) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 9060728916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 981883680853753908) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3539313) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 918829986595848220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12248998395249496195084) (lf 927853681746493516) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906480301) (lf 990876589812301836) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 783720902088310828) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 125352782102556) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 8412697199984778100822) (lf 5704933443) (lf 5704933443)) (node (lf 1908953) (lf 7231862348601457147924) (lf 1908953) (lf 1908953))) (node (node (lf 1279039888305635348) (lf 981886982408585274) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957909034) (lf 810743598760230958) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853197) (lf 1022401787740766228) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 6493992592248802672672) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3342673) (lf 120960776110168) (lf 1368199)) (node (lf 2751782949) (lf 119855693824090) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1035926878798266420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 124807187726392) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709976289488486564) (lf 1035926877187244060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1026932873683042380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 990893082486964236) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10268893331) (lf 94566926483500) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 810742499248603180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 1026940569324912730) (lf 1761367) (lf 1761367)) (node (lf 208915598835820) (lf 936852086518841364) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14966546583) (lf 963882479369502796) (lf 14966546583) (lf 14966546583)) (node (lf 12685099180) (lf 927837186387722286) (lf 12685099180) (lf 12685099180)) (node (lf 14967070935) (lf 1022401787874983958) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 972880884343177248) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3490139) (lf 1044956073117417542) (lf 1646727)) (node (lf 15637749925) (lf 126451354222597) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 927843785336537146) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1022435875420307518) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 95666437472284) (lf 3288604689) (lf 3288604689)) (node (lf 97318524477583) (lf 1035940071326973980) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 963883578411368526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 95666438012974) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 927836086876094508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 126452293927014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 990876590483390486) (lf 3482023) (lf 3482023))) (node (node (lf 1297054836503805968) (lf 963883579015348302) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1441185969377509408) (lf 963865986091106350) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14832771233) (lf 1022424877887946778) (lf 14832771233) (lf 14832771233)) (node (lf 3408175) (lf 972880884611612708) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 7969849220534656024624) (lf 1204357)) (node (lf 95119098552483) (lf 119855693643860) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 837768495059386420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 1044959918857977888) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 837764092583575580) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1026922977138868282) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1022439175700070488) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 126450682527749) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 1026938369496236060) (lf 7583703057) (lf 7583703057)) (node (lf 12396716465226540187664) (lf 119854284357716) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007269) (lf 846761402273316884) (lf 2007269) (lf 2007269))) (node (node (lf 12550627475) (lf 98964973010996) (lf 12550627475) (lf 12550627475)) (node (lf 3825639449) (lf 1026915281362780204) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825607806998102042) (lf 1022398488803180558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 990879889286758426) (lf 3293455) (lf 3293455)))) (node (node (node (lf 303109) (lf 3260743) (lf 936853188714823742) (lf 303109)) (node (lf 10847144904496058220550) (lf 1035945568885194757) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 98964502904884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1044959919260631078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3539315) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 981880382318559260) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 1035940071327039564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523751535) (lf 6493992581253686394892) (lf 8523751535) (lf 8523751535))) (node (node (lf 83418980840616371656237060) (lf 927836090164428844) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 8322416668) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 981902374967394390) (lf 14430134467) (lf 14430134467)) (node (lf 134155989614776) (lf 7231916391796985692180) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10805797015) (lf 102262098051079) (lf 10805797015) (lf 10805797015)) (node (lf 105016045559987) (lf 837765193840148526) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451415) (lf 1022413882368851988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 846773497706709024) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335877) (lf 3424599) (lf 990910678028714046) (lf 335877)) (node (lf 3288670245) (lf 119855223881733) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 918836584202731578) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1022435875017654328) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488437388) (lf 918836583665713180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 112158642667596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 999902480765272076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237139) (lf 837765197262700590) (lf 1237139) (lf 1237139)) (node (lf 103915996995733) (lf 7896044227642150830124) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1035947769384976474) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 1044938477575929876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966513807) (lf 112159112429644) (lf 14966513807) (lf 14966513807)) (node (lf 8523341883) (lf 927837188266770478) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 1022424877619511318) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 8191210140623480274976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3318163) (lf 1044956073788506192) (lf 1646725)) (node (lf 1400875) (lf 126452897906790) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 981886979388637242) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 102263641554972) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 113255335444508) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 8486529207877977800782) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 95665967710213) (lf 10805780631) (lf 10805780631)) (node (lf 12416606375) (lf 927836089560449068) (lf 12416606375) (lf 12416606375)) (node (lf 12691760790363645214744) (lf 1022399588180606988) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 990879889018322966) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1035941170838618117) (lf 2617548835) (lf 2617548835)) (node (lf 175925618933792) (lf 981880384600621102) (lf 175925618933792) (lf 175925618933792)) (node (lf 1777825) (lf 124809334964250) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 846773498109362214) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 990893084902883376) (lf 90119)) (node (lf 12013838499) (lf 113258019799045) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1035923579323858990) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195))) (node (node (lf 1646745) (lf 3424613) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 8926494832) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 102263037788218) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 113258757996572) (lf 14026940557) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 113257214492700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1035941172449427534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 12416458905) (lf 12416458905)) (node (lf 12819259559) (lf 8043744281021662281772) (lf 12819259559) (lf 12819259559)) (node (lf 1777879) (lf 1022413881831981068) (lf 1777879) (lf 1777879)) (node (lf 3326217) (lf 7969822184643240591382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3440961) (lf 990900781484392496) (lf 1335431)) (node (lf 125905692598437) (lf 7516880901) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 927840484922605620) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1022424878559035428) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 1026915279751708700) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 1035930177333149754) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 8926494748) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409704) (lf 1035947767908483100) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027448465) (lf 125352782102612) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 102260219002885) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 94566456623148) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1022408384407977998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 990893083426488346) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3408207) (lf 999906882033008708) (lf 1613957)) (node (lf 15503532199) (lf 117656670666838) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 963869284625989684) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1022431476434206768) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812916909) (lf 95665967710236) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 8486466156383682871372) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 846767998806310924) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966046916740) (lf 1026915281966759980) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466531) (lf 8043564137036567134252) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 1035945569556414550) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 846777894947979284) (lf 2056411) (lf 2056411))) (node (node (lf 12819112087) (lf 102263037575173) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150620029098) (lf 837765195719196718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070935) (lf 1022425976996937748) (lf 14967070935) (lf 14967070935)) (node (lf 3178785) (lf 846777895753285664) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3277145) (lf 8191291225207982391364) (lf 335897)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 918836586887086138) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 124808529936464) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 126452897726469) (lf 1140973581) (lf 1140973581)) (node (lf 34637770711055) (lf 1026922976333217820) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 113258019848270) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 990910674673270796) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 963865986695086126) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 837764097012875308) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1035953266943115364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 8560145015501272629268) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619568790) (lf 112158642372615) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1564859) (lf 1035923578652622894) (lf 1564859) (lf 1564859)) (node (lf 1827025) (lf 1022439171270885398) (lf 1827025) (lf 1827025)) (node (lf 3375405) (lf 846773497975144484) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 891816092124102704) (lf 286731)) (node (lf 55528894275619) (lf 113258154016773) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 95665968250926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022424878290599968) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3359079) (lf 1006739467) (lf 1006739467)) (node (lf 90067113590792198824411146) (lf 9060728944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996939) (lf 963872582355566650) (lf 5167996939) (lf 5167996939)) (node (lf 1859787) (lf 1022439174492110918) (lf 1859787) (lf 1859787))) (node (node (lf 7674638256168252850316) (lf 117653515763717) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 119852807913500) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 981902372551442516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 7674728318260832927758) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 981883683739484212) (lf 1269787) (lf 1269787)) (node (lf 104465954128038) (lf 963864886713696300) (lf 104465954128038) (lf 104465954128038)) (node (lf 1777817) (lf 1022424876948422668) (lf 1777817) (lf 1777817)) (node (lf 3260685) (lf 120958896750614) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3178821) (lf 855787295641944120) (lf 1335443)) (node (lf 8412490009117514285188) (lf 8456404997) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 927840487606960180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1044959919126413348) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3457393) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532859376786292772) (lf 94566456066076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 7896134317226884448332) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 846758103201513484) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509587) (lf 8926511132) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318323159184) (lf 1035953265466703900) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 8322416724) (lf 1728595) (lf 1728595)) (node (lf 16443580633) (lf 6789140490831622602772) (lf 16443580633) (lf 16443580633))) (node (node (lf 18143888236557) (lf 963872580610506759) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 8043591159733843034158) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029609626) (lf 1022435872199081998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 990906277566218266) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3211601) (lf 972891881338503248) (lf 581639)) (node (lf 15503581351) (lf 1026940570734198874) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 981883683269722164) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 999895880944042032) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 98961684070428) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 981896877275037772) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 7969786150348663422988) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 94566926385196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 7600869300864496861228) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 117656200806486) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208915598884980) (lf 855787293226024980) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14966841505) (lf 927853682350473292) (lf 14966841505) (lf 14966841505)) (node (lf 9224227823600260169882) (lf 7896125293534955274286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 138003474448404) (lf 1827031) (lf 1827031)) (node (lf 3326241) (lf 855787294031331360) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3391835) (lf 1044956072983199812) (lf 1187975)) (node (lf 15637749927) (lf 125353386279012) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8043708259921224646714) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 124809469460574) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 94566925828124) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 927853678659469340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 8486466157483194499150) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 7010429358823966933006) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 1026916381478387758) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 918828889500385324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917878962176150) (lf 125352782299236) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326211) (lf 8191291198819703324692) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 963883575726948357) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 8412679163596036030510) (lf 4228325409) (lf 4228325409)) (node (lf 1810649) (lf 1022408385213284378) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 990888686051000356) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 999902483181191216) (lf 548899)) (node (lf 88255274378863047984037892) (lf 117653516222469) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 7896044232040197341236) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 124809335013408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033385995) (lf 3178857) (lf 5033385995) (lf 5033385995)) (node (lf 11611234443) (lf 9060728956) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 981886980865081402) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1022439175163199568) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 119855693643804) (lf 1812127763) (lf 1812127763)) (node (lf 7583703087) (lf 8322187292) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 117656200593492) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564565) (lf 8191327224318187470862) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738707979) (lf 98964972896308) (lf 50031738707979) (lf 50031738707979)) (node (lf 104465551376534) (lf 981879285223211052) (lf 104465551376534) (lf 104465551376534)) (node (lf 12765696389844703002650) (lf 124809334849548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 1044956069896192022) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8191210153817619808312) (lf 1089541)) (node (lf 1368103) (lf 981902375437156438) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1026919677798547508) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 927837185984806940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827885064449117683724) (lf 927853681880711244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307430383788) (lf 846764700271378444) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 83417800140907063963435012) (lf 810742499852582956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 126451354222620) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 8486484176279750525014) (lf 5704933395) (lf 5704933395)) (node (lf 1908921) (lf 990882087907393556) (lf 1908921) (lf 1908921))) (node (node (lf 1279039888305635340) (lf 1026922978548154426) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957909018) (lf 810743598894448686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832845004) (lf 1022405086275698708) (lf 14832845004) (lf 14832845004)) (node (lf 3326231) (lf 6789140497428692369440) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3375445) (lf 999917877149286488) (lf 1630343)) (node (lf 3288670247) (lf 119855089664005) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 98964368916532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160193960214593576) (lf 1022424879901212728) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 98963563118620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1035940072803582028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 855787292689154060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 94566926499884) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363716796102272647188) (lf 810742499382820908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721043) (lf 1026940570130219098) (lf 52232775721043) (lf 52232775721043)) (node (lf 69826975227999) (lf 972880883537870868) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12819062927) (lf 981896877879017548) (lf 12819062927) (lf 12819062927)) (node (lf 12685050028) (lf 7896134300734210031662) (lf 12685050028) (lf 12685050028)) (node (lf 14967070927) (lf 1022405086409916438) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 120958896832544) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3539291) (lf 990910679236673616) (lf 1187973)) (node (lf 12416589993) (lf 126452763590758) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 927843786141843514) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 124809335259198) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 95666571690012) (lf 5436088337) (lf 5436088337)) (node (lf 131403519221927) (lf 112157702848540) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 981897975981359182) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 846759202847375374) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 95665833492485) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 7896134299634698403884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8456732784) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 981897977390645326) (lf 1319065) (lf 1319065)) (node (lf 175926021652528) (lf 963865986225324078) (lf 175926021652528) (lf 175926021652528)) (node (lf 1810593) (lf 1022425977399590938) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 8191210142822503530532) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 990896383437815856) (lf 1335429)) (node (lf 99517413499043) (lf 125351037140997) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 837768495193604148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 1022408385884373028) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 918828887084204060) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1026922977944174650) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 1044959922616074328) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 126450682527751) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 1035945568885194780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 119855089664084) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007221) (lf 990876590349172756) (lf 2007221) (lf 2007221))) (node (node (lf 14698111123) (lf 98965107228724) (lf 14698111123) (lf 14698111123)) (node (lf 1405154423310975000) (lf 1026915281496997932) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610379350219) (lf 1022399588314824718) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 6789140494130157486106) (lf 3326223) (lf 3326223)))) (node (node (node (lf 565253) (lf 3342663) (lf 972881985733853246) (lf 565253)) (node (lf 10847144907794660253702) (lf 1035945570965700694) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821735768226848774) (lf 8043744285419708792884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999238) (lf 1022418282294476848) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 1026916379263352860) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 112157702914124) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 7231862344203410636812) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190675) (lf 94563637493765) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 8456634396) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 7674638249566820237332) (lf 1024123) (lf 1024123))) (node (node (lf 10805797007) (lf 102263641997370) (lf 10805797007) (lf 10805797007)) (node (lf 105016045559963) (lf 7896044228741662457902) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451407) (lf 1022418280415428628) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 7010555469509138186272) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3490135) (lf 7674737355146901635140) (lf 598021)) (node (lf 3825541157) (lf 119855693938778) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 7896125300132025040954) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 124809335210040) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 927843783054671900) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 112158642765900) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 1044938477039058956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 918829990421299246) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 8043618180232095678508) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 1035947769519194202) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093884496544902398014) (lf 7674701299961603538964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841495) (lf 112158508154885) (lf 14966841495) (lf 14966841495)) (node (lf 8523341871) (lf 927837189072076846) (lf 8523341871) (lf 8523341871)) (node (lf 14967087265) (lf 1022425977131155478) (lf 14967087265) (lf 14967087265)) (node (lf 3227943) (lf 990899680899006496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3342687) (lf 999920078051590232) (lf 1253521)) (node (lf 3154485291) (lf 126452293746693) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1026922976333430842) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 112155286536197) (lf 11879456911) (lf 11879456911)) (node (lf 131404458746023) (lf 963883575726948380) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609573945487) (lf 1026933973060452430) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007219) (lf 846764700405596174) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 95666438127662) (lf 14563877015) (lf 14563877015)) (node (lf 12416606359) (lf 927836089694666796) (lf 12416606359) (lf 12416606359)) (node (lf 12691760790363645214744) (lf 1022401787203895308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 846766899965755414) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 1035941172919189582) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 981880384734838830) (lf 1597507) (lf 1597507)) (node (lf 1712289) (lf 138003474497562) (lf 1712289) (lf 1712289)) (node (lf 3473717) (lf 936852087726800934) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 8191183127821809025072) (lf 155655)) (node (lf 11476983971) (lf 113258624155726) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1035923580129165358) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1022418281220735008) (lf 1892579) (lf 1892579))) (node (node (lf 1646761) (lf 3457381) (lf 1646761) (lf 1646761)) (node (lf 3154468875) (lf 9060712560) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 8043744288718243676218) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 1022431477910601798) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 5637373957) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 113258019799068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 113258020077646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 120958896685070) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 98961684070405) (lf 14563942553) (lf 14563942553)) (node (lf 12819259543) (lf 8412679162496524402732) (lf 12819259543) (lf 12819259543)) (node (lf 14564384921) (lf 1022418279878557708) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 990893083158052886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3473729) (lf 8191291214212866113584) (lf 1204363)) (node (lf 125906229469349) (lf 8926396500) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 7896134304032744914996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8707908163813707907236) (lf 1022425978070679588) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 1035922479140667420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 102262903799866) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 7674485122781442850828) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 8321728519) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 119854284357660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432137) (lf 126451354222676) (lf 14027432137) (lf 14027432137)) (node (lf 2007273) (lf 7969714097152671875092) (lf 2007273) (lf 2007273))) (node (node (lf 120409073868939) (lf 102263507550266) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 94566456721452) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1022413881966198798) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 855787293628678170) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3457359) (lf 972886383780364358) (lf 122887)) (node (lf 11745419427) (lf 117656804884566) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 963869284760207412) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1022435874480783408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 837768490630152220) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 963882478765523020) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 6789194529629104635916) (lf 8523735119) (lf 8523735119))) (node (node (lf 98966248267908) (lf 1026915282100977708) (lf 98966248267908) (lf 98966248267908)) (node (lf 1466515) (lf 8412499018511429255212) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623812) (lf 1035945570361720918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 7010591491709087449108) (lf 2056379) (lf 2056379))) (node (node (lf 14966595735) (lf 102263507894330) (lf 14966595735) (lf 14966595735)) (node (lf 9224227824150620029082) (lf 837765196524503086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070927) (lf 1022431474555158548) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 7969822190140798730272) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3293529) (lf 8560226106682844512324) (lf 598041)) (node (lf 11342766245) (lf 125353251962980) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 918836587021303866) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 124809066807384) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 9060712453) (lf 2214731791) (lf 2214731791)) (node (lf 91276186993368266130636814) (lf 102262098051100) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232238784527) (lf 113258154065998) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 1044956069225103372) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 963865983540641799) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 837764097147093036) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1035953267077333092) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 990899680093700116) (lf 3195139) (lf 3195139))) (node (node (lf 999903581619568782) (lf 112159246762060) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12819325103) (lf 95665833803822) (lf 12819325103) (lf 12819325103)) (node (lf 14966988961) (lf 1044959918186889238) (lf 14966988961) (lf 14966988961)) (node (lf 3391789) (lf 7010555471708161441828) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 936852088397889584) (lf 548875)) (node (lf 55528894308389) (lf 113258624172110) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 95665968349230) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022425977802244128) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3408231) (lf 1812045835) (lf 1812045835)) (node (lf 11745468587) (lf 8456732677) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 963872583160873018) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1044959921408114758) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 117653515763719) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 125351037141020) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092016033906830) (lf 1035945568885194836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 8191237152325639897102) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437539397643) (lf 1026919680013271092) (lf 32437539397643) (lf 32437539397643)) (node (lf 104465954128022) (lf 8412697176895033917484) (lf 104465954128022) (lf 104465954128022)) (node (lf 1794139) (lf 1022425976460066828) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 999902481436360726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3195205) (lf 936852088934760504) (lf 1597587)) (node (lf 8412526037914533249156) (lf 8926511188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 927840487741177908) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421184014633310388236) (lf 810743593928343580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 8043708269816829296716) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 990873291277369356) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801122323) (lf 8455946247) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 125351842578460) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 8456634452) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 846766899831537684) (lf 16443580601) (lf 16443580601))) (node (node (lf 15944730714125) (lf 963872583899070522) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8412526041208705155118) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 124809334865934) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 990910675612794906) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3244369) (lf 120960239239248) (lf 1171591)) (node (lf 8486285992611741450374) (lf 1035947767908483077) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1026919679543509044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1022439173015715888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304812884109) (lf 963869282075574300) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 981896877409255500) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 990888684440387596) (lf 16040911023) (lf 16040911023))) (node (node (lf 1252047977019793414) (lf 94565516541959) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 31339638464533) (lf 8043591158634331406380) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 117656200904790) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915598884972) (lf 882808890990297108) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403111055) (lf 112155823800325) (lf 10403111055) (lf 10403111055)) (node (lf 103916399665325) (lf 918829989817319470) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 1022439171136667668) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 882808891795603488) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3440987) (lf 990910678565584966) (lf 1253511)) (node (lf 11879653541) (lf 125353252077668) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8412643141396086767674) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 127558584074344) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 94567060045852) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510351) (lf 112155823800348) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 963883577471844430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 7231790287708884205582) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1035923578652311557) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 918828890305691692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 126452159610982) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 990910675210141716) (lf 3416479) (lf 3416479))) (node (node (lf 2214830105) (lf 963883578881130574) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 8486466139891008454702) (lf 4228259873) (lf 4228259873)) (node (lf 14832836769) (lf 1022413882771505178) (lf 14832836769) (lf 14832836769)) (node (lf 3522861) (lf 990893084097576996) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 1044938479454978096) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 117656670355540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 8486340042399976734772) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678058756990325784612) (lf 138003474546720) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 783720896249823260) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 981886981670387770) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 119855827861532) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 8456405020) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 1026940568519524436) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 999920073085534222) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368996933625331722) (lf 98964368424965) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515577) (lf 8486529189186280128556) (lf 1515577) (lf 1515577)) (node (lf 12765696389844702937114) (lf 1022439170599796748) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3162439) (lf 990899682509619256) (lf 106501)) (node (lf 10846892702916925472774) (lf 981902375571374166) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 1035926877187506228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 95663149137948) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 981896874993287244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 837764097616855084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 126452159528988) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 1777849) (lf 846773496901402644) (lf 1777849) (lf 1777849))) (node (node (lf 1279038238836817932) (lf 102262098051077) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957843482) (lf 7527109347266800336942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 1022407285298987028) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 846768000148488224) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139271) (lf 3424597) (lf 122060556173406) (lf 139271)) (node (lf 3825541159) (lf 119855693922394) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 98964503134260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 1022425979412856888) (lf 15638257893) (lf 15638257893))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488486540) (lf 98964368424988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 1035940072937799756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 972880883000999948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253527) (lf 810743599364210734) (lf 1253527) (lf 1253527)) (node (lf 11363716797751741415444) (lf 7600896322462261133356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232775721031) (lf 1026940570264436826) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975096895) (lf 120958896734228) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14966546575) (lf 1026932874152804428) (lf 14966546575) (lf 14966546575)) (node (lf 1564735) (lf 8043708253324154880046) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 1022407285433204758) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 999902482107449376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3244383) (lf 8191327260602071187536) (lf 1253509)) (node (lf 15637815465) (lf 126452159528965) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 927843786276061242) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 138003474792510) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 102258473926661) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155279) (lf 112158508154908) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945543) (lf 981897976786665550) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 990874390923231246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 95666438111278) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 8043708252224643252268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1022395190134030348) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 846764700942467094) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 981897977524863054) (lf 1319057) (lf 1319057)) (node (lf 175926021652512) (lf 8486484154289517969454) (lf 175926021652512) (lf 175926021652512)) (node (lf 1777873) (lf 1022431474957811738) (lf 1777873) (lf 1777873)) (node (lf 3211569) (lf 990899681167441956) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8191210149419573297200) (lf 1597573)) (node (lf 125905692565667) (lf 125353251864660) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 918833285667848244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644005) (lf 1022413883442593828) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 94563637493788) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 1026922978078392378) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 124809469722718) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 7516422149) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 117655261069340) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448525) (lf 119855223881812) (lf 14027448525) (lf 14027448525)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 918836587491065914) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 1035922479812231212) (lf 1515701) (lf 1515701)) (node (lf 121510733439179) (lf 1022401787338113038) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 846773497304055834) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3375437) (lf 120959031279678) (lf 1155205)) (node (lf 11342766243) (lf 1035945571099918422) (lf 11342766243) (lf 11342766243)) (node (lf 113812943986883) (lf 8412679166894570913844) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071984270166999206) (lf 124807187660848) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 1035923578652311580) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 112158508220492) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 7305649320498383061004) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 94566926155820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 8456732700) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1026938370301657174) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 7969786154746709934100) (lf 1040507) (lf 1040507))) (node (node (lf 12819112091) (lf 102262903357445) (lf 12819112091) (lf 12819112091)) (node (lf 103916399648923) (lf 8043618181331607306286) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418639) (lf 124807187431444) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 7674638256163890004000) (lf 3440925) (lf 3440925)))) (node (node (node (lf 204817) (lf 3178841) (lf 8191246189211708604484) (lf 204817)) (node (lf 7046766629) (lf 119855223881735) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 8043699252721969889338) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 1022439173552586808) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 34637904994343) (lf 102260219002908) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784587) (lf 963883575726997582) (lf 52232238784587) (lf 52232238784587)) (node (lf 13577312605488510795824) (lf 990896381021896716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 927837189676056622) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 8412553061706957799468) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 119855089844314) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 7969849205141493235732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841487) (lf 112159112527948) (lf 14966841487) (lf 14966841487)) (node (lf 69823216705583) (lf 927837189206294574) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967054545) (lf 1022431474689376278) (lf 14967054545) (lf 14967054545)) (node (lf 3260711) (lf 990900780410650656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3514795) (lf 1044956074325377112) (lf 1384593)) (node (lf 3020251171) (lf 126452763705446) (lf 3020251171) (lf 3020251171)) (node (lf 15638077641) (lf 1035930175722389562) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 1022435875822960708) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 112159246352412) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 981897974504865820) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 1026933973194670158) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056419) (lf 7674566188674247294990) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 95665967710215) (lf 10805780629) (lf 10805780629)) (node (lf 12819308711) (lf 981879282807242796) (lf 12819308711) (lf 12819308711)) (node (lf 1549287205854838808) (lf 1022405085738827788) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227913) (lf 990882088041611286) (lf 3227913) (lf 3227913))) (node (node (lf 3422855203) (lf 1035941173053407310) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 8486529190285791756334) (lf 4765294659) (lf 4765294659)) (node (lf 999920078052524192) (lf 1044959918455324698) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3506485) (lf 999920074696146982) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p34683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ce45e87c8a3ab47cc8ea8d38a3e716ec2df8cf6a3e321348f7c8c30f1147b60ee8390a3d705841c851e9820e02228f3c05100a60e428f2c40f0a8d478e035821523c31f443be51df8b021e06035878110c9476e8ed877ea3bb218c8edc8bd109d4766027830a8fa722f43e94a7194de29c4044508fa11e0fd20c4c189011121ce39185bb0a6e1654439887f102a23741db86710ec1475e38085850ad947562de8cf0a3a70a041db51d182d205dc2b150d9a1261c4486c51cf8a72102422751cd84b6084a8e5c6ab0e9d472640b882b10e9471e14082890425216e45f885aa1af1d0c0c890d6a38b20ac40b4893915e224a8e1c31105d5234e469880d0eb71cfc3ad86ef07654636288918ca383432c46251bf8dba46f61868302a28f1a848a347738c061dca8ddc7210d821d628dcc4350c61458e86d9162a36f191c36e51b586220fe28d9c49509a146c623d8088a1131d1c84383cb21120d241a591748f6f23043db51af8f9646b63c0806aa10f1d1c34a829d053e421a402c8bd1009202643d8808a357055c04447798ef21d628d4c1ad0561469e35d8758913f227c33c51738e8e1c241a4834b22e616c2463c53f00651dbe3b788c6a25f144c36f486d868644f23bcc74111a6235c3bc876f118a21b489786690e9d45a614c9168a34b06348cb51a381be142a435c8d510d5458e3a085970b2a19bc8b150c38e8e069c25290c323451d7e39f875ea3471d1c14f81a7079546862269082a33f1b1c3af519d8e7a1aac188874f07f2466e46388c91045436e39e88d311ae1de43b788c510da436a84fc747213d466614f819f22bf0f948af51978e8e0d0c1f283c6a32b05840f24329a2461fc2192c32900fe0c928c9c747034645728c8c1610729463e3548748a31b0c3436f518b82c215c28c4c4a1093a00ca3a4c73f0e9244ec8c3c73f0e421b043ad46358c0618d28c2c6070d9a113432151838d521d4e3888752a30309b41338624a2ff181c305824e913b1de444e86788eeb1dd44395169868606343a39168a2fb1aa48bdc5bd0e7e45e43a488c50ef221ac46990baa2f316f424786c70e7e1b8c3738759218e164a8bbc8c910d945d62529173894600ca8b8c29322631d1c1a19130892f126c24b8032a2df1d64863d0c710d945b605582d4a2d70c5c36e516987ce0f328b3c6470c65459644888d8a2c71bb43ac51618c12182c019515f8e8e0d0c1e6515d8a72174c2d8515b8e4616fc3ac5159919a21064578840a2af1a842898487016612da8aac6dd22a7231c46488a88ecb1d943c980cea2a34234453514f8d421fd436e87f111aa229a8a6c6b321f1452e35d91498e7e1d6a8a3c3170dbd45163578696a287037c8a0c29907ce0c1a89fc6050d6243e289ec161071d44ee89188d2a2731c242b94891917e224289bc28505d11fd613e831305d11dce21a86348ee3180c35b86890eb6234c46c88db0ef21dc43b988a711221fd431a82e905da10c433580c90a0e44d628886dea267040c195513187ca0f12897c7410b261b9c3a6512d8a5e1582895c5390ba605842b947598e7e1d6241fc86b11aa20fa894c5ef03d1449e142831505d14496435912391aa2312890c8af0fe9447e3fa88af11b5447603588070f0322943c0511b868e1c2c091838ea233100422843778086099c101822e86db0db437e8376817f00fc16180bea22f1e8488ac8c30f8d444e29c85aaa223047408d870a80b7018402d808f0169443e19e83c4a21b0cec1c7510b80821c740a351098c0e18ec34b5107840608b2882c71d06e1440e02a8407092a113a880c053051e0a4412750ff8d5e198a87ece0f08ba384287dc46f08e2134287cc74705261a5a87bc6cd21eb125434b50f3807e0b3426580c2a1e3014c1358088827f046409f50ef801a000412e8212a1db04640c0813ea1d71d1487080c121d30a3c35984990d2d15a62b4870aa1cf015423a8088a1cb0b0c19650e3a1c2030435982d2a1c300fc05f47d191861f4286fc00f000a000403584370ef620de46088368a4f149c04447518ef223143a850dd8e7a203440a87790eea231443990db8b2a165c37390d98cd21d4286bc3b90dea166286ac47f0111199e3338751118a1de440688b5076619d437b46678cce19ac37b83b3117222fc40850d3822e0512857c7450b8e42ba868c6d10a1d433e2c4856aa19b06740d08032a197235440650c9839e0e52863c76f11ad43160b081eaa1871c242d85085a10a16c2860c4470065428e35690a2a13b180438b86a7213942fe0b0856c8c47181431150bd8f5e22f43cb50bb8e7e1b1c24787590dda164a85cc1331e5d20a646f83f90eef1ddc41450b786861c2a85ac74f0cd60eca859c423006542c63a285390ba242be24f85a8a15b1c4c355874aa1571d1c1a183c4a14b1cfc855480f8e7e42943bc88c52132203c3b788d721571d743af86e30cca1d2a84cc3b50dd24262854c8d7214f232440750a58e7e203446983b50dde1d72851c0b30565428619883b2a13f0d0c14c83c4a13b084430c509b8832410a84cc3b70cd61d2a84bc73f10d621b43bc876f118a235c3a486650eb142563c988c11095424e3a085310b254246200846f0e3610aa847c821211b2354469508b8eea2372844c5af0e120f2a843c5af210b14fc2a08032a107181c367824d0c8533ee35c86bd19f5) (ReplayFast.packedGroup 6 0x47328e9d1250e9547363a591c1076d472e2d985a8a38f09dc33151b9891e164a8a7c5c50a7216a288ac4190c25141e3448506a1d7100422950e58ec61db2871c48b21251dc639f8770a1b31cf490350d7869a484a333c73d0ccd42d639e90b4a177181491c50a18916435a439c74310e5426639e90d8a10b0c4c8a748d58e8a4212464c03f21d5230e01f90e291831cf484c48bf8e4a46e245ec5bd21752126301884891771d1c90b48b58e864282457c049222922b6301920885e3014c17848a584ea47a2451c73f2455228601d91c6913f1d0c8e9489b80764732446c73d23951fd635f87f49107040c87243b78e860eda309c6010c2504d601c81348c63180c31842158076085210bc03b042d084e01d8212883b00f420e441b807a106a20fc03d083d02e601b80b8816b00dc05a40b7806e02da0a6c049029905460248150829f01240a7414b8092052a09cc0390271033602380cc819f011c06740d3808e034a068c04701a108e602582388477012c11d4237809608da09dc0390275108601e8420843300ec10c423d809608f209bc039026d10e602684388877013421d4437809a10da21ec04d08791d7639f875c8c67180c31947e791921f9a43fc8c911051e1646a878490a323544464769914a1da2419c8a510651f7e45287de8fab22943ea478d914a1e323ccc8a50f3120ee45288509063229441d482b917a20c23eec8bd0fb91ebe45e87ae8f4722f43d14801905620023f7c82b0fdd1f0e41587c290bb21fc42e485990fe2162421c87f10851f0643f87c0913322bc44f4885915e22b23fdc8bf0ff5215e45f885690fb22fc442481f903e21f241ac81f106921ee40f889a90d3207c4344853903e214a41ec81f10790a3643d828c905f21ec44c47f990f61fe23f0c87b0fc11f5e43d87d68ecf230c3b347e3918620ba3dcc8c30f711d8e46087628fb323043ec46f791761bda3c2c8b50ded19e645186788f07228433c428d8fc60a32035c78500d51df63c1806a8ef71df4035476d8ef601aa00bc76d002d1da63b480168ed71dac00b47678ece005a8b3c6b90c06459a8cfc73f233d0ece3a183b2876b1d0c1da43b98e860ee23a7c73d0e9d1d8639f87608b2f1d042cb459b8e82166a2c9c7410b2516563a085948b331d042cc46158c02185230bc6010c2d18663008618a39f01548e740bf820602fa8c0c6052301446602a9118a2871b448a1515b8d8e456a8aec74522b9444e3a29112a21f1d1c887510784ce441a876c04121d904fe020813ea1e70414879424f80a6093a229c05508a5115e02a845688a30154228444f80aa113a22ac05508a908b6021822c8b5b1d142d645ab8e8a16aa1e6c747079916c63a285b08b531d142d445af8e8a16ba062c03f0189030601f80c08413182c104440d8c1210320a2c04102890506020814081c3013c07046438c0e190a869c04121a5030e01f80c2818f00fc06341438082050a0a3c041028d189630286248c53181431446418c0e190231fc6070c7d18f6303863c8457010c1154233808608ca117c043045d08c60218230885301142144427808a109a216c045085910ae022842a885f011421743c58e8e0f121e3c747078d0f263a383c887971d1c1e550ad8e7a42b2313c6050c4d18ae302862aa4771cf491d4025808600928bfc05322fd424602290908ec71d8c00b40a381461a5a923d247062a0c5c5a4524798160c445d1524588a61824204870aa3db1c2c09491eca4871a3c14f829d0e16490629d853d006547b634791ec90c305c401e8860a3db1a340549160a11747b41c648498d8218ca279c73f0d8e13cc3b0908b109148fe3538211055948f61a183e5232148ee3a0873f1ac5480690080550ae148e6305868f045e0b5285fc7210e46351a835c5cd217d3dae1d18f6a9ff342047fc860f20d548de36486c1180d48062b8856d081211427b6c58b24013ace0d581b11d653dae1d08088804b01c4012822e9de33db477884e51ed5488e1d18157071d205e40b882b24451d4639e8750a46b0a14919c3df0d92448e39e9122a4631c3c351874b8e7a1d2a3f5c8af0fd548be2479092a45b06bc6f44e239b7e388c1a78e528e9b1cf43a650a1850a428215bc2b70d2d48ae29b85bb0b29448e3a588d3a246234a423c8af108d3e661ee83db12b13ad62dd87589d63203475a81af1f3120360d581b11d611d463a8880ca4532344913c77707e921862a28860a44b08d4181522391be461a443c887115e1ff23f4c885117e1fa290dc71d24354836188920ca4434484409521f87a20b6290dc04100860cec90d521d87ca0e323f8c8d50fe1486e1cf8372a433094c71d51ffa3fe01aa90bc2ef05ee0f3290ac29907c60c2a909c041008604cc1ea8f2ea42317342b6520fa1962082906c27d05d1482e45788868ecb011c3b252098d8218c23bfc8bd0efe01aa3e6c85303e6207c3e651db8a36476c03551e180d6478410952078e1e1a8c3008373041618543a59205910a22fc46542f185e2093a901c85f0f5723043d552018b1a02228f4c18523d122de46488b70ded47ce0f991f30f5d2186900813710c21e8646187a0a40311942c051ffa3de1df288ac11102991e2688a8788a3fb0f6c1ec8c0ea3f701440298394a3f31c5c45cc8bf11721bda8fbc5810f2e218e45e8862a3eb1f143c9c8c10f25)) (q (ReplayFast.packedGroup 6 0x2b0c34e927f156a464c9d5926d23764f2e9e58abea7a7191436d53cb8c0e42da8c9c8f311ea1d1c2db85bf0b7a2ae455d85392326068c34684a522e61c2a93fc6fb27a64f542db8ac30d3a4eac3a588cd11264f2c55d85bb22f62ae455a93d927b649fc55f53db909208d491e53cb95861aec9d5869d0df61d2c462908d22920f5c37e93cb27ae2ae29ecc645258e2afc323871b15794f2e8ad93cb15694f5e8c981a30d2a0f329eacac30d3a1aec9d592790df64f4e3918ab927a3161483550f78c0e43da9e7d1c511be45229e6c5c522254f2e0d1931ea793233491853c78c8e1ae48b553c58b8a472a8c5c5d723154f0e3c580b4a783452433883b2a77f0c5c156516b8d4245aa9dec89d0fc94eee93e8427080215aa9dcc6130962210c44453b788f610ba9d5d3ab15854ed635d83db26554ece32b873aa76310d48ad85bf11b6211c277520fa41e0fd2458c84311614ebe18b83f4a75b0a041d953ab8e222ada54bc281152d4ea6322830d0db946ce28f91b2a74f08a435882d290ff21fc45453a5a11a45229d1c6af09a2136431181050cc2197c04453a18c8e184a9cfc69d0e9d4e761cf910ca54b1ac4952539b8242048c9cc5351a6a2109a9ccc72d0e150556016802702aa4c2a9cbc453089e440c9745395824604843855393892a1b4495b5391886e20f43ce538f8d9e0c0a9c6d37f0ed94e2e2a2811102714e2633d868909a9136e26d868109a5130e26784c30d2d1f3607a87cd0a314dae22d83ff026e4dac20d538782fe05029c2c62f04714e0e3588624a70303d43e481f2827703b401b816d02761e943c691ad000a02da87ac42b084e1abc87a537f8f56052a9bec03701e21db29bdc1b1026d4de61b18142a6ef1c7c3155375907a1ed2286c54507fe106a283c5070a191fe63be87f906394dce025803b03f6478c11c87d90f9e1db43278214a6e3106c41a8790a5bf020c96f536f8296004411b536d8cf61a2426b52b78d664ada9b5c8350f51478e01d864b0c8e478a9b4c0910ec94d9e08b8140a6cb4be40a0871d2221455634e9154a6c711843bf53618d3a4a9a9afc33b071944e60b0913923214d76367824d0c7d132e1fd86dd110a209a25fc4bf09961a5a9adc25d007601240b491aca6b305c408893578ab605329aac9eb0b7a286a9a9c4fb01c14d4628f844ea69f0494385534d86761c2a1b5c273005a44441b5934b8c3e08ba3c7c06700c601a410987d70f4e1e3c9a4c135001602d29a3c11902810df61be870aa68b18842155343898a109a9a0c09901814cfe09b879f267b1eac457533b8f3e1f6411d53398f56053299bc08d019e02dc99ad1ef0f294bae09a92eb02994cce1a38032a6634c4c3cb475ba11a432c3ad532f90462084853908d0eb54cb63838390a6571d0c99488991026236c3ad53298dd61bcc993d149264b42a41d9532381364c8608280c0a63f127c2ea85b0a1834904985856b02ba430298ec26f045d45568aa874aa63709c411651b1808a46c298cc5390ad94c5e37783b29f7f03a40738fbea62b02440674efb81ea03ac77d502188d2118c81053138f5e052a799c039007a00ec799531188d23a5a987c1fb047519563be882f0ca94c360998f36a61749042b652678e26499a984c721230e459445653078e1215b2982c28505d543ae23790eaa6070a4434b530183f6084a160c2c104594bfe2eb850aa5fb188c92b90eaa5f7011401f84d4a16f1d1c85b52f98306051a97bd13b0e9d4bd61a192dca5e744ec3a652f18202031a977c40f0aea1542976c6cd0496190a975c7a10f594ba63668696851b0a343b552e782660d4a972c7250ee54b8e3889238a5c31a9495952df80fa0caa96ec3e305320f3296dc48b09714b66099854ea5af480c2be52d590d61ef2969d24307894b461268394a59f1aa43a752c1873e4b02966c20b06ad4b2e03e8140a593082c30a52c78d9a113431e52c584221c5c30a52c38d921d7a960c33b22094afe388874ca57b0cec1cf836ea5770a3c18352b98e3e1c2a95bc28f0d2d2db63548b6ca56b14c42ca52b388321862958c22906e9492e38f924aa55f1d2c89d875ca55b147c955c49525031b3494052a9812e00ca602c6c9180921ce0c88872a54f1c4c3a551638d560ab284bc713212e458a952c2290c492db63558b6ca1b7436c3ae52a38c8a18fa950c7130e994a7e3c288c4a53b1dfc3cb529b8d2a0b5a94cc08108514a5e2248032a52b0b2c34b529384524a46358862aa51f19a43a5528d8da21a5a945c52f0a8d4a2619e870aa50f181438552858526443a941c09b21c149ce2989272a39712648e55281889a141293fc6cd0df6113431e872d0ad549f62028426a4f7425c2c986690cde49e63a5913b0eb149de38c88b8a4e71c4484c90970b26235c9395275a11a164c939c66f0eb149c632284310c7949be09981b2a4db44ec3a5526b8d9e18f2934c2050455499e099854f24cb1d2c42c88cea4c7100422752618e96497e8e083b4a4bb04cc7ac525ba2ee164a92cc41b106a01aa92bc6af084a188a92ac77d0fc208da929c1810285494614c83c4a49f0cc41da524d8cf6188a88ac6a52229492e114836ea493235c8bb90e2a4731aac3a55099a2ee1dbc84c522b829a485e3d5876ca427147c24a8504a413184c2a388591111481e354874aa3d344943a651cd850a) (ReplayFast.packedGroup 6 0x540626680c08c430e7c31054f9a7164dfc3cf46219c7e39041b58f37068e0944016822f0c3e1884385900b0a7a52ec7c0806900ca043c01786570e72197c80884530a8a40342ad92d6a977094471f8e41297640041c18ffb04b2094c80b94f31fc952eea7c8e3f1c82095c12e82651ff63f94a5d9016a9ff040406054fd83563eeaa5dd4bb272953ee3989394a9f338fc720871d272953de25384af29eb030476454f3824600b49ca8359269553c62a28427201553be19d92b8a9db10042378426a9d703c425780b6a9d3023c05b54e788ba10da8f9c16723e6053299bc4e7266d539604680e5019d077e07381df1e05538e04b80f90181538626e84fb201a0ffca6fc55f086d0de61bc870aa9bb0f9ca3440678f3a1e4c42987c50a32019c0f954db8132230aa5ac11929694d8e0269362a9b3006c0118088804300640108088a217442c0a04365a22205021acc36506b21c2aa6bc45d09c614629a4d1ef269153560a1910ba2164442a69c4cd084d496602683ff24b153462928f6c813b1b3431f409b8136027434b54cf89ce033a9a2c47b2689533617280cca997139406754c98056109aa48c039292110e61ff862f0871531e07c90e0a98b00fc0808088a9870f6445a54c187b60a043ad54bf880a10b227fc4ff0a061a5a286c459010220b428684a7018152f6089834f02690ad615380b885570aac33582b4a977187c1bb54b9806208baa5bc02b01c152d60c181408a03140422754b384a607ec10b42ef81420bbc070511783e6445c09b50d582164352a58c2f3049e00a407054af807a11948d6534388ee4d0aa56c091019952ae1b3942a901b203475654a985a60b6408180c0a94f156c6f354a5813e4582a51c04f00da0c2c19554a181ce36aaa4fc6d91c2152761cf940ea84b1514a12549ba6ce3752a4ccdb502e2384aa4bc1650222052aa4ac7070392070c1ca547d910a21c290cd47d1d0a118c74b4e1d9c3a4864716549382ea05b46e45491a35a1e9409b548f81da523604780b49ca7394c1f88e3ea9171814305931ca9130dc41c7936782f24d9aa43d1ad100e0e72111c0830446051aa42c15b22c1520e26480c0a903181430494709c3b097c12c8e1ca8ff00f401d8e24a8fb11ac2338e7ca3c307ec8f0547b9b7e06ac6f8547983024d1aa3bc6050c1210b2a3ac0ed01ea36429a4c7a1269151ce0138140a8e31334216546f81fa0bdc195546d9b1206c46df546b804201b406054598e0a15ac342868d0a0a36d47088e0f1c2650d4a2c8e1886c70d8ca074da58096011c6d25469812e0382a33c3e9061550c636c9430a8cb519472882551c75519613182591c5d518e8d687cb03e551863d8814ca8bf38340d58df2a8bb06ac0898860a8b73a4c36c8e4aa8b3138c2ab8cdea8af37042a28e70a8ab06fc0dd838ea8a705fc0a3545182320512a27c1ad01da023c05a87898f1207caa26c4772865503e302860b281d512e72c8e55095e361aa24c0270181511e27d8450a88b183c7064e4f87e2393aa21c377265951060b3814ca87f20cc3d8543d809a01246ee543b8e0a181c304856f0ada13dc228543981b2142aa1bc6050c1609cc11752098d4a106490454359c1a151470954338c0a1824215543185c21fe2a17c39707e923ce47988f5011150b626284770851479e38391e6a8170104a054e619c5a37441a78e60a85706040a354258c0a181ca128b12a8530d3c715542786620ecaa12cb110c8e2c3aa11c6050c0e349469786471a55508646b90a70769507e302860700e601c4331481787be205c45a541d9b2a06c46e5541ba8121ceaa0cc6050c12505e23c842aa82b385472e83f11c95504e3ec876ca82306840ce9160a81f09c4117540d9c0e38041a78db49bcb3a3474d855b1bc9502e08c809922c150263028607280f02140418662a80b21d48e283b4a54b1c7c95252d7a5ae05323c0c7810af5500e33d8683060d50063588622a7ff100421553fd893e142a9fdc2e51ff52ebe389870f175d0f161a4829d07894fe631582730c454fde35784230c554fd635982d8a7e7040c08584d4a7e31cac38553ef80a2013c0f553ed83464f9e8b993e6a7d7068c9f4c4990b6616b29f3c1a3053e0f328b9c70922e50a7e34a829d053e23529f2c34327ad08ce1388232a327464c56053e38c0622fa8c9d19315894f868928598a7bf1d2c89291b8a7b322148b553738ede4d82943d23922a645aa93fc25f26e545ce2d884a522e5464e35d8ac30d3a464c93f8abb0b8e127c9ef93d90e124a1a9efc5c70e421c8c55f8ab927bb11342c293db8a7215aa9ecc49f0b8e2b0c9d5874b118a42348a483d7250e23cc47a93cb8a7e15040d183cd053a0a7c019526da4da4522943c1a30b6149fe56193ab0d3a1d2c93f86bb11e623d43a388cd118a224c435908d1d6a2ae4943852d0e12490c9e58abf0e42461c1eb92d3079a4f6c0c6819f0c8a191c2cc9241157a122c2c2873b15661abc312835d043e0f529e5c6bb158623148468eb515724a1c47a88f30a7a464c46685cb110a1a7422692c70c8a1b6c288928125da4622943d27f27962adc29886bb118a423475a8ab9119a224c465927f0e7e4eac3a386030e4222e419793db0c8e4a1c55e53d5889a15aa75ac7231d69464e561869d156a464c9ea917b15754f5656193ab0a722ae4936915aa327))) (q (q (ReplayFast.packedGroup 6 0x3e7c30fc127269d120602490f31f010bee03481531fca3cdc71f8e4105f64e6c7c042fb80b6043c0b2873920020d3c16d813480d33cdc71f8e4105f640842408ec9035e3e7c08f8127024a3e0430f8069005e38fc720854524b3402c215861d0e15120601380230202030424090110a8a402c88bc4cd2025120624092d6a04300bc71f8e411f7606ac0d88f9f1d92404c08f8127024a3e04034841b0c3d13d608284c92646230a20dc54529e2133480542fb9e6e009c17d817b1f02106c7dd81ab03623e7c7649013024e049427a90110a1a40842348465201e402c2629320a0430594419c0490072016ca7c450d81c603d49a084c9201d13d671f8e412731106e79b82fb02f63e040a98fe51c7e390420d8f9f024e049427a94d90a1a187e9cc90108a1b042480780e302ca012401c805b021e11a48d687a502720d3c39a900089eb3cdc0a982fb02f63e040b28fe500b6043c0c29001069e04e416dc7a710120e72168c2d10d060b6a20dc17b1f02059402d8027004606bc7649013298a040487080c10992541c0c381850542129c807900b20224004810834f27161e943ea88330426005420d417b8046047c7cf81ab035e3eec764817b29890bee040845908ea11fc240847b201a403c808900b02e201a47c0811f05f653f47cf4069890240440b88475201a1164087951100d10bee01c805b004e047c7cf81af1d92070c0608f03094e49620a9cf370072016c013802305f63e0408f8f9f09ea054c7dd817b222e187c28681af1d92404ca62810103860304264950708ea3c0c253900f2016403492cc0eb24b1187e0178e3f1c824d1430f900a8a1b3cdc17d8f81222e43cc0a98fbb02f613d402d810f004e008c00d850d2922402c071808921ce11fc806900f26d603c425394f4a22f38fc720816f29e64002879c02f009a012c8068ffb02be11d431c845282a700bca8482fb1f02008c00d92b921e6403c23f8153011143ce17d8f81023e3e7c79b911721e6404288bc0f5035605b40879116a5733cdc17d8f81023e3e7c0d5816d021e038c8799011222f151488b50f385f620b67c08e3f1c824e6a30fc5452736404227ac2fb1f0200bc22c94bb201a1434805846508c64044807817d0ace5364292844e85f73cdc02d810f004e00bc0b282fb201a11d4286900b0c3e11942319011201e4d4c7dd9515272e1ecc3f084f51e0613ec22880e10c5a18e416e823d1ff513d60b284652022043c231900f08ea4d4c7dd9515272e1ec43cc87ad00c6009c0168e3f1c824dec76490f3105a137427a84f9262a1a5c7cf82bb024e049411592b9045920b600d90e708ea00bc416537b811a4deaa8ac463201e018c0b280ff020a3c0c76481b1011a4dec3e3c7c703e54dee0d8806323de1e8405b841526f54d4e0c3810929b1187e17d900d1e6e0594024803900b6187ca8a9352a9f31db43d59396a6a70594024803900b6006c01790e7272e1ec49a991aca72f043c0a55353830e3eec23a80f501ce403c78184fb105b161c227461f85f64034286900b1e6e00b480894f90c3e08aca8b861b0c1a151423a8165009200e402d810f004e00bc71f8e412a32108441687e30f561dec9a982bb01824e5ca8dc55302994d4e76482d701e20394147900f26a63c0aa8cc027094e030476484af202617c4807551782ca012401c805b2a2b043c071938c8c3f53e430f860d1e6e0bec806850d201615140b280490072016c013801b069a0d04114938b06e21e9441991ad0842038c25390e70186061476480ed1f7553e6286900b1e6e0594087802d045e0d34a7c551381e2403a20fc165021e00b41ff85452a264e2c1a6822f0c1a107ca88882caa27043c3cf95118f564d5a17dc2fb2977116c286900a85f73cdc17d873320214d2e26490128f534dd421d450d805e4d1217dc02d005e54249ac87ad0f420594a1f938b0c1a0d34117406982ca012402d802708fe11ec807900b26fa1434764405b80b64004132901704ba3f9471f8e4106d6016c8008265202e09747f282571ff60944016802f1c7e390479b934520161ea4117934b0c1a5444127834700d24e6416e805b2002095c7fd94bb1f020194030810f1c7e3904093911b1f3e0bec7819331295901a602d9001005a0d1c132901729763e0403480270046006c0178e3f1c824044a1f900d0c4249042b4856ca87f15141ff9359287e107aa88c05b200209747f28265202e00b412887a90cae08ba96bc18729891ea602d83412209130e15d84c301811cbe3d488690af9016e0138023003600b40178e3f1c820d1c02d8fe504a6097c7fd901725ae18e431092410e5e1c2a96bc05b1fca097c80b834729763e040348065021e38fc720900d0e5e1ce488890111e6e156c96b93590a8a1eb480591ef00c200bc71f8e4108f610ac213861d094e44443858f37024e3e7c809950f899a3b24a86c1af29d1542e23d842aaa134d14805462188ea114a02dce411c7e0d1c310805b0e1600b412883590e3608ba02dc6fb023a049c79b8f9f00b61f1639b901080b70194a5d8f81021e052c3d687a1004e016c1a6938b026a402c0d58fbb2a0e404a02dc06529763e04087814b0f561f143d691ef00c20944013802d045608bc15086b10c46404c02d8fbb2a0706ac0f9405baa0e016ca815507835e540ea818ec8aa0b3b2480995038202) (ReplayFast.packedGroup 6 0x40847dd87cb1e06039c03481171f02059c024805b021e4d5c3d894af26f6402a9a5d0211f761f2c78180e7222e403c03481171f02059c024805b021e11c423e8477201a40448059357295e1ec23e5d117201e03fc3e58ec92696538a3e5c069022e3e048108fbb02ce04647cf80ed035a1f2c0f9538b8046006c0c1847d01111f2e9bd900b007a01a408b8f8120423eec0b3804900b61f243e5877f295e1164808818329b14dee88b900f26b300bc9a9d3432025445e8108fbb00d2045c7c0811d0236016c0878027005e496499f8ec926a600f4805911701f2143288bc06920423eec07a81171f02059c08c8f9f021e3c0c88b900d26624d3a88bd353007a402c017846f084e4d4c01e900b021e016c03481171f0240847dd802f0236047492c933f222e3b229a9c02f00d2046c08e925920423eec07a81171f02059c9b5534f8122532a92cc45908d6496480b533f806e03d40b39352a4b338fc720846324b14cf698a814d09ba154c22753218e624442810c5f520251e262868ec88c3b129ca7444c58f1202da034c15b00d1107e0ed8f0301ce05f60e38fba82f71514805901308de53b420d84c52a263b22034c069202e05ec808846d20423cdc02d810f005e3e04024817d083e402c2a29491267e154c2ac855b202a40342bec61d08e215f4807441f82fa3e04034901702f6404423690211e6e043c990841f1f764cfc236934f2642012499e534fa642012401c805b021e11dc80780f524554cf6809846d0072016c017841b1d9203b499cd1ad10ca15fa990c0490072016c087802f0aa615642ad9015201a11bc227861d09ba13dc3bf9491201e213ca7884a70a31107e013841f2a091436a809012883f107c0be8f8100d2405c0bd901120423cdc806846f08da016c087802f084253c4286900f10671314809450d809220ca210c72f026d107e0be8f81009201a480b817b202211b48108f3700b6043c013802f083e4d643d687ab0f4204dc80995011d924df48078477098a53c220fc46d0072016c087802f0102038c08080fb26c652447648f030f1653c404684a7016d05f67c0804900d2405c0bd901108da408479b803900b6043c0be900d0ab610847dd841f20161434071922a883f05ec8088069202e11b479b841f1fca183ca1f450d8a1a403c2f99012a1e7131c060450d80d2405c0bd90112042143479b4833a6724df2286c04908da016c01390132a023b2499e937c8843405c808846d004e06c4991850d1d92404c24180812a0105f67c08069202e05ec808846d20423cdc013817d010211c4237900f20161514a7b88330ab24054210857d81ea15f47dd442182f6404479b8545009201a480b846d204200e402d802d235a1dec3d287e3271610841a6860d0c1e08bc7f248338af64cf442f457d81d6072c781417d9f020124034901702f6404423690211e6e009c011801b005a05f42a9850d1f7615f4985450d8072016c01781ab03623e7c76490130a1a106c3c0457d82fa154c7c08069202e05ec808846d20423cdc0878027029a1ed4434857d0a8a402c8099507264105f67c0817d005e0124034901702f6404423690211e6e00e402d87b10f6a46b4434861d202a1564236857e8c3b113c27b8501201e03ac781417d9f0240849cb417ba04201a480b8f370072016c087861d1f7643cc80684730bee403c07a846b02fa05ec9a98f8082fb01a480b85f7201e11ac30e8fbb01ea43cc806847320423cdc01c805b005e4d3c22784dd10663e0408f817d1f3e536406c8f03008e4a7498a483381ea20ca9b5c05b021e4d4e024938ca69f03d42b38f810092518a879d0f30bee403a991c1b11d92404c96bc10529054ae63949394a1e718747dd90f302fa4ae47c050f39e6e00e40268069202e118402d90210c3a3eec07a877b0fc646b43d2810f004e00b487994d908f2402c1ff94f7083a183430792b91fca3e04117811f069a3e7c0d58134a573013402d8069202e11848108f37007203d4a7c50f3809a016c034901708c2408479b80390c3a3eec07a876d0f564d8c3e4808121e63e0445785d9a026157c2ec9014a1e718747dd90211e6e05ec0f9461da04201a480b8f370072016c30e900f2572403487992d720294c860e08f9ea5af07040e58f9f1e0603ac04884e526c61e5c06750f3a57240348798f8100d2405c30e900f08d6061c8108f370abe138c96b847920160ffc21b883d0f6a22ba96bc4e30abe012402d8023003653140448ec901c603ec9be90df1e061e4ca6552b9a1e63e040248069202e1874807846b030e408402d8023003611cca6280891d92038c07d937d1e061e4c04685e3299e4052879c1870046006c879900d08e607dc04450f380d2405c30e900f20423cdc17dc11f1f3e00e402d82fb03863c0c07593630f2e4c52810cf3702ca05c40b78f8120221204800461d88fa4d4a240ce3f1c8253ea17dc4e309ca40540ed8f0280d30bec79b802f00d21ccc80881538a8a402c809847b29a501a60a980690e6a3cdc7f2900106da0d3c56642fb8e4e3cdc71f8e4105f605949ca8f8085f73cdc0348ec905f6043c09b879f0f5638fc7209395272e3e0220bc4a708b2183420b842920150bee24080691e6e00e402d802f1c7e390417d901102e21514805901308f610ac213861d094e131480780f108d21dec8f780b7011e)) (q (ReplayFast.packedGroup 6 0x20b200ac0691f0204840918e3f1c82005422f846103bd005608d80691f02045c79b811f1f3e006c01380151ff6099c1369017026e06ac0d78fbb20263b2427a82fb201d04de0348f81022e3cdc00d80151ff609ac80082671fca0d3c08d811f1f3e016c16d94bc81a701a47c081171e6e047c7cf81af267a3b2200ac0151e06013408d80691f02045c79b8039023e3e7c02d81c31f7606ac80994631f76006c03f802701ea03b409b900e802b01a47c0811f1f3e02440ee80e71f76071c0e29015201213b4172821901a600549c841dd80d23e0408f8f9f0122013408d81171e6e00e402d877f0f2e4c54a6684ed2012077480a4219809a046c0348f81022e3cdc01c811f1f3e006c03f805b004e0aec21e84370c5e0ffc80b900b04e609e47f29001043246b43be87a50fae52f499181af1d91086600d807f004e03ac0728218857701a47c0811f1f3e0244026811b022e3cdc01c801b00fe016c0878027107220dc3b3876d07fe03ac072900b0433403c8798ec8823701a47c081171e6e38fc720817102de4044a7d900080d338fc720806902ca05a40b58f3720024c8480840698576400400d811b2022016c0878e3f1c8201a4139872d1fca444479b834f073a4dfc401406980d2154c00d8087005e405c261822304ce3f9410c860d0c1e10ac805421980d2154c08d90110576405c261801b005e021c111826709ee018c1b38f9f1fca114c316900100fe016c0138e3f1c82194c44b87a10fa20be48888f37069e52f410c81af0542438476444f7805e006c04380690aa6130c80b84f708d6119c8079351201513de00d802f010e01a42a984c30446099c7f2803b26d5130e034811b2022176480642f98036020c0a482f886cf38fc72087290c3d0be637d86fd0e3a051c09442bb82361f12111c44f013a114a08dc0690aa6012400d808700b6043c017855b0ab2403480a844f0afa13dc807846902363e7c08c8f3700724e32093c08d024d046e0348559202a156c806802f0036021c2a9844f0a023c0c26e857d021e4cc498a4069823601a42fe8fba82a3006c043802f0a8a53c4419900a826f520c764412781ca02da08dd00f0236059479b8169200201a47dd8127021e0542093c01b04f2405c1388fe504d63fec043802f0f661f5c093900b0c1e52cc1a69452824f514c213842b06ce1abc312411b8092006c03f805b021e009c01781271e6e046c08e9259026e05343d887ab235a4df401d8ec921c2088c7f2423d85761a5a09bc02f024e3cdc08d811d24b2006c03f805b021e009c07880eb1d923c0c87094e30542129c0a687b30f5a1f5c3f181371ff6099c1368fe5202e404ca80900b0c1e107400a8214826f043c72080eb1e0603c47648e3f024e3cdc0a687b110621ecc3eb87e1003601fc01390e10542020c02d813709ba404ca80900b047a403428184c31fca4c041a68146847b0ffca734137803601fc01390e1010e016c017946905ba0a3c11e88c30c5a09cc2289116824f01a47dd801b00fe021c02d810f005e049c09b80f101d63b24781946903960b740a690150f661ec43f08809106218747fd823d046e18b400a8451201a138ca734137824e012409b87b10072016c3e591ad2016006c043802f08d6117480b900d08a21964a8541278072012400d805b005e0be43ea81270f9646b4805846b202e09b413982791ff63f9480081fb069e085c306950a824f03ac78180f11d92018c17c87d51062006c03f810f004e05343d988092026540480581270c3a3fea093c01b00fe009c87082a109ba38fc72081271fca09cc26190170a0610e48064127803601fc02d802703f64c8c10a90010c1e049a99ec01b00fe009c71f8e4121c2130c8095323869e4c0415090e08c3b006c02d826b04ce40047f2850d869e0e7217cc7b1026f043c0a6412784f2405a034c04900b6043c017816700d23e7c093812502323cdc01c8137201e03d492c922a826f01a47cf81191e6e059c0878027264651043d687a1026e0be42a290110bd6404a0efd0112732405a034c10f031a51043d987b10fc220c40348f030c3a403c286806303be4cf417cd3592015077e0768ec903da052400d807f00b6009c71f8e4101c20b7417c81df20120fb4800826b04e23fec7f282ff83f608da17cc02701c2079417f82f9097e030299ec4fd29c2405288bd00d0c5e405a286c04902ce043ca2087b10a1a47ca30ec04902ce043ca2087b10a1a1eb48f7801b010e016c01780f520261f2c80594d31d92187421347cb807a118c8d6450d803601fc02d8027005e06ac0d68f371d92404c08d811d0a1a030480584c9007a403c07a87ca80d3043ca2087b102ce012400d807f00b6009c01780e700d206ac0d68f371d92404c08d811d0a1a030480584c9007a403c3e5d259235901a6073810f23e5006e02d810f005e01a408b8f81009240847dd8167222e403c3e58f0301ce4cf4808938b020a3b2401b801b201a4d0ca2087b1235a116c9a9900aa687157c2ef9014803740847dd806902323e7c88b900f267a40449c581051d9206b49a587cb1e06045c7c0810f0046006c01793430aa65344227534381ce47ca99ed34b20423eec3e58f0301ce445c8078069022e3e040b381191f3e012402d810f005e4dec80690132686402c01e8465295e1db43d8879326794e5e26e844ea6f7) (q (ReplayFast.packedGroup 6 0x19e444c91c510e2428292dceb50a6e16ec92d88d6a7231dd42cb538b8132031244ed16b113a229a9c2c33b043a4daa181c6cf06064ea431f537b8c8a1b72887c299221d4de606c8506a6d70a5c1238208a6bf1a8c3878614a6b312642d65175835a0fe21a0c709068245d42d853579eda022432d873aa3530c448d491b485771afc15d53538b5616b42a09351894a00ca9a7c24b04114d2e29f84a30b5114a610e82088a4f14a42935343862209f491f533f84220a049df51bf8d9e4d741268645237d20ce462867110654cf62c2933b8a7241aa99bc29321554cc6841935d08ea113a8dbc315236d1b16362864705754ca629c93c4a63b1acc9fa931d05ad4c8e364831510521d7a990c31304fa4ef4158530180520a44a5452fd84fa0c4c856923f0fde2342979d2a7238222d2969c3312759478e32691e2a5731c6c9d150c18bae4302949c74725a5019e07a8066803711bc00d528b80e2528a09dc1b10275490e3a39242a48b0154922450388d2140a280c46d0a0113e622f84f8a51303b499b52638e224a2a172c69d05c90aee34e82baa3e704548f95259822a4cfa914c1672a05055603b8154a41f1b1c9d851198d5e4bf2336c66d265142ee33e90baa10b1afc842478982d61e2288bc16f2979441e075934e856b03bc15a510381d6532a87ac0eb299d10e62338438a1e71814a7750e182d64d5a86ac0fd2961424612c9384917f1b0c45f465988ea196220dc475083541de07c94dca0e3094c9805017835a523a806c18126f140061cf935e9ff71b0c9f142c184de0b027dfc0eb1f7d3bee07b8efa96db1a745b648498e422122457c165115d22b639088ac85e309a4178488384ea220a558d19315613f9604b94c69f3f11bc9ff4f8181f251a278ac71f2525390623792629c7f11bc88c4c3f8086441a618c6d101be0c2a41cc3151071225e18a922926c10d9e1a0836689834adc26082d490730f6490794c29067432c1d9482d86e64d9c1c84803a5e645223e5c5bd0b2d1f161ed8191279e0eda3d9d0c70ec11eb6332866b264d1e8e36483dd050a1d6c46287a30dc61d323d1c3dd0d920a143ad88c52292235c85383b30dd21d320c4c27503111e460c087908f4304140634791a9560d923c4c55b022a0532397c08701020caa396c04902d61dfa177c71b0c49028e07e80e105de028a32cc63908a1187627380d08bb31a04285457d8b0a15c2281c4e70a31140613281770efd13e62ab857e89ef040c09b44f581ca023427384d3a99e425428c44c98d161a5428744c3820a13249a044818cf61a2c169443d8806109a210c27721a9107e05380a50d2d106e31b84f908a1105e08290f286cf0cfc0194309892e4ada180c8d5034a00ca17dc74725110be624384b085cb0c5c91c82dba2a61b7a15dc3150db90a56238845084330c24345830083bf1afc17541dd8c061ae444e41cd9ae6303c6b6817f8cae4d72069c0d309a105f610f820882f7134c26b86af27fd054e34d93a0823b05fc0a09347023a16ba0a8c6fd071d04e6080813781324382090c709279502a614a80a882373c5483b84e520e1034e35990e109b5030e0df81cd0b5901a623183ff09c6537a02dc50721d653b488186cd0a15006e931840121e9005671f8e4100d23e0400a92b92021005600a8553023601a47c081171e6e00e408f8f9f0036021c02d802f0186034c0a894f1201e129c809841b1d9203c4a86878b0f221dfc429804d0a324e5c80640c388be030c80640d3802a046c0348f81022e3cdc02d810f01a640340268557202a048420f9490824301a47c081171e6e047c7cf81ab02f9034e00a802f01a6006c043855308a6091400d8087005e00542a9822281a700bc0348f810036021c00a855308a618b408d81171e6e016c087826d04e609e47fd8fe5200207ec1a7933b0271005608d80691f02045c79b801b021e005480680c301a6405c1398279026e3f948009011069e048439781388243006c069901704da3fec0258015201a04dc80880c3023601a47c081171e6e00e408f8f9f010e016c017817b02a653c43bd8ec9094e47bca8640d3802a4034061811b00d23e0408b8f370072047c7cf801b010e016c087802f02424044069900b03ba077c1338ffb009610840bd94f10ef6129c80991ef2a1d077e069900b03ba04848088015201a030c08d80691f02045c79b8039023e3e7c00d808700b600bc7f281df02f653c42539013099a3b24a86878b0f461dfca5e804b200209ac7fd41df81a6402c0ee81212022005480680c3023601a47c081171e6e043c21041dd80d23e0408b8f37023e3e7c00d807f004e06bc3c440d380d23e040af8121202201a47c081171e6e1514017801b010e0054806844f08a61b3409090110c8a030c08d80691f02045c79b810f1c7e390421093950c7e034c38e826b1fca30c41a790008243191400a900d00d23e0408b8f370036021c0178e3f1c8212042b39001089e114c36693950c7e424438d871d04ce402c7f2860f069e30fa061c0691f020484091801b010e00bc92c900f0186405c23684672022402c2b39350818700bc0348f810246048492c900f00c6046c08b8f37023e3e7c00d807f00b6043c013826d04e609e47fd8fe520020d3c09b901102a204e43d2878d0faa4c04a5982a1082e54342328ec92016131c061413780d2) (ReplayFast.packedGroup 6 0x4d0e7ab8ed903623f52942c6ad113148ee13a832287970a4c19e83cf079545c61e79284a25f074c1c750b3891e166a84dc6bd225d408628f850a9ecb40847dd4f5f853e45cc1e54f318b5616b4384869507950f2638f90b287770f241dd91709e4b35b466e842f21352096298887e885704cc7ab43bb88560f246ba8a8f15260f3c62c8b3f0e3204cc1dd85db0bda17d42f8923b077a51447b18f5d1ebe3c9423481ef03e2068c6b185b50a62129c359882507321dfc99c884f0b721462412cf470e6a3d9436c83f51e72209415f88571e620bbc2a7860f1ad948ee1e4829322bd0eee21583c9167e0f3c62c813307760ef480dd4511ec10eee21583c9079e0a4c1dd50198b924fa21ddcb3f18b204cc1dd83e50799222e7d28fc9035a3b4a1ddc3bb069605147b0487f89161662416c09b018111be43f86dc87930f245d38d75062e10ac84f832527890f2623785f10bda176c5d38d7508560f5438e83c9064a20b40c681a31ac616d4298888b1a163ef624a90a091170c5c35e848f0b3221c443a88850eee45ac1fa8645072e1cea416c33d25b90f261e48d6d1aea11bc59f85f10bda176c5d38317151e2a4c215882d181e4bd40c683bd1f7a407c80d901903de07c423491430346342c6b186bd091e16e429893390b3219449ec8870905b35d423783d50e3a0cf42f68ba7062e10ac35f839f0e7619148b588a9114e1f9c3f8882c88df35d4215846f297a4ffa237cba71aea0f246b6842b1116316419e871d08de0c941cf83e32945100e20186968b23040c063446f974e0c5c6b6869b0c022a54548859125ea303c237908722bd16461de901c88df2e9c13e86bf062e48ec6b18fa108de0fe47e088270bd222642c8902a91170c5c34d8715291e08446b9888b0c324b1420784190c8a33749ae8c0f0d7e4d0c3f287ef0fe222cc3fa86df046a144431f94c78cf61a24268488ba91e35cc18b869b111621f43f788ab268648fc607827b0ce20f8c8df54bda13e0c92a5dc4030859443e20c902290bb1afc36e43c9885621746ba93ff064a0f2459f83e7221e514462c94b382663d321e4c32505320f9c1e450b38d5e188c8598624a963088401954ab8846150a9ffcba7062e4f161f29008a13f0f8c84f510f87ce443a416c6a104fa1fd41568235041620b27decfbd0bea407242ecd75152a2a4442e532180d6214c28c446f974e2cfc23785c90b5a4fa42528cdd018a02cc767446f8d7e1a8491d8d631f4239240d69321091e164468585cf20551006312862908de10043578426a3473f047a081ab1f4142e69ff93c5174921761f293a3234510ae21583d7266e0f5c21583c510ba35b45d394ab0532443c1e48c590462084459f9451217152ae6ba8ba7062e0f5c3a38325068642ac911868f167e442c9608f37026631629d4c055089600ca8dec26b049d3cd611a91bc9de3041409b442b90ba0f5c6b68d7529560f3c1498c59167e04cc1a183cd28a210ac77885f10bda176c1498343079a063454a8a910e8e4e8c0cd819f1ac616d48b0853122121cac39a870b1e6a48f41239240a2132a54548838d227a08d4123824d1a9e125c6b987252142459c685888f091e4ea2778c29307ae0d0c1e6834329621cd49ae8f710c8e35ca215d4ab079e0a4c1eb885d1ada316459f8343079a51440998d75152a2a443a38c0f062a4e8c0cd819f1ac6458421585db0bda17d42f885b50d663bc439587350e163cd491e8161248215f40f4824b09fe038404092009e6b1acc2a193e30812101424184d5017a3daa778c6bf1ada1a6c1c6838f227a08d41bb81cf1a9e3bc46b98725236e520c8b34ef1952a2a449a790f7092e342c88485b91de110ae1e7829307ae0d0c1e694511e820afc79a94b10e6a0e847b8832b0c1e02047b3842b080a1cac85b54b187ae0e3c7a581bb07da3ca2a55c85d07ae0f5419e871d073e528e800939d187e4d9c1b954918e6a0e32a47c69b0c8e4f1c43f92c4a9072144453538f849a4e3aa34c3ed1f8150fe13b832ca7ff0c5c1888c0ca7f3029c04c84d6a7ef14c42cc53e780a2013c0f4410b82160cb29f1c40b0a854f3e8b58b94a79700c48c053c5862a2d2a9decd5d1a9216e468248c78e8e0f34385861f034e231a8c0d181049d21761eb885d266e21741eb8a91152a4e8c38d83c50c0a1d1c1a190ab232e42dc91186832526066c2a1910b080a4b049ca53b18d420ac29d6c02b0a854ea68bb8598a59b020c135814106e521761eb8a91152a4e8c42e83d715222a549d18d63167e0f3c62c82930d6214c438d8605068642dc8af818d0336067c9668599090a122c2478cdd1a16147c9d480330a86087c89e873505dd4ea6358840527ee0b2426a52cd82661c64437887510ae1fec3e1854f0366103c1f692cd0c554e8e0d185c927cd21766ba83d72345159642e8564a743082c314539b8b9e4e6606f81e6a167088485951a38e36181430690b7272e0b748d186b903994e5e92683d4a72b18ac9fc822aa49b0d0c91186050e3642dc3a3839f2002442c89e911b06e6150c1138221080a10241278657249a18f28d1cd630a622a5454882dd25ea07340cd83d506c240049ce8d4f0a8608d40e981cf0e4a102c20490d11a1616e48dc843510e2224c31a50a18da2468a1b0c33d25ba067c0cd916107ce48f489e824706c2490417d46798916))))) (q (q (q (ReplayFast.packedGroup 6 0x2a441ec8285062a1afca7c85c90a524fa411a818d05d24884a9b4565877632ac59f8a8f152635d43f6853103221efc5d38281062e3e5c6078f250aca0ee41988c588f7f2cfc1dd8cab032214c45478a931aea1fb43df8f97181e3c947358c590e320cc409988389e4b06442988f249cd71c741dd8cab1aea2a4c5478b3f0a621efc7cb8c0f0fda1acc0c88a9515220e7c19d93851cd60f5ca44939d20024d9c0ad815704860dcc24b852704520b246b684d70bb64422735c3bb19562cfc0c8839f0e3a35d45498a8f0a621efc7cb8c0f0fda1acc1db95211cd619ac33888a90bda552436e4f9783220f6414286bf2a6e548440a87f3104622a43ba82e9260a0fd41fc85990b2a095c07381ef0cd2124c36f86dd21ea3826235929c8f7f35d43f686b3167e0eec6558191061a0c54607828f1c1231641e88719066204cc16b82d30156082c0db83550ff61efa704cd75062a303c14787ed0d662cfc1dd8cab032214c47048f25902a1dd4a6f85990b2a342c24285b72a81382638e8d75062a303c1868b3f077632ac0c885310b1e0e7c19d8f250bda17d47d283d707de0fac9ce8f971c12381c0ad816103524eb43854fa5967e064438e839f0e7619141db83b52a4219c4377888f07d240049c782350c6635ca792c3bb19562cfc0c8839f1aea0c546078e6b07ae0fbc1f5939d1f9206ec7d24e6b877632ac59f819106761c742c78a95152235d43f683e9200239d49118e771f56090c29393f891133feca4186dc90b31af436e47838d724b922b2c2810d422a545488743073e0cec1f4838d273a488c89e824d048e090c0a4815b0a4e353c6b984970d721594a9a8d0a8acb1c94301848f0b7210d42b287829087180ca7048398772493c33b859910de21d43fd87c3103f0d4c3fec3ed03651fb63f683bb1956337462c869f0e322cfc1e881331086176c2f685f50be216d42c788592a5e207c16e88891ada073438d86030d721ff41cb873b0c8a1b74455933d116222446a788bf1a151ff6198869f06a61ff444286df0a2620e2444d03708de1af441cc8b11a15207e59f8c59151e2a4c60792df1072051c1cc839b1e463d4c7ac81f10a2a144c2e1881f00d521661dd8cab18b20f4442185b50e8a17c42fa8b3f02660cc466e8317062a2e9c607828f10b235b4302871b0d62546468585131ea6221e888814490b31c6466e860d083240dc7e79115110e0d4a421cc59167e04cc7348e6b1eae051c0a2808522221c6c792483f868a4daa3ffc49f0b8e16b23f7c8590ffd1fb61dd8cab19ba2cfc38e883f174e0f4c1408317294602cc3f687ef29ee210c45985db0bda17c42da91571a160e7c458873b181e1914a66483fa39220fc2ed85ed0be216d43a2954d0b6a337420c87150d3e1c741cf873b0c8a445444488431162342c834c51305f122c624f90a0907f337434f8b3f077632ac41f88b11ada4a94a6e86450cae53ec6b98d630d72541ca3e86dc91630a3c66e8b3f0d3e183420c90691ac61d14a7d842d1d02408c82182c52a32342c35e8513090e1b7c45884b0a0d31c54a8388712416445481bc6450c8e532a41fc28f19ba1a7c59f83bb19560c3481b8d6d0452537478a86b129f6103c16a8d630156541c41f92daa06f0c6c18c8cdd167e0eec655871d151e2a4c1a6860d0832551c6b1874529f610b4740954b20d20e7c19d90370e1605dc29c839d1a9e201c2bb91acaa9717dc39990630db241b2aa3c4190e2a1a7c245950710e2482c42091150db212c28e4c3bb19562cfc66e871d181e0c5435f91c91ac61d14aa385ed073e552caa6d0f31ad9552e23795498c8a1ceaaa3c74519ba1c74a7d94dd085a35b420c90431d02408c96f82bf073e0cec1b28372aa8b0dcc61f900088df1c5434f846f2229550e1239000a76f106438a860109161a7c90588411132445436a84b0a57b1c7495e4fcf87e23f447e786d9276e3f62aa0c51f214154fe0c89536aa7b0fa4968553b87d244f2a9cc3d3202554de1ec8285076d54d62e790a0aa6715147f055318502528c059889f07de06d2a97c3d1167e005409981451e6d54b60b081e2aa57079c0f280d723554bc69788ecea3930f6414291c8aa53180c3618898a3930644a8391c9076d549e29c870aaa4b17149ed45878b0e062aa91cb330322355a8cac5cd232954868bb90a72a3f1664a8ec677076d53d635e94f4aa331b4424f8696901b06b44065517813206a2a8ac3e90725544e9ae8b38aa23063480c52f1818e4bc4062807d004e02640a091a2a7f34fe4a81550fa6ee0dcc207812b0a9d54261268cd6aa0f0644412550581ea47caa81c61f035153f63f582b0a9f717249a554f98b924fa49a590cca5ab209496a81b6a9ef404c2c88ed8a9eb144c36d54f3a06250ac7ab54f183563e92a77c6b70d7a31dc2e780df2041539ea28936703c9538639288b8a547448444282e90dba1f5e11a92a28ed71f5c3b54529867e14a2a6fc531091e1662294c2910a51408624a902089830a3c20186b3051e181478a82290981100e30286b11e2a100ca6e44ab89561b7a213d377084e1892879cf15254a43cc2028426a9bb3c54952842788f6109aa69c69f0d363342a67c51f092a135aa66c6bf22d54ac638f92b0a9974d746b954bd879e427a8b6c357036e082c8b654a381661ab415853ff87ca45c29ecc4870971) (ReplayFast.packedGroup 6 0x1a743a588cb10ae2334442920b16562b1456c86bf05761b7c32285110a262c2424f83bf16661c6c35886230e76162c302927d216d0efe34e87110d8a10649598b39069e4a042a7852f164506d60e6869d0e221d2c466920b09a622141a184a7119e1f0446587fb10ae210418c831b062a0efc36b92f507c651448fd88c7036a0fc44bd81331e8e3d846e0872b0b6a168485b497b93364e8c62648c7a5ea068c59546d78d3a1c445588bfd130225ec4bf897d176a04cc36b8c030c0a1c6c35890b70a5a14fc29c854124ce152c5fa840f082a10442bc862b0ef6082c10f835500660cd4199808b0ecd1b5e099869d0e22445420c86470db2499c2a88c0905f214b4297857517be4f545fa43bf86860e7c1e792bd297a492c10592b3180506d61868293031a06d40d980ab0266266c626899d034e06948b08ba7077e0ef436b8c4f0e361ac416a821f118d1b5e4ce899b222a106432386450dae1b6462982f90d9e0c0c31e8c2f04924a5a5d3c2d105ae082c35892b3189d134e0e687110d3a1d2c4688777118a21ac4658857119a221429884d31ce627245e48e7716ce0c5c62c83f9174e319c57583d303e253bc1f4892f22d6410463b826523e2537a5d3c8c510d61a74388873d104a46bc9cc8671174e31da73bc4d31ce62f240e687110d3a1d2c462886b1cee319ca2b818d07d224bc63b922f0b7232440b09195273a17d41e8903ea8af319c388869d0e96231443594df276f24bc63b4e7795d6163c388869d0e9623443bb88c510d62334420920b094e209424592db0b6a327c1f48e77207e43cc1e85399831a07b41f49398a35f122c46288cd03ba4edc652817f193d39ce26981cd0e221a743a588d10eee23343f58e73235e063497a8ac5169642e41fc81ad22be09ec9d851af86861d1c29887110d3a1d2c462886b119a1fac412859929be19dc24291af213e0a641f183d5273a400438e839f26ce090c1238373041608b430293bf16e22df4357928ca35f1c4434e874b118a21ac29885990cde19dc41288cb10ae20444688777119a22143f58ac512fe2d2c85c8c5905620ab48b582e507f205cc05781b104ba11ac8d7854a9ce70a4c739913f831a457a739c1cd0e221a743a588c510d6134c46588570a6220444688777119a2214412859929be12143378e73227e427c1e7945707ea0fe436e86df02e607c423582650a22146442790a114221dfaa2bc7110d3a1d2c462886b29be209414988cf0f82232c3fd830d228632d461786b31f9d44fe388869d0e96231443585310b3219bca6f88251196215c40888d10eee2334442897f227e0fd41fc86dd0dbe05cc0f8846b04ca4c8289fc7110d3a1d2c462886b104a2f443598293119e1f0446587fb061a44c41e78bb51f9f04cc7e783f1036539ce3a38ab115f22c2497a909f07c61b4428f850527260f3c89f8f9f1cea51442f694571ce547c62dc881103de06ac2a5854f1f7b119499c492f8a3e3ef2269c1cd0e221a743a588cb10ae14c440888d10eee231443588cd110a448418a86bf05761b7c23594692906134c1fa83f904ca03d40b9892f235e47c2a41c51108d61c4434e874b1196215c29888110b1e23443bb88c510d6129c41285170b6a0fd41fc826503da05cc2ff892f0aea47c2a3ec7110d3a1d2c4669121118a21ac18a86bf110a0aec36f84d308d648bc849867705d64da6075851926d2212a269c46b0a624ad42cc94df0cee124c17580eb09a551a6025804705d946be3bf9339109e4ebc28c492f83e624bc8d753f98dfa1cea9f5d3eb15f14ebe2dc922ea75b121c44c511d8d3a1d2c4688777118a432c46688850fd60a0418b8c5927624b4c15682e522d60fe412e817301e24472978c7110d3a1d2c4688777118a432c4658857119a22148908285062a4bcc35f930505760ecc1fc83f50dbe011c07382650dea07bc2358811290d382698a81731c114b6e88a8419097212c40d686d907f144761ce846b22394ade0c894dea2eb0a0418b889f22ea4ec2910d0cb10d614c40c8951ea3e306ac2a551c98c8a4d728b6c05300aa190a884c69505a91f7e11b87df0f6108261058208a1eb232c3a65037886218d27e7c13322d93eae13e94a29f4b51a480e40b98a6220942cc94df036606dc337849307e207c405c86df23e214627cbc69d0ea53c96101824e9cd730449528c6e98b348e48cd93ae974f144c1724a938a2e03b436f866f096d2a4601e80370975131604780ed035a131241cc6af0c45204601c803d0a9d1fb635786268acb4a9457243bb97722ef49638bc2843702cc97841cd877632ac3a18d750fda15946b185b32652353c297951104362e9c1e986a1050220e416e8a9118b21c6419883b9102620443f58843267e0732548cd7504362e9c18b83bb19560a0435083d30fda15946b195111522204c3f582ad04164af2548c71d0502227c1dc83d7065e0e7ca444839974e0c5c3dfc3252025086e6ba87ed0aca358c9948d4f0a5e12643a28b3f077632ac3a187bf18b21c6419881331072303c10d8811108635cc30386cf256d086ea8885b3152a2a4492783d729f217241a2824727d24dac911838d072a086c39b81bb0a4e17fa41cc3312652353c2d98a9515221d0ca6188110ff6210ca7c83551ae60a441a2820b269d1efe65587bf181e16cc54a8a91270a53e23dfc5b3152a)) (q (ReplayFast.packedGroup 6 0x83c1fe86e1095e10723e6c531104a537c2cc84850cde1f3436e86df08d6144428c90a101ea2a4a3e6c30d07de450c5494783836a0f5c1a192230e8e1e0c8af91970d1e0a4c1ea924d22161c741cf95448f0707340da83d70686488c8fd87110d3a1d2c4668885031a066c0cf93470f0642e41928e6d0f9a2cac5fe82bb0c8a1f8c1ea930d12f51f360e683d71cda0634388869d0e96231443588cd110a14c441294df0b3219bc36e86df0c8a11ac3f183d51eca404479b81750a8a1f34933880516a91f8e38e839f0e751e0e1eb834323f61c4434e874b119e1f0446587fb119a22141509171117e1e0c52d8a5f16562ff44bd86bf057604cc36f846b036e06cc07883ed03de0d4c1ab86f50666097c93391e30efa183c41786528f070a84388869d0e96231443588cd110a14c441294df0b3219bc76f86dd0dbe191405c899b176902e623587110d3a1d2c462886b0a62166424894df104a233c3e088cb0ff623344429267026602e40db835701e21e0c28c87e31099266e14987471336308c61791610d6643dc62991b71cee313a45fc315117e2ed276fc2930e8e1a744968ab115f22c248b082bb0d66191487b8b39236e2ccc73bc71b05de188c85b821f080a49042a14e7389aa2df62f884d8918f1c4434e874b118a21ac46688850a62537c2cc84850cde231c36f851121422c244028b7c918f0c3418b914316f92016388869d0e9623443bb88c510d6232c42b88cd110a1fac298882529be166433b866f09221b7436f846b05624efc057825f0a32213c402882b0f06231a736c5fb0e6e17b47d2900495272c249378c2e918f153c933813103620e741fd48bf862a0fbc9378ac48f07183c20e421b8e364e520dac1cd0d3a1c440da821b0e96231443584d30b923262269c5b7245e173c63b421b836a172410d42f58df61cea10dc21b05ea06d42ed81cd0d3a1c443a588c510d60d0c2698b95062e31641cb83e5203a0e3c19281d325e9134e2db947d245e4ad40c692f50b9e2f7a10dc1b50b92086a1b5c1af1d71086e14982f5036a073434e87110e96232c46788d10ff61f043bb836b199e2cac359834304360fd41cb83e5225e457a1b5c7110d3a1d2c462886b052616dc89f92b485eb06d40e684d30b6e1c4434e874b118a21ac87188cd110a17245ca831706d60bd45fe44d3836a16dc0e687110d3a1d2c462886b21c6233444285db0b922cac1b58bfd25ea427c1f183cf189a51440998f6086d70c5484d85cf19f106d60e6869d0e221d2c46687eb110a134c0da8c9906d62d9c18b878318ce16cc1e9903f20260fa4192478396ce0c5c253909b18ee127c57583d30166528ca7b827d0be242845e4436b89a606d464c8745039a1c4434e874b119a224c1b58c670b66126499491cb0d664d2c64886fb0a5a1c143c18bc921d24e4c3678c77194a115c30188bf086a19143239049193e4a941e847838e221a743a588d10eee232c42b88cd110a0c5435f82bb07ea1b7c32283971ce50dae0e684d3036a32644e589c70e221a743a588d10eee23344428783051e0dac84d83f918ee07b41f488b101be30c4292852303d2090c8d5436b851e073457584a70e8a1c4434e874b119e1f0446587fb119a482c18688c70bda17d42f88a9307a23074099836b07e20d5c10583e905a60b44a71940286d70c347e88e0b1e4606e436c814501563f641b582d09527129c38e839f21e61cec64f86452229231e0e68aeb0e221a743a588cd1082482c46383d1183a04cca798f5707e2514c7ea478395d632643a289c513921c4434e874b11a21ddc466888510822f2418a86bf05761e0c84d83f507f21b7c132834d026605cc549851507a21dfc43b85c3202a39b47ac92df29a92e9e35e85130db60be43228419254a327a463c71d094e271c9a594dd085a327c88a84190c8e191436c954b194a0be483186cf0c7a18fc63b873b088614941d390f08f07307415089c513921c4434e874b11a21ddc46688852242210490583150d7e0aec84d83f507f21b7c322826502e62a4c28a92a50ef61dfc64f87d10f2e4acc83890ef019e0bb21dfc41905f106d626981cd0e221a743a588d10eee2334442889322421fac0da8ba7118e1e0c9f586d7077d1e0e1a18b95199e31641cb83e5071a44f411a8d3b0fea2ff4497824d19f21e0c6ae43bf864a39dc2d983bf27d139de34e8bd116e21afc15d827d03461b7c17591a905623e8c23584f4974f0a4c4ce8ba69ce7144439d84d10aea47926e0c13313352e9e1a181cd052606d426987110d3a1d2c4688777119e1f0446587fb10ae298466786b31656086c1fa839707ca457c911913d22e20e3c4bd818d027e34ec0e781330a5e3bb47b08f63036e152c2f8857709ea3d7210dc293061a0c545fe92f5213e06341e78fcf189906d626981b5118e086c97a81a305e9086e4638325043625fc1ea93c492ff0d0c90d83e523f64e8a463c31721722e5436bc29913390efe80e83bd20250bd62538b2b0b6a2e5410d80b30b220f9c76f421b894e2cac2da821b172906d625384d3039a1c4434e874b11a21ddc1498343036a0fd41cb93ff077e4bd484f83e328a20e3446386d7026625fc7b08dc11e72168c16282f521f10efe9ff8293094e0efc36b813312fe26760d1915e92ff16d41f2901b22bd1b5e4ce83e512f50efe1cb84a70e22) (ReplayFast.packedGroup 6 0x24c3a588d10eee2314865886b11961fec466888522420ea418484850cde02541e8806707b21c0c5958c4d17fa0cc4099835307da0fac26986df0b6e144426f90a119f11c0e33b85310916123c60e8191158a2be44e28b0880cf19dc86583b300ce231a04ac3a90e3a0e7c19d809507ae0f64a449001273a47ec91183d326ce0dcc1148703152622846ab47038e3a0cec1cf837304ce080c11a921b090a19dc388869d0e962314865886b119a224c298848b091e1c0c12689c703220ee42ca86ef0b6e2e9c8b38cd3125e33fa4e3cb331672228632390d88e072f445ef824f0a4e173c366943926ad0256388869d0e96231419d839f0e3a432c33b866f11a21ddc4658857119a2214449912107660edc37a86ef1022019c52f8b2b223a4bc45ca8c6707d240049ce823515264d9c8b383730452548a033c67721960edc04a92210916123c57c8067161227146334309839a1c4434e80930e96233c3e088c510d6232c3fd8c7706121c0c1d783ab27ee2cac626881f8266207a381c1cd012631dc18486710e221a743a588c510d61cf446690cb18b2327c13d83e9110a46fc1d483d11196272481f818d0762176c2fa85b5208224bc8ca8b6719322282184c7110d3a1d2c462886b0e7a23348658c59193e1fac90581dd138e0fa4736819114c229745498d5d189a181c367817f26ba355c39a884d267e0e346678b950e060d141a383089cdb24b44988b3915b2181c367817f26ba0934a9188050e6a0e3499f8af90e060d141a38309155931de0e6873d0d3a024c388874b119a23148658c5910d6232c63b8e6d07ae0ebc1d593f7073e400419d8a93227a2282736c1cd01261c4434e874b119a231463b867104f61c74435873d2196316464f88851126232c1d4839f07d2400419d939d237e522411a913d26ce0f4c1b9822919322a4c69d8d570e4a459a64cc86b0a6248842cc8b3916460ec41f04c7790d61cf434e90cb18b2327c0ee8c7707ae40041268a9319322ce264fcac517fa326629881910b3131de39e869d03ba432c62c8c6707d240041268a9324422ce2633cac524422ff262cc3d9050a1afc1b08898983b0ee42ca83310b6e308c5da892f185d2e9e682892f19ad2d9e2db93bd03ca079c9ae90832662055c06b865d003e439a4e3c3b90dea0cc44e34a9397fa09346ae40678cde19dc18a82eb07f21b7c07384e100ce033a4e4c7110e962314865886b24c2493c37a89c78b3231323c3c69d0e9623443bb88cd0fd60c5c3c38c58938b173c497499b8d9a18f24bdcbb5189e05fc62948c786623132328d1150832194425c84b1249e1b641fa83f90736513a45fd0cb06c21a7439e83b303ba213444c833118a6313c35f817f17692136420920b0d3a1c4439e8601222a106442648a187c234ea426c4b10daa2262328c28b2566445420c8651114212e425887d30a2e4f0a1b3c3670e1520be21a9048905700ac01894fb0946176c46a481d87c22ce240cc515096120165628b33222a1914323951287c31c4439e83e08f0f0ac41fc817309891e0e388873d1992335c1f0c52f10850d8633a86f307650b2e32287e2836b127c2d640b98ec61e1a049c1cd0d3a1c4439e81b507ae0d844e489c501721d142e4933d192214bc575874b119a232c46288cf2416210444287c1103a4fa463382cb183a0f4409992670832104464f86050e361e0c5e483e102fe20646528843065e0cd419992230ece0d942468f1b012607723c1caeb062a1afc84d86df18ee12bc3c181ed03710b2e57582cb100a31da40ec71115d61d2c46787c1267a324429789cb138e06340d09411033a207460e83d128a204cc9338f57036e17c42d98f53095e319a40ec7450e3a0cec1cf939d0e1652249b3853f07a60dcc10e8032900b455c5d38b668dc3161498c44d389a6176c2f48fd489a73f5c2fa905681730d840da83d7039a1a743888c990e962334462920b10d62bac26980b90dc232449d78c7705960f4460e81330f0617d4a298f568f070f5c9cd81e703ca2f2406c9367062a3cdc791832b07da0e847a242cb9396271c38e833b073e4e74a44936702b60f4c1b9820b043a08a416582c92312327c959861918ce103c28f84d48dc32bac0b09195273a17d4a2983d10856307205cc36119320734388869d0e9623144358aeb09a6233444285311396271c0da83d7031a2094a6f85990dc2319c63b84850cde2f2428f831505761b7c402864501722d9c60e86b306760e7c9ce87e30f0644f40e7858b1cda016c9f94783a0021f8c73682691ed91b8695a882529be16dc9db8c6686c30d842e486e125ea1e0a40dd36727391b861a181cd0e221a740da874b118a21ac466889306c216dc1eb818d256a17342e7878303a634ec67c839525a21af411a92e51ab90d860da83d706c20d0c8fd86e1079a0f1c149829f0f9b486c1ea46e183460d82181c24906050d860da83d7039a1a74388874b119a224c1a191fb0f060b7484f92dd07c206340cd819f1036207441586e124361c741e7939d20020d848b090b7118e073c11a824d1a764f8c2a184091aba434435c87250ee633e2370c83b06864b740cf819b031a1c4434e874b119e1f04462886b11961fec42b88cd110a0f5c3e68a5f14ba2cac4bd8133036e06cc07683ed07de07bc1a983570dea082c933854b26d652bc232803304be))) (q (q (ReplayFast.packedGroup 6 0x2cf4099854f081e0f940ee818d0336067c2cc94df036e45842428d090156147c9c484d5229a1a0c1ea90aa812b147c2ff40938012019c66d81cd1ac21c441cf833b012632a43a688c510d602541eb83d9227a30346a693af138a3422049c33b039a0e7c38e800900ce336c6b08a89151a1c443a3874d118a21ac04983d722e240049ce948926ce0dcc61f82030c0a1abc88d8497042a0a6497a8697031a1b44a6f8d08842b0f5c9cb40938e222cf43a688c510d61d1c19d839f0e3a0d345448a8d27fe024c14c83e325ea40049ce818d048e4d9c08f94df092e0dcc6848c3f0da218148a24093974a1aac388874d11a21ddc4658857119a1fac2988a8b181a42e48ce827d22c60ac41fa81ef03e206c412e8092812b488459e4067839a00246b087110d521d2c462886b012a073400480671ac21c44354874b118a21ac412818d03bb457c8cb81b985260f52033c009039a358438886a90e9623144358825031a23343f58067012b32a4a838b3c8127153c2a5839d295e201a033c33d07964b745d28c0d217209f4a518b3c80130734388869d01260ea43a588cd1196231446788850ff6432c3e080670b92002433b84850cde02541e883ad267a0ebc1eb83d90372077410a83310266170c1a983ed07d6134c26f86de875f0edc1d9818d06624fa461143ad812a002433784850cee019c2e481cd0e221a74049874b119e1f0446290cb119a22143f5920b1196121c99e83af07ae0f6440284a90b860cc41d68c2f2a62037c36888b116aa463495d45c38b920ee40c685b10b5a14fc2fa939b266233cc1f08d048953215c3888bb517ea0cc4099852f1526153c20c8c02875f02540e687110d3a024c3a588c52196002433b848500ce17241db83b3031a0cc42d68ad9185e17c497888b1176902560e687110d3a024c3a58067119a224c1d4871d012a0f5c1ec83af073e486c19d9001273a52248fd936707a60dcc101822912fa260446343af812602541ec83d7039a1c74388869d0e96019c3a288cd1126482c1d484a7073e0cec9ce948926ce0f4c1b990f304164acc4634095839a1c74388869d01261d2c46290cb001219dc24280670b92233444983b70766063419793e90b6216b429f85ed012a1e1c57c8b71073e1f8c97894dd0c8a2f4446390d907d2206a04ac0670b92002424281cd012619dc388869d0e96231486583b7031a16b42f693e907660cbc37a866f0e8a232c42b88cd110a224c90583a9073e1f8c32282bb222a1b6c46384a921e6153c1e9812b2209002603385c9039a1c4434e80930e96233c3e088c52196232c3fd88cd07521cf462c809507a219441eb8009267a06e40ee8215066204cc4068353031a0e5c9f493ef13c61e0c415824d26620e34384931e842b17246118c470b6624bca7d9331185e115c4178c5283bb2ed45e889c7101906e62e48ad9158a2be459183310b6624bc1f094fb26622ce2004c65101260ea40e6809507a21cf434e87110e96233446290cb18b2019c2c788cf0f82232c3fd88850fd62104905933d100a207c1d783ad03ba21344bd813306a60d541cc839b07da0fac01d84d30372426ca5185c3016221dc43c87d3042a00248d684151031207e1eb873d0d3a1c443a588cd118a432c62c88cf0f82232c3fd87eb2a6220345da8b55188e0a3c40f83ab03ba21344bd481f8e221a743a588c52196233444288cb07720f8433891bf18a52036198881e8ca3024c1d481cd012a0f4439e869d0e221d2c46688c52196316403385c911962214328933d101a0cc492783b3031a09ec33893e917a21e0c40ec3e9237d20366118bb50b660fa481f4651839a024c388869d0e96231486580670b9202541d483d10e7a233462c88852416232c253933d117e09ec33882810ca2201440e818d0762272454983e9207e17d40f281e71f9a4d9ca71880c95271c6c3fd88570e222ed45fa81330a5e0f841a9854b18120e5c2ba93b293931a746018d4307d20f848df8d66903b1d143a588c52196493c9308bb5189e0cbc1f486050e361c2c81f85a11f4d20163888ad9158a2014591833102fe2072328c73d0d3a1c443a588cd118a432c62c920b222a19443228647249e314c9ae8bb48ca31c4434e874b11a21ddc46290cb119a210490592db0ca221324e3c18d27d102560e6873d0d3a024c388874b119a23148658c5900ce224c90583a90e3a02541eb839f24360cec800939d291247ec9b383d306e6082c101822912fa231c9598981a1b22f443239508918f231c6014095839a1c7403387110d3a024c3a588cd1126482c1d48095073e486c19d83e923f65224800939d07a60934123936706e6082c114897d118e4364959864719ad231e1f49001049a4cf46a18d670d721c94463497d8b6653e2463c3e92002093411a933d0b92350c6b386330c6a191421a87e319fe17dc4584341867e0d02450c71d0d624a9411487352a1d02560e680930e221a743a588c52196019c39e88cd18b21c742e4874511a21ddc465885711261fac9058ac512fa26048ba8b4b012a0edc930827b0dea0cbc377839f11422f442d994f90d660874294934f2a1e08d460491671805228625390f318061c0e88a84190c8a151c184c5750fc502564c0897d158a0734388869d0e9623443bb88cd1082482c0c693e910562f44a6e92db1805019e0e687110d3a) (ReplayFast.packedGroup 6 0x4c1440c881f2a6e0fd41fc825901d61384327931502e64a72975c5310d464f7a94bc6cd0496142c28280dd252d4b9624f85b0a5c322c42f890aea5b72094892918291a71b2414283df11a64afa962c04d0096313a959c3db255b452494fd13b257d4a362188235189d4a1636385bd0eb11ece2dd87b3114531fe2478c7ea4e7233444282ba99471414650c47308a5324e18a909a9917454c40c4c7f8d8e496a638c6bb24b5318634f881e982f127c8b14bc38e46469a5b0c3dd2645090e65192850486322c3918c7f16c222dc6494b61982e318463f9183118a42341218c8b22b631c424f88cd110a1aa42e4872324e62f0c36880df2142144465086bb22921b7c1eb830d25760c5c5b0527398fe460c462908d0486322c8c8c723138d305e63f87110486322c3918ca10d761a74936927907ba16fc60b50998b92472a63bc6452355260618a83f888fb1d7c84c88d684872604650418782c2175c36880df07d224bc0f48c772322091c12181872616462c2b680a508821c2418388a5071d061e0c3808908e611f4283519187d2175c89c91911862111c14d8b3898ef037c3688109020e31da652c31504fa4ec260bd28d17852606651869d194a2f0c4c083d71942328c9398c170e261d2c4668885103e225c2c28645072e0bd48355273994a2f0c6508ca324e61d2c4668885103e1614165527399461c4463f4ca587d226066519273178616144c08ca4a51f1104283528d938a31c24c0c5cd02c24cec63f8c930e2245ec3a58c71118a037c4e2886b03d626046305273994632941ee8ca1062a49cc2c28c7f0e2241ac37d91550c8a1cec0b0939d072e225c60b5285801231fa939cca10d763292938c029005a06a28f0c25323c11f763d787dd26dd49be04680cc89ef0b0c27b525f8e16187c2d081a8a453012c8d6447988f2011402780fd031147d6073922923ea52b2926c103065949264669206a4671af48aa522185324a328dcc5370b7246e28ffd35f240a48c280bd1ff202d47c62458898a3cb1d14a8c450381d6140a30ec0eb0c39055603781549f9f1c8c7e751e38e2a4b82627c721189d1b862e286e0839b1a3c0e651158e2a44528e6c69d29a522c62ea88b0a35f0d149a751ab8d4e4b128d4d0e70112013c283519d80964e323b8c7210ee11c7e5f98c07086a2f72213c71f0b9253ec2d58427044243328c6c471089d2a5e1428a96a2df17149ee516381be43428a2c6b90db502562e58094a27b0444975512f850a0eca84dc69f2135447692f874ca1e748143a550f18d761b6a874c7450c0e1b3c87450ef8d524eb286ac6010d4a43163a186c9050a226285cc74305021a8444c50aba4921d82831c6d12575415e8e288df102a1dd429b85bb0ec219bc2cd50498a26339280ec19110fd232604d88c8a03720bc46b50198d8e30aa7e7c6c70b7e1d827d5c6c90d8e2f727d3c5cb25593e962df8adc9f471c7c4024f658f5a49b2157c27d06260aba7aec40f05f13d160118f449ea71d441d94f478d3a1d2a7a2c06f02853bb6028804f03c13b7e24386db24e213ba181c297060539dea28814506960f1a154c7430502121c94242a5854a0aa444c4e6d8d9235c645190c71d6935ae35d8eb48fd31fa491f4d57813253fa669c33106a9327e2db81e699330f7c3648285264d31de8508695060d319e34582d698b31c2459c84a30b61315e46588570a95314e9a593510b51313e3608634989b0a043559232984745dc3b78c1da51e4fda604d09f078a093a5dac331253e4a9a5d3c8cb24612d9e13490d4969715d499d4b39868a4cca549c3db101d2a2e0d193cc8fcb53043f24805901a20124e4c6c7090e4caa4e3c3dd114126060c6882492f745bc8714227844e0884127492f87d24312463c1a325b922fe2de922e8ceb1cfc33a482f8e86429c41748b78b7649ca450c6c9229121e635d869d24d91bde0f480df240119d633686f71172471446c93c08cdb19d4336485d83d2079404f80e090071b241ee8802909b3e040f1432384d20c8a0d2c1a7034a45820dcc1b9079920be1b088b6905711dc217437586de1e441ba441f883e540a40fc31510b9206618a86bf0dbd203602280430c552016a5884269003191496347878bda4cea3c1c13306ad1c0e149899c8ca31aac91c831104fa53f446644a9900223420e6c34307ca457c0cf91fb03364582049c27d0622528a033c09b0189002600480670952024c62b81cd19b616cc2e493e9167a10ae1e894510855073600484a91952024c62b8331039a019c38886a90e9a232c46290cb2986303499e8b3d1a9a14bc1f092671ae210642e1c17f1ad5024e00484a91952019c5448a8d039a024c2e183d707b24004606824712f9170e0e68711001212a4654806701264ca46a6852f0e9a231486588cb10ae0cec5448a8d0b8622846b586a30b9225f49f49385031a473460645c3974a544444f40938e221d3446688cb24161fac42b8b3d06760e7c66d871d0e8a4cf46a6852f0e0635ac87983d301260fa4a4444df8d1a1c2a254c06700122a2454683af87ca4e8a1d6c46d267108560d1901881272e9460690b91f55019e00481cd0e2235840338cdb0126315c3a688c510d6432c10a8ca9298630344e28d09256e2cf210ac1cd0e2200246b0809318ae1d3446787c1118a21ac465885700ce336c2988a89151a)) (q (ReplayFast.packedGroup 6 0x1c442d98c630d5207e499e8c8d025a326c20c81ff24164454322874b1196215c184926283ff1c44924412d994e006c2d98c6319021c449248ca9194e006c57385b318c632040fc871d267a32342df87230d521cfc42087eb1126460c465812d0aee155c2bc8201254a2d8c059828d096e12cc33b840f2742428a096c7eb10821834297834d0e221aa44dd89b710ae498c2a5840f0822105409681311e2a2d8c059828d096e19dc339848d21460ac445c825b03fe1dac10b428d98e626ec4db851111622f1413e82b127460c3c8ed420d8e3a0f4c1b841f983f24cf464641f983f2329c00d85b318c62b9c60c940311961fec42b88cd1126320409987110d5232a42df852f18e6499c2a5931f081e10642ba85570df6326c10086290e76082c1cb835683f3329c00d85b318c62b9c60c9403119e1f044658857119a224c64081330e221aa44dd89b7195206340db80b316c602c464d86b103f2323429792670a96103c2ab871b0c4608063228657115a090a0fcc01b0b66318c5738c81183204cc6539403119e1f040c681b701662d8c4db89bb0162326c35885a10b4632a410081f8816304cca0188cf0f8206dc05680b10366232c42b88cd24161c44354841921e6478c933855104be11b410685330a6a0a32100c0b316c606840ce9403119a1aa439f89bd137209ec1478291178a43343648201081e12b420688992752180c1214201a806232c42b81330e222d2c2a841f9803616cc6318ae7190230640998ca72806233c3e0818d036e02b405881b3137226f44658857119a482c38886a9137626dc10090cd03f20c7464d841921e6478c933855104be14cc29a846d051b05d487242018036168c3a289b9137a504434b85b318c62b9c6408c190266329ca0188cf0f8206340db80b316c602b405585a111961fec42b88cd0e221aa4654873f137626dc2db83fd06ea31cc243820108964f6c977840c8403090c369952905ba487c105835504020cd41464375888e44aa18ec01b0b66318c5738c81183204cc6539403119e1f040db80b316c602ac10f921e803726f44dc8ca90b6e006c63985bf191a4e648a7853926524f34573868106ea3204213831c86eb4f34994914f2696326c29c89bd13723204a5d841906ce32045738c1928a23d9a00dc5b719521ffc6408ae700360c762158c1884431acc8d9401b994e1ffc4de89b9269643340d090af0e0a1c243a2801b04420dd418e86b107a50c7611090b1191a1c8c85785410e0a1bec9a589bd063a201421293768037329c64087ff15ce26f44dc934b219a06848588c8d0e4642bc382849f0e8a326c00d831d16c6533c8d99350863b3204388829123ca200c5e2401b994e326c351834d19022b9c0fc8c8d0e461c4438287090036318ca5f86b508320a8410e8ff706ea0b1416790f320463b8c131889b01621f4440187f70639006e341867b0a3e1484282801b01a54d46631938b08324d42a67c42d1f3e147ca678fe50a0d109628f94cf084a3f9402d4a8d99522a3454493ec8baf175c0f254dfa5ea0a64367824d25a2073c1855043a0863d5c2a290528ce31bb42cd459790d2005a176c48b0b2d0b9e176867105cd53763649122a0af1c8c82b54d38e324b9a7b3c1331ecd53361c681d10721532e0d88ed4a96319c43b050b38a6e42caa57d18722ca2122a51c281062e528aa41c47108a53d4e19887131ea51dce392877286cf1c743a2868d094a0d9a26fc74509be16c29e4c52f0e4619d293bc53f0a821a049e4489d8a6249da3a8c4a101ba143a379c3db0b761c8c29b81910b36415ca8e46f18d422272372c751077112ee37886e50dd61bcc33344b3897619a425948c98e8a2322a3ec281264b0f6c891d12328fa1ba4992547da2921b8c891528da2c64a3461854578eea237443a91c526dd4e96139822c86930d2414e83cca36b1b248da919b10421b8c9d2544f849a30c23b9c6c30ee550e6251840ca4f714dc2dd872324f51f2e24787caa8071aa495352b1a11a452a925c3cf07960cf4958947924954fce04c8032a7d71d14a934f658dea1bb4373883387b61eb63d68f6510661d2a9efc1e5013e07a29eec6cd22da09341f480df116254f410c815708414f5638e804300820dca290c52128710dd638e8374a793129424c8fa2a59b099c96647f5831a0eda3ebc6bf0d3a1d2c466912106261fd43eb9154a78b012c8f043c38dea166a14fc3c3053d466e91c919b23694f0e23a8450854719ec28241fd84b60a8c0fe8212a75b12642d984d08c9f4eb488a43298d7e193c0238328a78309ec8af53bda6ba2fa2191c0fd05e60c8a9dbc24b0a514ebe1ed926ca75b48148c153a381ee03c4158527590d649d2824d049197d4e66631932919194e5e35984d0a72b4d745f9538d87ba4b0a9b7c3db262d44ee89d875ea6d71a8c3a9535782064d029a8c0b31dc54c5e3af875d0ce24c5a9a7d0990b924d042d8533f81ea518a999c5cf0a0d467e2de919e8fab1f5440352f18d3610649789182916f1c8c45b50b98c0242e49e4532787ba1fd2991c6bb0ebd4c6613e831303bd4c3629893de86530a1418a923106520baa982c6471ff5419e32390669917322c90352f1a2b241a2879d0f322294a768e49114a28b191c8a2464f862a1afc39e869b0c020f641429231119a23144689121110a22648658777226e) (q (ReplayFast.packedGroup 6 0x4ee2fa85f123ce1814305813f101603cc004831907e2394c72d8e5911d611a4a1b93a504e60da416491b11b7a361ca25813a901738447038e1308d209840bb839d101621a40048580827f17d42f8834d286e002418d831911d60fc4a068e0b21a604fc1e8932d25ea09b48bf48eb9c42396c7038e59007605d4234858110ca46b4026804b11d6395c718826d21cd23b638287070dfe1be40e281bf23d9238e30286071137020403f866291131814304950a90db0f042ec848d01fa222443686b90c0a123407e85d90012349400483150d3a1914346867d0e1e2e9c43e8613081e2fa47a388cd110a1b6c28884d11982144c67394150bd24282444c60710e30024695486d87821ae471e87331c8e191434e86dd115622a443e88910ede3d1c371863108be05dc302864500124d842c0886710120e7412e935f1a4921763038609278503f63038605091a19142ec86850d1a19f41868277238e03f423f847508f6142440284d10012330467385131d25201638286050c0e176c86788051ace35b467f8cfb1a861a744444805900a35cc682870f2465201634d86b90dba22ac45488910ede48c46858ffb1a9d1f2e0e2838c8b170fa4183448d8d0a1a3438287070dfe181c37c873b0f96162c2f685f70bc249142d48505100a1234751480580121f323fbc64708dd1f3668a8ce70b72347a3e5c6f905ef161439d40fd81fa0cac38382f705e60e32398ce531c1509be302860b057e09bc11646f7a8b63a82339ce1b293e38122ecc0091a5d175e34686050cfa182423b84d789ae10b22bbce0d1b1a37cc076816d202d15a608f94a4891b0024a1144479b8224b214ec69d22f5042600c81cd247a0f94436826b072e08d41a191fb27ae05843a3922302120a74149915f031a067c22385690aee1c442e685850afa4c2c12382030bb212343a6912508621d3446688d111261ddc62785d6891b16142e685ff091a03fc0f445d783da07dc1fb808907ba11045fb87cb17b115de1f2923d06864f5c436801924460734084829d0e8e0a4c8af8447033e47ec2bb4569853a0a4c8af819b033e00640e6834307ca47ec436923d02c2092c9d492410ad242da2bbc161273a53542e685850afa4c2c39587350862091c125820308023e7c2ec85d715862cdc59d8577166117662fa85b503d21acc27f8b671f020b522ebc5d707ba3d8482d854520b1175e5d98c0b180e300409986471ee1111e1a183e502c24e7400c8109053a0a4c8af923d10da47ec0cf8397046a05842e68585261615f43958735048e092c10184310802111c6968be71a52348c2bbc3dd0c8e4c22223c5771a4e2f942238c368aef1c84627888f11221dbc46c874d138e2eba14ec29d07ca05849ce83d4853b00641a183e523f621b40b0919722624a4c14e86fb0ad31cc42b744cb987634ac5c18d2f291e3492084c1090783002469841098b9a04220dcc1b9078d0a760cd819f003248f41f2886d04d60f0414e93a9181104261f2886d0e6e00641f2886d02c24e741a19223247a09ac8fd856d0ae21bec921929322be067c92083d5048e092c10184cb08823dac06c81e9298a042445282d50a6b19ec2ec44cb8ada14ec37d8571072e480432c8081080221740f680091a4a339c5f48d2b1a5e1a8c35e83150c8e132a00cc0b102c20f941a192d1247a08d49eb801914ae294452e85cd14361c443a688cd1126313c218857c803305841f2834301624b4400c807b10da14d42b481d70e6e1bda2b4c1610b9a07a229ac0b107ca21b40b0834325a200640c6807b072e07b40e085fb0bfa480483590a1228614b4242830d0b3221d43bb83fa8a670f5484f40b187ca21b41cb8161273a02c45178a271312258c515844787ba225a058c3e5088e00641a193d702c221b491e826b003a093c14985330d66010c254939d031a00d429a8a5711c6293448a89d50162263229ac3e5088e00640b0886d247a09ac00e824f052614cc3598699008612a40c685690c8a1ce431c85710b6e4ad443887752416233c29a8715222a1d2c4ef456987ca21b439584470e8e0d0c1f2886d247a09ac00c917f003a093c14985330d664b1c33d863d008a4f5c2da8043095206342b480090a6a3fe42de8a0725b6273229aca6b25b6275a299c075007e010c256c32b05a912a6358865705dd111e22383e502c24e7400e923d10da09ac127807506864f5c1ea85b5226217347d386830d2a21742f992fa891b17342c285ff0afa07a427d885c888f0f944368075247605849ce848d088e0f548094019803a48f41f2886d04d60d0c0b092dd079a093c34a8018888f0c4418b89728033111c03a80190b9a07ac070844d250217e42b8444780ea00642eb8446891b486c49a893f00820f9447681330f9a427c7a6893307ba2552223c0e103c110ae28f8506884f121c9074425891e496a20ad0a12906458a208d34b219a4d4a1bad2a109520d5218ec27d238504b635583dd25ee228200dc01b025a2a1454383ae851b289c388828c861f280c5008032851b276c8c78a74841308d410442018e22200a0ffc5b30a3e136a096c01b0b6e04b41f28a8c83f31c4c97384a90e9904b600d81a30b6e07e49f793ed025a4f94520412d8b6e068c9f793ed0aa61c8c096931f0e12289c4638711100625ca0fcc3e5003504b652085bf1401006e653801b1902) (ReplayFast.packedGroup 6 0x160688e55000a390c60c8be4800f17d47064005800e00140128d8d036232a2012c0d10426009426584f70aee39f2109c007000a2e9ca2f4025804a034472a812b06e238941a7800702de00e42658c09290d009602580470645001e0688e550256098412e8e4306e23892002c0251cfa034472a816f000a376c08882131b1a08c409a800701ee132c721423181a23954302860b069a0d3c7128e63059208c2109c0051bb604440128e7d01a239540b7860501e2001c09a834d069e510c71240078222012473e80d11caa05bc01c86070c121e7c3d287ab235a116422e8e7b2a36114a002c0d11caa05bc0028807000e143471240118c16182401f93f2800f009473e84f70072095c0688e5502de001c6d480470ef647bc00287a500a204ac342868f0c0a182c304804306e2390c008834d026a043c0058113006637cc04c8d8d016a0a849d28c3f1d0a38cc18286d905c22b02008c0d102560dc472180471caa05bc01c86050c160ddca1b82311c663a141509430800f009473e84f7000a1e9412b805101a239540b780390c0a182c2b38e43000e389402185691be6044c09a834d06ee50dc1188e631c663a1415082c9140636348f78460800f00143d285671c86009473e84f704ae01440688e5502de00e41a79117026a37cc00380110ad21dec01f87d11b1a0a9c109456781a2395409583711c4a445c0e78df289ef03ac07a8da903863832002c0250faa0012191cda91c660bce13482f322fd00160128e7d04ae034472a816f00721be48d6804d1cf6001423984750e75001601c80251cfa095c0688e5502de46b40238da9009a39ec002878d1076181c304845109ba146c28c84a7064602d4a718d8c8647011c6d4804b1c660a8418b83231c85095e22c846908ba159c73f402581a2395409587070df200941b983711c860fc4600402584ae37cc08980d11caa05bc01281350f4e2024631839c88c3023c07780b4804b095c6f980d11caa318c0b7812b00721c1438386ff0c0a181c30586090df20d3c7128e6300860dc41179437004a08c41bb82c91c86021c74282a11c663634077804b291a1e2c3bf936308c239eca2391ec84af30040688e5502de04ac12b80f301da039c7218d8d1b520dc401f84f7009e075c2b48e231d06376c61b913c84af034472a816f0072181c30583ed07e2398c7388e4304de13dc1788e251b1a38cc1a781fb04ae0b7419282a10f1e4f12631c6050c0e09441328e8508fe198a600c5771c192e9e27b8e6281a303442f88e808aef17cc74040d1825600e438287070c1618240688e3300961f546008e4304aa3064706816d07de39c463182e11b52013c6918577007e025c5d380328aef348c60c80d11c66300472182550096326c01c8d8d19f615da691cc011c860344719803900961f5412a8c191c1a05b41f78e7118c60b840ea8da898c739f46318c9b0efe1e5c3fc82a119f6398c6c68fe51b5252b46f983bd07a533ee302860b05420a9c98d8e2498033004654ce0d183317d47404c01983236340688e330faa012c64d803902da30040d88e2504a6518a60cc8831cc507ce0d881f28fab39f407b80eb01e2390c6d48d8d017e398a068cc9b1cfa09ac8bf80d101ee03ac72182f31b51034606883831bb605943ea8039235a1ec4a4b40d184d645fc16e86050c1630643d887991952390c1798da924de03446c684dd09ca0b0473d8e2510ba097c7424ca98c0a096c712837706ba398a64dce7d08d2486439c8e7e98c71b6439a8e84986f154c30386090ab2157c73f8ca11cf530661c194971bb5280e02582590ef51f5602580491c660e0c6ed4781873a1f54109425784ae05cc0bb8e0d0bf639fa12bc397046a4cb4501825700961e046008e2528fe07ec92a4781846a1e02501c6050c0e11648e38e85243217dc5014c098c0a181c22c8461238e3a12230c459140611842b3c5671cf50dc638386f904de0dc4a4547818f0238341f680e71ce207646d44781872e1e0205fc097017d30061378e6297cb0fc470648299052461a5ecc0e701e6369a5cfc6bb0d822e7a4dec9bd00a61a1434783e723b226f638389bc975f01043058609013e04640194ba783b204a25b3c8e3287d2d8e6ec8de70c5e3772543ca871c1d2d2e5a5846d08d63a425a5d3111d392a36302860928592a1e701862f1c35280e233846d1cfd26f64db92dc93770d7ca1549b78336067c8b047cb8f9625560d881ad1b6524b66c48e63095e399248acd7f1c0a0a9c70048eb845a0d7416b486d85c2380a405c0091a3d2016136824e8f9748b46da47818e0e1f2a214c4c70851159e30386090ace114a265c7070c0e182c1c782f126591236a228e0086a7372ca148e5c841f1c94319413f81ba142a09dc6b90d7a341207ec0fd0e6a03f41d1949d073e0e841cb85d902761cdc004869b0d0a1a3c302867d0c0e508c69884cb145e28cc61d8a311a5628b47168e9d0e1e4d8435c820f119a232c9058893110a1fec30986c50db61b74207846517d21444186831b05aa04fc3198631046a10c4182848301f2022209fc6ef0e4a0d4c0b88780827718140048d2481fb123447180fd0c0e1814a0485d90e6621b42f885f50276391c71e8e051c8a05dc00480f508d21604432813f0cc60944139826d1c3e38bc01d9228827f176c2f886450d0a1a3423a85051009)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc42985191d0e36443c585031bee06c405b812721be36ac2ad85691bbd1e2e0d694e8827f00e401d8037027e35e22ebc5d7070650f2324c0e3060a51d404b95008acf00143028f9f004a001408b8a8d1d2e03d40ba8b4b1d1e01342b38d99006e0344a314567800a520408b40d1804a00140d881ad1ba203446ff45039b8e4d1c6fb41c18382001208bc005289a045a26bc6050c0e198a214c3631c3a389c2ad83831bad04fe6c083631b0d045e00286050c1219f408b868d09ad045e0128005027e045c07a8e92822f045c2148ea08a032c2c588843515f510a62b38605000a1c142818f9f004a524c09f811716963a646e58e8b007201342808dfb002215bc21486488a03181400285031f3e3a2c0268dcb00723a6409f8e930ace0094a49878b27024d8c28082591cba0e0c71c46498c0a181c58e864916351e2e6f1842923e5159e0028503286602043028f9f022e04fc0128ea10ace1df66fd81ab1b95159e0088137287a159c3be46498c924ce23bece9929262d2c6e580391cd20b24715825f2671140e2818147022e1f8a191c0510645140e28180048e5b03cc0768d848baf01340258e348acf10a4745450982e6396a23cc25122fe3872182c0f529410ad66ff8e971bce541474e94a71d1d023e37c873a804b00140478117004a0ad41828e6886bf0bcca4a43058d1e1c1c07d8503039206f41e685fb009e011437c873b07a20e941af8089016a175a15ac5f5011d0096012808f0bea36ba08bc8890009023e01280050c0a18246d0950b289a386c2848e0104be00ec02780451c2211ac23c94191c261df4702856701ee023c3e9872d1baa045c8b08097122a0e0c701830520e1023e12b8de90f163854302860928e210b46bf84a7011e0ad23bec6091c221df40788d7f0c0a51c470a479b87b6090a3bec50905e611e4701804b1c3638442358e0104be00ec3cd877d0fc2380c70d825f0c0a3e7c543930e8f375064709816b293511e670d8e1108d636d43cd8d7f01e21e9c3e8816f02e2381c23c8e128fa3142470082f31c06012c70d825f0076011430286090ef647bc3e88de90f5e54323e8c2f31c06013c3058609013e15a40198dd5021e46723d3ce110f3635fc0788db51c3611ac2848e0104be00ec02780450d1e19f4303860b0df23814339891505aa253c3d385691baa05943fc82dd1c16506439d83d5069a0e948f0824f1c051ebe253842c8f4f35fc3e58aa88f4b07541ca479ba9c6133470a45678df215d439d45098a121be4a0c873a8a13503c1ae8e0a838f0da4a1b40b58c161824027809700661c1438381c3037a04a2012c0050c0e009426e8e3f038e50cc23b80b4838f181c26e8e3f1c1e13942b34025804a071c002944d0c0a1824002950b01921a1434681c10a123a3c30286070f35071e01280c9000a1a1434686050c0e10c40e38889289a142474b879b96062c043238b048f1f1f843cd461d8c0a181c8e34567a89a38420e3c431004a0324342868d0a2214240e38005283210c430286090c3a542c2b3461d9c2610c43828dd50ade156c57e45678c0e2c0c37c8a8707061cea0e3c68d08621a1406485110a12009400285f50ace187457e8567038e178c214461d8e0a071ca0c856e8acf506474f84310e0a3a642b5855715f910a674c855b1bc50466297854e804b001408c80250852520470a44298c0a182437c8d7f0f96506470589bb2a161cea012c0250acd07063028f9e804b032400286850d1a181c09f80251c7e4bfc8754025800a070408c8025000a178c30e9477094e10a4075845d038e1464427884b0f5e1e4c88391031bf2374c00590e08a070214a194025800a04fc30e86050c121e3ca0c94711bf6140c25380248a071e9c7438e890f4a425428147a79d26441c3ce88530a063a623d2c0eb26291e3e302860928e23a7a30ec13f0c0e137471f80b58bd202d2214c13f099a3a4a0e0d477099a3a2a09fc6050c1211dc214411981920014342868d0c0e046409f81c10ace026420b850b1c7e02d42b380110e0a181c00286850d1a032404c84170a1638fc2b98213008a187430380051c7e5064286478d9d3e3a2c2af8de28c3b1a1434680c90a1627cc6e58e9f1d26378c45787b1037e26dc3cc8e7518d618742bbc3df01f9159e00285f50bae50ca05ac0b51d2a1394746450d9bca14342ab85591bb91436744855f1bc1070609f8119008e032400286850d1a1c1430286071c3236d401c81c10a16384471f80eb09ce383c87e94191c2615ac0b8855719d633b467886a30e1e48c4466920b0c26191c32491da842718143048099099a4a64a80401180a2047c00841c1951a385209fc1c10bb6385208cc00501a30464a198085028102d627384ed1d0d009630480050c0a10b2003d335016900167408007000a17c473e4005800a370c1098df3296a04fc2ed80d1000a370c12b8e830d0a1444346850b1cfe046401287050c0e18240a4856d08ae39ec27c885f0f56053a109c5db000a370c9b38e830bda39fc09f8ddb186e084c3da88690be239f427bc4690afd04fe002813f1b851186382805100aa15ba1b8c04f25510c8e08b9160860b0d348694257809e2eba118c6070c12520a109c115186e053209fc16701a34d9c6ed40259d0600146e180410d0a1a3430386090aa630dc2ab8ddb1cf6014422b813f22c1) (ReplayFast.packedGroup 6 0x32e002840f0d1a19f426894e31d2603ac6d740bf80ae025c0718005081e1a3433e9387004e0304034c5f509a101863d887b5106221a42bf80051d123a440348e9a80af025c04587050e0e181430581171bd20454068808b022e37a408a8113011637a404b803f01c6181430580bf1b4203a40488e050582052c700806100ae01541188471030202da030c60b017e181c17881e080af00140458e0f07fe386c02b8061007a380c54381fb002e1d9c41e87db0872032c11c41178116025c08b81351c21045e04580eb01ee368408b8e04826b130c70a41138116025c01392d71c29034670880eb01ee368470280bf1fca0b0409482a101a2022c70082f31c06017c1a6907126fe1f3a068d42b099502fe01f860b0c120dc205bc705016e15ba04bc097011602fc06885f90bd63852068c0f1011617ec70840bf812e03c40458705017e15bc2b685cb038217a470840bf812e022c06880bf026a06240898dd5032b17cc6f141899c2617cc74c4135800a103c346867d16f9044e07780e50116017c03180050c0a181c2fe8da11c0a383c0a582f307fe156c543843b198a34f441b841910be15ea05fc09701de0394078808b017d034604b80ef01ca03c40458231017f38446d5835f1c89025e0458d7f012e363c05f8d9101d603dc6bb835f1b0902fe2fc8231016f11c4a1d40979af602dc05f855f1af2044400283ff011635fc06884e3012e364205fc08b1afe365c05f81cb1aed02fe6cb808b1afe03ac2f38d90816f35ec0458d7f016e157c2ad8d970bc6364a05bc00507fe35ec05b8d9101d635dc12b8d7d022a02fc6cb84e301a102fe0758d770116072c6bf40b7811635fc04bc5f31b29022e031800501da039c05b809728ea35dc0a582f31b32360c09a8d8f07fe18bc0458d7b017e35f408a811308764dd4a204113826a363c2af855b1b2e177c6c940bf800a04d46c783ff04ae075c6bc8d970abe1ea4457408b81da025c05b9475029636640738d7705e6360c09a8d8f0c5e02fc0278569011502fe00286050c0e010c05f8a648117025c076808b1b1102fe3078d808117022c0208323012e03b405b80e71aee0bcc6c194750296366409a8d8f0c5e00141378d810c1e076434787070c0a181c6c583cd0486036c2bb8bfe811703b404b8d7d016e039c6bb82f31b0651d40a58d99026a363c317804f000a18143038d8904de3604307808b14ca5212045c09701da02dc0738d7705e6360c6c081fb000a51d40a58d991af2044c0d581351b1e18bc1ff805700c600f404580170ed220f43dd81db087210ec0cb85b91b2d025e05b80f5012e0c1405f8e6481a3017c03180d0812f039c04b85f11b5d06060c484ca826b13ec0e04097812e004405b81178e0e0bcc3d24097809e00fc04b9161016e0bcc0a5860b0c0a0b0402b80e30e0e045c0ca80e105ba22ec09a81c102b6043c002868d0e0a181c6e98dd71bb237745b192d703f60ffc84882430b5e06043ed41c18c0e182414a4135816e025c071819501c20b7408b804f007e458408782f30296182c30282c100be01846f38e3b1bfe38b41918dd10356070409a879f0fb20bfa0e0c60b0c0a0b0473088831cdd065604b8117038207640ca41c1a5ae378a0cac097009e00fc8b084fd03da056c0f24181800a00f4302860703f6183c3b381951aa1052e23f861c822f02dc04b804f007e458430586050582043c96b811681a303440a6414987fe10da08bc0b705e6017c03080e31c5638e40fd811701c20b74093c7df0295045e0a4805f00c6001426e84fd09f61e34745814d07fe03463d88831086d02de07980f517b21cb4722809725ae392a012c3e901c100160029419000a1814304950b000a045c302860928e20092032c6050c1651941608e1c804b02dc093825901a2023c012806501a202dc093825f011e094413181c100c20e0c0c041c18d1e181433e860b1c3e23aca0741818c0e182c12782dd05e652746db8d811bae368c93790bd292d0196032806104a218143058db91b0638740d8940f045a0d341508180824f034405b808f022e3744093940f06ba39ba0c0d3490f8d049e0308025000a387423c8e2d05ba096c1c18e511bce0bcca4b8db10f6247d43cc8dff24de084c6cc40d1816e023c0028117151a0094302860928e20d8c0c08f9f1c3a4d1c1c181270382366406882b483830d8c70e838300c2097c6c084291bae37ac0d691f2824f3a7412f8e28816f023c0028117151a2d2c01286050c1202dc748812728e206046c993471bf249649b38de0824f02dc0e08e89004a001408b8a8d1d2203d474e86050c12524c6e4803926c61f2421684cd024e364a09fc77b23de1e2a05bc0050c0a18243d78005022e2a340128649022e00145468b4b011e159c0e080b70bae00940ba83970f4e1f4409f81f30ef601ac8f788530f16140c6e294791be9140e54687d306c60604a198503268e0204043851d09ca37ac6cf86d91bde0cb4179832b054237b416e927e8fa7371c6d984e509c6366c0eb8dce83e7175c0128175072e04fc035885303e51f46a4080048f4f045c0028a8d1696023c0e085d7004a05d43028609007201ac3bf88530f92049ca3881f3800a2a346c88d8f29ae176c6cb412783e6009205bc5d7004a05d41cb8005151a01143028609286610b40398085099a51d409f877b00d6)) (q (ReplayFast.packedGroup 6 0x18a4315865703121a644a58953173e1c8415a41f381c6010c02281f3051a229c84682f30e3618a432b8a790e420a52179c1f314d50a360f98a6b01c6010c022871b0c522a1432282f083e7010c02290ad119a224c44281f30e3618ac357828c83e742b4462908d119a2214071807700ea01e403d8a6705e219140f9428d8d0619ec15080e300ea010c0228079065a1ad438d86290cae1914178828d14ea0f5c912884885e31aec8b542b5804249e20c4c043008a06220f0c6450c8e0782153d21b05420f5214ac07900ee01d403d802101c61d6435d8a84803f01e403b807500f6008407188cd118a221484691bb052a007c35d8bc3264625041eb828f237d007e00f933100f201dc03a807b0042038c52087230eba0f5c1ed81ff13710a560718a3d178629d212bd21b00f201dc03a807b0042038c4c48a2b04ae24fc85688cd118a482c84691bb144605fc9ae8c77143d095e515921b13121c4c03c807700ea01ec01080e3051e289c35d869d0e9649e446688c50e4222148468a2304721d7a128c02126ba46ec53a423987ae46fa118c0191471084e245925a83ff0a64a2741f3804246ec9ae8a6483c34d7453c41db8c0247e20ebd4050b29072e794836b1f3506567ee95331e51062638d929081c7002451740b59d5a3c8c0d68f1a811b05cc7a4406981be13246184007811a0394003926e8043038c0448069145e065403480e30112008405a8a1b0b76285a05ac0df07d2007c2db8c170312114a010c19501be0fa407180890b6e0084a6c892f016a076a0cac06901c602240eb93550b6e038c044801f07d207840b081952256072c22841e183ae01a4071808913d616fc50b41d780d2038c517808880d301a40eb85b70b0a06520edc0190351075e071808900d200641f485b70042536406f892f016a06a20e5d35d049a1ce41c9419582c215b490087092a7901a6071808900d206540e583e9003e16dc0ed89e313ae16ec2df89d5139a305c06f845326ba09343228c310432486c13d828f061a26140eb893883b7038c0448069032a072c00f81e12662113c0ed866303e607fc10985bf13fa191c50042139512191c53f41ff83fe283c53f8a5d086a16cc83941ff8e2a00fc02285bf13ea27f450084990b661b0426c86b3140e24ec8ff9155054e3b9a0f9ca710b7e27e20f0c3e901c6022400f85b701be12540f041cb87d2007c4e98a3903964d7412693310c8a30c406f921b04f60a3c10c898b12820c340ebc7e92355072e5208a391492007c2db8453147a1b0433186470396125420a41cb948200fc02281db13de28d424c85b3042a13644d586b3148a250485c84e920e5065603480e3011206540c089d2832b038c044806907d2007c2db81cb0b7e065400f8043008a1c6c31586810d5e10544e641cb93c6060635781ca80d30fa40718089003e16dc01094d900d2075c0c080df093e078620a8189849a06220c0c1e1149227bc5208a450d521b1c02180450a26460c0c088cc83c3007c2279331094e01040f08a0f14fe10d42958a890a263da490d844683c3007400f85bf13fa281c187871101fe460c46583e1065e231c1ed89a083af075c0ed8a5d146a16fc4fa41db83b616ec2dc8a0e83b7078452441d78b6e05fc00f84150d02072e38d880c80d30fa40718089003e16dc0e5845300d2076c0eb86d101be458c2648307090a0c340f985bb149a294436087f714a507ce2db85070a2228e451e84190d4a1c549dc86471481075e0ed80e30112072c03481d7146a07862de89ee83b716dc07180890396007c2298c1703ae28e420c8a3d147227bc25380450a56198c520851320cd075e0718089039601a400f8453008a16fc29789fd13f2106438a8a010cc6191c8308557241101a600f84530b6e292453f8a6f083201a452e8c17141e10d450784a7008a14ac544851320b901a638a86a5083216dc24585b9141e037c283851100d22a220e5c3e9003e0656126933101be06266188219051e0cb20c0c71b110a4f4c31441358e3a0cec9f54117807e01140ff40ff8d3a1d22071c5b7009e01540718117142643441f480fe822f015484185b701c62a043018053009e014436183e904320e4c0f493ef22720c341cb81ed149616e453081a313961d0c519852f022642644f38a950d521c443a588cd1196234487788430eee0eac1f9411380a60144384839481ff014c02786950d120c2a071c0552106014c02780510b6e038c07f83e9043207a49f7830d03da045c4ff89f30b7627dc0d181131345045e0f685bf0b7a28fc51b81a3135e044e1ed882881ff015402980510b6e15cc38483e90729038e02a8053009e16dc36884c928cd03868d88f150659032e07f80ca81a309b423a86390cc502fe0cd834b25b9028627d80bf01c218ec24d80a10d2d032e23884fb0a5502fe07f847109f652dc22840b5a16217440b0933b01be44a204bcadf26d62b92034c6472771018e2de92ea80c32b7c0048ae70e3a2b1c5749361118a423456f86fb00c22b8445b915b0e462b8c56e89c725c22ac2030c6fb27a1017e02f906509ca417a02fc4ed09ce417202bc08b00ae375404b8005081e1a3433e81951bbe03ac6ce806929c5015e02b85fd00ae025c05f805f007e02d202fc057012e032c02f80630d0a1a3438286070c1217bc2ee906b0a16115c2868061029d) (ReplayFast.packedGroup 6 0x1cac30f418383064d920d2c39f0e3a0d0c9608373079e30fa0c4c019034a4faa0c0c6bd110a211c2898ede829b121c35e84ee825f1a8413e83130559045e015802f0351038e38e83cf06dd02e60b5814c816315443738548814320548e2877511a21664334874e80f704244ce854280f3113c11184530c6e142a03ac71123a64fda02fc0930fd6233496740458fd6010e466874e808349cc9b040198032038a01fc5370b3100d602f8f0d1e1e138c785401f8e8219e200ec69b07ba1b248db9151230d006601a801f00ea00fc021807900320cac0208eba803300645428315003900d601a804180322a1400e801f00ea010403c832b07ba0c540508f39145601140208f3b00f63cfc2328f410bea17c42ed8f1f1e7a3d0c25784f51dd6075449281ad1e31028600c80a1243626640998a2a81430064492407b807e010c02287330bda1ca42fb862909b629ac88789de806b0064492807b00322a14474801d003e01d401f8035008a01e419583dd062a3b2c05082a712a6062453586110c1e207c76888a711661cd4399908d0eee3b1c766914b07f209740b784650e4607c499c40a1807e3b2203dc019150a007400f8075008200fc03c832b062a3aaa03bc3311931018e2d181a8803b007c4bb8019803e07cc35d801d00c6028403b801912c6486c4ab801f126642b446688850fd6482c470807500f20c9c34e8041007e00d40218317250e0b9410d8645050609fc0c0896d0422427486b8ebb1e56104ca75812f01710066050834303e60074031801927aa0e5c7a388d107ba0c5491340198142007403181f30d76006418991550c8a02c497e8117030201ec52688b70461060602180450fd9045e00c81f30d3a1aec189801d00c602847a388cd110a1b7c288803f008a045a058c1f30d3a1aec00c8313003a018c0508f47119a221436f8511007e0114058898d022f126426a8683133902c64c480a1003e22dc058898a803307cc00e80a100ee24d400c937311ad006600e80a100ee06044a180191282456c08b893a803300640504181803a028403b893f003e22dc05889408143007403181f30d3a084c12b80a1246a24da050c257003a07cc34e8251134e028424c8495136208e44d040a183e6007403186bb1e8e233444281810d3a095c15a8251136a269c359801f00ea00fc021804509aa144436d86df0c8a191c186824305aa181c349868b11f218fc31e813301420bcc171926d0dda1bbc933860f06e90bce0208043008a3ba43078eee856b095c90d898311a626220c0c18100390a56186915484af007c12b921b12ad095e00f895903e64d8446290cb0662007410989330d6601d401f804300f2095c1d9827b0959095e00f8f98842707cc34e86bb003e084c4ac82811f32448a10dc01f0086011436e923f0c8a1fb44b64213803a018c0f9869d0d76010c0228c4d0626486c4c1874b25fa23344da88850d5e4dec31340638e1a1c443878063143d01ee4c492fd143d01de00f8075007e010c03c86b3052612b200ec01d07ba095c0f9801f243601dc4c2807b11ae452c39180b113a501ee9b981f280ef486c03b88d70ede460ca01898880ef007412b81f30d3a1aec39f914b230e1b8c375872300ee285c51e821300f628d2109c99d0d160a4c3eb894080f7460c466848b25b622640c693c080ef006412b401da436007c4ae82570162007c4ab81f312c61a7403b8075003a011403c807b04262594297899d11e61a0c1499267043610644b64257803e095c4ae89592436255c7cc833103e6007c4b19183118a432c388869d25a61d249e4893312e225940c4896d25e2193c400895e84af07cc34e825104ae0f740f989a72306231484688cd110a1c4434e87492296090c39189ab062a0aec84d8645258e268212bc1f30d3a267c128c3df04a1084e0f986bb003e2594109896884a30a14a6e41f383e6289a11cc7110b7a4c320f9c01f12e64afc462908d2196271c3918a41243626540f980b1137107ce1ef88b4803f486c00f406380860114357862a803f018c11c801f12a5018e00f81f300c62a120f0d08f0ebd018e07186bb00f201dc03a807b0042018c453908d0eb2094499140638d36038c03c807700ea01ec010828f04ae00fc02181e1051a43c418682d50d66277c88a85131102281c435908d21c60a548dd8a570e4629e48b78a44803f08e40f99231056a0a3c462908d119a2214351825701c601dc03a807900f6008400f91bb05e629d49ae91a10c8a018c32790e913b50bce071807900ee01d403d802123761aec99183d707b646fc00c8242856b07cc11c9231118a4234071807700ea01e403d832d129a00848dd932312960f6c15a893680c7095c38a80e314a6018c500428d8d761b72128c72307b6291408489c0847308e40f98211051a095c12892e315090ad614c83e3271d0946071807700ea01e403d88cd118a482c84691ab0c8a0942146c2a104ae01d40208043008a01e418b832d1fd23cac2a28fed0bda3faa11cc99903e6265412b87152472233444280e30d764f1c94391c9132507ce12b80e3008601140f9898f0e3618a40c48999132a191449a87110d764a1a0f9c1f3051a2514533828f14d6038c35d807700ea01e403d93610d3a23344628885211a00848dd875f04722992146c2570e32038c03b80750086011403c807b0e36))) (q (q (ReplayFast.packedGroup 6 0x289401b803d00721a743a788cd118a233c420908d0f8206dc0c685c927d2273c25c8611096612144f4851122ba428450a8a2d12c21c944e340018006000402c805d006e00f401c8711257e232c46788570f8220440588119036e15fc42f87b703323d9400440e381c62a0c5148585148614bc2ba8043007a00e410789510426236c46c920b10ae054c2a68a690e32265c39992a48427161452185690085083e5218043062e00dc01d820f0ad1038e021837501c628a2107c8db0fd60aaa071ca8f01c629a41078a830d821c8401e81530c8e1a6c00e888110fa25d4846885111561b44147918722ce1b741eb8f34841f29a438a803b007a2544353861910fa22ac9e38a8281c7083c5218a8f0d821c84301803d000a084c09a87e3073e295432285311506185c4a88627045208d40718923109226fc44783db0322548230bd16b114e530430b42138e362a3c39f89970e32084c9948a550a620acc42a87850662185a109c923006e00e44ee821314aa4b540c88617821226fa109c03d000a00e43a295250a72221ca7682131e9d083e54786c1007a00e42b488db11b2482c449888510ae1fec541815314d2185c322820f22d608d44a88627132e1c6408c4627873e0cec114839126ce04fa30bc71b007600e43f1873b132e0e5c31741538e2a054a2b4ca8f11ce46ec2dd918714aa0f6c1d789be86eb281402186170ad2290c1ba803b00721f8c4cb86270e361cec1cb8a8f22b623643fd8a290c5f1c641ab462794d2191c54145699506010c5028a8f0e4215a446d88d7108245dc25a89dd265228a445f8a54896b00dc01e84870d3e144c25a461780862814547872109fa290c2b488db112622b421885cd02c215f22b4d285267a29521bac56914d2191450280430c2e22044288ffb148617340b0837508ea15f230bc645007600f430b87151451178e0fa81f7011115a63228a050086197c5478375148613f67fd916522b50dd62e6816124010d6e01d803919a5010e0218a76856714c4408404380862524355891b006e00ec2f1874b119a1fac159827d12de0a0412188cf0f8200e48b481b682f31d3c89291b88087010c12185df14c6492c4c88713007600f401c92a106ea232c37a88570a9e2882070c6a90e96233442086108087010c4b783d9050a15a44fd86cb01c223143ad8a7c81c34afc5104043807600e427e824300862644389833106e9010e27e82430ad227ec0218a4f091e246c01b8039032206dc3de87c310d623442cc80bd8dce1d32021c4fd0486177c53185691e2a38fc07085c904521ac414789fb007a29cc34e817905aa0d6c05e89d9008604421adc56913f61af401e800511921a249a78a7d144214e41ed8711147616fc1b9417984524a9438e88e5007a001401b803b007209dc16183211d863aa475f844f06b64fac76085571475038611492a5051e239401d8039274e09dc19080e11e5e3fc422781791fe61b847be855b1475177e3519231240a177a27ec4fd297a264227ec03700724a8446787c125ea06340db891a89331acc3a284990b664c0c27e4611806e00f49ec40439082010a2b4c56914e517ce38885311022215c87a45df807600f438786188ad3246c2b489d90c22293c34e8037007a00e43a788cb119e215c3e081b7031a4c7c510852d0e22153a2b4c03d000a189c12185df149e1d1434e85f312924e4c2b4896e8be700dc01d85f28c4f189c46685e31e8d189e2f187eb2416125434e803d000a00ec30c8a630d5e0c4c4b782af1292492c4c8869d007600f401c8a211236499c37a8374855f00dc01d82ae8c231a7401b803d091612e442088cd0e96178e3888a208bbf29cc2ef85e312dd17ce14082b30fd623349718a208bc729cc34e8037007a27144ec848b0e9e456425c45df8d3a15a61288a7c803300642b445d7803226f22e8c01911d90d9e00c836688230064208429f80320a7a2d7c01927b915ee00c92968aef00648d4456780324fb22a8c0191ebd152600c8b388a4f006486645218032314a28ec01918b1140e00c897c875f00641d741cd803207321e4c019079113f600c94f889d30064a9544e58032149a1a0c01906810c0600c830089af0064a68412180320482210c0190841133600c94108997006495c44c9803245ca261c019218112b600c930a893700649204497803242ea23cc0191ed5113e00c8f6c888f0064452443b8032421a21cc019211110de00c91888853006424b43ff803245821f9c01911a90efe00c90e6806700640194089803202221b1c6c906c50ef61de83d0830f00640c343aba3d216521c1c53f0a72115a1b9d13b1e8d0ca61ec832886e31aa464542a78e3a0a9a1b7c74111390dae35283be86c71c8c3d9435f8e224c32196c71d25990a0e34d8282864f509400243238e02060a0a6c51302990c4e3a39220861f11fc26b4305892a148217fc7111845052622d814881c70cf407141ff87c607fa17dc5d5182d0bce38e82fa856b1c741b742a786765222141c6b9236d09fe38e90d884af1a849df416580a64a2a088c69f20d1003e0b281110abe003ca3042318ede429c19892a70cd60eca10dc723106504e68e593e909324ca472091cf08e211cc87d84db0bfe1acc09c413f8e3a0dca067c037027d003e3cc8831019e003c21b42138e1642dc19d83d08423037c368921483e7) (ReplayFast.packedGroup 6 0x1f2e18a81de83971f2c0e547ed8cba02223f4c2290c211f9622485488fc318e41c847df8e120e423eecfbb1e6e06c476447db9db206b47d447d78fae3f023e3c7c71fb11f5e76781b11e81134633e868d09a11f561f58fba82531c1c38281288fa751ec705436da20a0db4383823c8fa30f241e842b7858a0ada3e5ceb31e3a06b475747c9a1f2107a3e3cedd03623d6a3dec7cb1afe25546bc81ab1af91ece3d98fd085b319f434782d881a7034c06047bb8d024a6a3dbc67b18cd0ae615c929487db0fb41f583f11fb50fb680f83ed1f8504ee35d813a847b0b3411e437b8d024422183c37b0e161a3c18343ff84c2096c7964307860e45fa094c12907fd1ebe02487ae8f671ecc81747a581e61e92074c0e90f491ed612d82611f6903a607b80e88f670fc480747af8096011c77947a980a609a404447a7808e3bda046c7410119039e21b90d081cb039c07280f101d63a92072ceb701ca3bfa073c0ed01ea039c75347a59f7e3bec782479f862e0c545a247998d9e45b2074c0e91dfd1e3635886238e36188a3c5c67d0d1a1352157c2af200a13b612d8fee855f09741308fec816b3ac405a400d85c20032007c4ed001d004e43085450016004c1574789835250e40194785a5da110c12580890c7e09e41c6477b8e324b623b4c71d0c0e4d323b3c42922991d7630286b10d2d1d5614091228e8305c40ba81771e411cb639e8bb484370cc4389821a85df49d446282ee8ac747441fb816702ea158a386c7150e322b4237ac75100651b2e9bc85768d871aec80c46ad80a2014c1c946a7a7de07ac0f280fb011109b6029826d0111075e0c8939103ad1a960998f1a8d2b149429180888d2716ec2de8afc8ccb19947e646158e2a185233ccedb1eb206c47eb46558ab20eaa01dc03d007600dc75e462f832235c200fc2810d5a007a307c60f08ce195230cc62f16be0f9430c462f97022e6c30c8b9d07d2234c5a3461997362e743178b970cf218648c34679973a19e41ed8b5e8c5f19e45af8b9d07b62e7433c8b5f154a18bc5c7894707a62e04469903f168e16cc2f8829716d640ec5cc851316f119e633c8b9b0e222e0233ccb9b068619e4552869316a20f545c08e7729651a4e9ce93670c9119e65ce83dd02122d1c5c388c724f62e3a332d4cb1e9919268008c3f0c2118be0c8862f0b7616f45c38b790c9220548e2877511a22e043888c1c8c93251c3248187168d192614283df076d18be3178775119e0bba317c191256a2e0230cc8d70ede4afc5c0436789460d9a30bc30d03c1184619d839f027d17ce1058397056912ae35d8281062e0f6ca6082b32656229c25545df8e320cc49e4456984e609e409f454d882a0fa434a8437048e30c2295c6c100b112ee93a88c483b70cc40ed4297849a0a5a25cc3db229242a4927435d8d821aec602422b86ba08aa0bec29102f9126e024878908be485a1e3c69f110a12ac44c43ab82d615fc90180b886eb122c63842afa9d612bc9b84197822a065a14dc6050e361c2a063c7230e4204246a387230e4204241f28343039a126c3a386e30dda031c1499171133a0f3414d8d35031a0eac2de82670e9a1d546768cc5119a23149c9912110d60abc5f78599062a225c33b82e902870e5c11a94cc818f1c84391810907ca126c1a186e3171248e446688c511a24484846877702864bd45f786c923360c443af81ed018e327a0a1c6e302121c843918b8924722334890849b02860f94376818d034634d41ea83ab0b7a099c800875519da331411a89c5241a2fba0a1c10907ca0d0c91183c72262427c99b83c503362fbc5c48375163a466c328814303623d32259d4d302661ff224dc75706861c8c39081091a8e0f745f792f5118e063469a83ab8dc61bb41d5437585321a0c38e939d20024d9c8c081a485df1d3c3a686650dc61de214dc1091881049e35882ee801b09543ee8797019a002c0068126852f1b34321844901be0fa4185829b052e1524019815b2a79075e0c888dd102a0ed437a81d686b71bd41da435587d240020ebc1d7076e1bbca5842b385021aec18b87e527610abe0848d4484cf122c9f092068427064405e420f850a1afc18a869d2546204c466912f03b31ba47a340e187b203820ccc2671e4902f6a9b91c50142234405e411981ba1522071c6cd22da4614226816104961d4424d857281c312ec142873d0d3a1afc18a874f119a23144689121110a2264865877703be0ba440c881f2a6e0fe41fa80eb09c2096470440c781920fd41738397046a0e440ec838c81631d048f84043818a031c01392ca80071a84157400181c600040018042808b1b0475a40438be62892001c04300061a7435c803b0072011438993610bbe233446588c5143a224c44287fb211a1c6c1ab835506b60e5c19786ef134a02c4322881f0c66258411a83e3071902c639d8585142a3ad451640458d3a00dc01d80b1062e011415540b18006261c49e890700061a7401b80390bbe1d3c50e88cf24961f044d28191036d000e388800305650176082852a80b30f6c8a488d7214e1dbc3a686e92169000607180430002241c489871100b224042e3849f12561c8436092bf119a232c462889310ae423440889c722923d9447883d711ee0a6494640598e2200f401c80e111fa4ca4486891f0232000e34e92648003038c02180011432)) (q (ReplayFast.packedGroup 6 0xaa45d182291ad2445486a864526ba302a0c7c3db0b921c8c35d914b11b6235c46f87eb214e1ddc8ba818f0912100c9f48139031a12e4a9b83b704f6420c5a48bb312f2140c10e91ae891316fc39183db2296237c3bb88d910b6236c4428847108219b4243869f0a2612d40c0814d2136272444d90f109e61b3c18c831b051603345f387970a5e158c9b144038e460f6c8a588db0e8a181c65f8b6f0a5e177c610871d09122f3c367828f0806334438a8675065e26143854489a2421aec1ed866d224e226c11a86272399063e39183db2296236c3f588df0eee235c85391750e8a282c6728b7b0bbe30b40c793b70a05063e1ed914b11b61fac46f877711ae429c8ba8b7b19ca482c659818f0d9e0a3c201929d19f9063e34f8a0514120f6c8a588df0eee235c85388db110a19b44b68bdd066e0ce418a88192a6e431440f83f907ea145c28a818f091209940f790e491370f6c4429121050a0c5440c90c509c2077a317c62f11351d5697b87549137226c497cc73125e320244dc89b12ea0f5c35d869d0e460f744be85bf24f21c444b4817f177525f64be8bb892eb0f5c35d869d101e23344628885211a456c4ba83dd177246fc9ae828f0c8a4a1c5ab480fa6c23e5c60947559d6a456c636462f8c5e1c8c1ed8977101e1d5468d8cf50d8e4ab23aac69d0d7649b43aa87110e1e2dfc1148d16901f17243918971130e16fc8ad880f11ae06343b793e9257e4b3c65e49878e8a181c67188d311e22f6c4c2c53f266125f612690008953354c114c229095125de39181910b76436a317c97d07b618bc391897722b6235c3b7823113074afc619497d87a21724391897d07ae25dc2df8fcf101e235c0c6876f04624fa495f92cf183d25f61ed8723208216fc4bbc9750f5a0cc436192ad184925d638887131849251e2dc894680ef312c03b8bfa92e725c43d68c990e262ec24b8c92b229525be3b7939e8c5f1c8c0c8862f0b76425c36140d78d9e035a4b6cd0b19322f724b4c7110e1e31f2107c3d9041d0d6e1ad951e92cb11ac9b449638eea233c9674961a2ae2104466939e92bf08d41f2900092bb103c3bd4959a27e228a4abc3e50acd255646b9177227e166a4a9c76f1119254632288428243044c090456783464fbc2b3494f8596207a4a6c3310e320f6c9e441818d3e06024a5c52f105d252614b854c928f064485949458a6e40724a1c247086d25061e992bc91374e7c39192b111891cb6389872c88ff226c33183bf08fe141a49fc09d1336092c2248526927b1c6c9d947e58d9a1c2c3f28504905f1c64417477d8efa385241ece15107a37ea49dd2f907a220c218fc0df063d24e61ed94210ebd0c7e368831f257524de0f3838103c524d61e883d3067e087409f478b8f163f5a266c70509990a7e2b3829f133924ce182808880f301e4283486d822e088c0e7809f0ba1133638384cd09bd18ee86386f288e7091404e42238a0e11cc41d81170446328431d850b0d0221b2497d29f22b524ae34e92f68f1740cc1f890148d5b1ab42e84039800a103c3c54037807200dc756492584ee1cea48fc47724f910f623b843c923711b4234907a922b4ff497285070d9a14fc31082f48fab3f343ea8fc492270d0488248e58cae0f22400c6b1100110b6217842d010e52e225fc16b097d1e8611e8149820a05243d044bf82ee3dd20b3c17302ce3e120a4d283097d02e67cd8fe11ef623947ef8fdd022a05249ba80b88f931edc3e448fd8e4e1c2a47cc105268123de1a2829a91e709341c948f18e3a4d320b4c1691ef123b6388870f0e2630d2444c6ab111123ae6948cd523c63592474c31729ed239e1ed887291cb3dec7ef855b1fc123864e38bbe905f0cc441748d58d7635c245cc69d0d7651f2452c6ab28f90ec61d888b88c330e9c45243798e560de221cc1a30871183e12f860e86fb0df439d41db8c32076c5a9467f9ec640d41a78ff489db2d740598c5e84ab19fc9c4841e81e7098c12d82551fc503be13084ec81db03b47e080ef1d7103b607980ed1d9d2326002803d00ae378c0248169022a48aa45ec04f00aa141a45dc24b006522d6a2b88be81af035c95d48b387b244ba452c3a5011122768bc874d118a21ac84688bc902f2b3456f8b11102e2ada444c6a30c31220609f83d490fb505ca63486d8d22107a16dc69d05b64e7a33fc67f0d22135242ac5b1094a14722e8c549071d0dce35d83728b5f07242e840a78b5e4d72046c16d0119018e053806289571a7c25541398b6604e2406c3dd23690406080880c845709c411542258cc2089200cc04f0031214635f92a289d30fa427440cf81da033a3c0c25d0f0120de6e688371c2d212e1218647193920f60d68d948ae71d3c3888c5686f749f4a768572832f1a34342850a812302440cb42a3907a0dec15147b58f6a3ecc12e8fb887db0fb4803903507de3f2a349c84b0d262bfc2df8b1890972c8c59585b91611210e8a59151051920f61bd82d50d16141241dc6090c0e1a343428ca2906f06ac6fe4833862a0c5c5a1431f86420c7c044438783ce0e1c0f148319eae3f540d58fa8815312840544225844a049a406d449270d201e1e983d1059204fa400c21f0c551ff69a081e282531a7434f8af6817702ec09486b3057a1a5a3d2c86d1b4103a63d280e88ff3144c58347db8fb63f523fbc27124d1) (q (ReplayFast.packedGroup 6 0x20fca66900104160e5c3c18c14819b1c447a388cd110a210434e80cc805300a4390852a82634acc66f40298b923514676813b0d3a343c95f88cd118a210444290cb07b60164a3e86ef17120ed40c693e9198a144c978811121e204c469e4017854e0f0401782a70bb202b4014869d002e05e4405401780021a7409d8d05142233e430187250a6e0644396939f014230bc46688cb118a1fac449885710d640742ca859906b619dc249849107ae0ee437483370672005c3b19001106a1f3c11a86350c66459c21985570c8a193467f841d254a085c2a38257170500a601482fc8273412c82385591f1100a64388009086a1724519896f108a223c9828ffb1a4a1914106814d1982426428181390a8200a43e8904a841b1c94301874501fa4c147fd8d250c8a0c2419d88f1073e4a943f1832304190c2651985c90e8a1a741e88c3b0e5a14b42aa909911ee330420885130bda17c482642fd8012339a153c02f054e0bf46538d071ade10d42df915b09fa2364322885b07b61c8c696912d0bbe15d43f18c5485fb0a9c017813b05fa31d41848425192d0c2663a8243086a16fc4e185c9237613f446d86451096211c0a68c652132140c9f4854100520f241aa42fd82760bf48ea87230eb2236c46b88df0fd6224c3bb90a722ee1c8c1ed86f322ea356c67b8b9309fa4c143228d55254a34744a58c4a85fb0c242df915b11b6235c46f87eb108e224c853877705fa10d427e93050ee6053432282350b92100c194904b07a24a942948cd114da140a201c3d3209604e45b783db22e90ca687581390f1a334217ec30922b6237c3bb88d7214e236c3f583db22ea2e841ed8a7b0b921d1469485df18a21c741cf833b099a1c2c1948d650fd2189c1129277221644043ae922305fa1b4a194c3db1a52177c628915b11be1ddc46c885b0e4616fc2978563174219b453d88db24161724306869b0e2a226c9e48c07066e0fa49c290350a061e0447543098e460f6c8a588db11ae237c3f590a70eee45d45bd83db1a0633942ef8c2d06124c24a5782352002189c1f48cfd003a1c7a184c6450c8e4a9467e42a7805e0ca412182a70d820c2464a842518e50c26360869d0ea90a9e017832904861b04391892f0d3a0a9c2df843522b613f493c88d90c8a1b9c388871310b6304c1848560854f1a7412186c10e4631a438892bf255a49e446688cb07ae224c42b83e1065e488c2018c11073e4004153823507a621248b386451cd5100e634852f0e8a090c1a6813307a2051c2a58557115a3d443238383053631ba194c02f06361c8c1ed83290d8e0162194cce31a021b04956431b8e4606061ed8970805f00bc0c0831b192234ec0c88cf3091e353c6a6869d00ea345218dc31b1a724754194436191ae45dc95b8d128653323c67888b51a250c6e18d8d37113a33ba18dc69d0636321c8bd8c6a86371a7412883190d761a741f4824d02fe4004476874b119a221440e827b26490c6634e8bd522f62faa0c0c1810493002468a4181830209246a542a9998e1a7c289811106d643c420780bd1a8109266898c8f148e33c42e483db0552092466342a98d8e1a7c4e4827b050a4e545f986450cae0fa49c78d41061a11ba0c0c1811a221c4467786c7191a17241ed805911a61bbc5f8911d26ba420c998818d0cb6473c20385b0831f09ec40e41818b92063c4d7818104934264281813927d21c2412594cd0e6a19020c0cc79257e233444288410e2231ac62e851325e2455c1b88c8902fe06020c7c6bb0d3a172412883db28fa448c4b8827b0dc61bbc7a39261119a0634420888527d220740c0c69d17aa2d0c5f08bcd0a264bc408890f117da04c620780bc819b144c978811122ae43c4644840f017a2d6a017c18f005e0f0205ec6450f1900be01780ad80123212017c0ad005e02f46b081910b7246e486e87752a7e233c60692310b8502f634e86bd02f2296c52f8d1f1f2e03844668bfd110a4d741f491bf0c8a0a3c9e7402f815a342467c869d0a6e064405e874f17be23141f49331049a21ac800802f022e16541e88145185e1a943e640ad8b920aa42ec85c90d7a02b41b08139001217249f481a12132150434e8a2d1466140c1248be907b20ca49798d2511ca30ea056c6bd0d3a4b3c28988cd05b62104442831502221b6c2078645015a060433d86cf0c462fa49788c02815b4b3c466884102221af434e8513110a1b6c2338645090e12dc05684b505b60c6c18a8319108e18b49de852f25e2194c44a887b0f260334278804d0aae01ac098857286c31a7466089e513c23e5c07088cd17a222149ae83e9237e1914147916b16e10aa66738d09142228340708bdf26ba05fc841864519fe04e43278cb4831f18bc391818f138631d46538c830d8e16fc3ac88db11ae22148bb88bf192e17241548c65213216cc28193e90272150429f802904922f1c4e1835511ca0d82124c6cf0492190a1b0cb6103da327434d8819103e144432285ff10fa18f21aacc8307a2306ca28925c8553221434f8513030220643678bc6831f1c8c0c783db05523f3c46d88d711be1fac8bb90a70eee251c1b08d1d1abe252c6259175172608a46aa869b11362fec1268354855321cc67b418f8b920f6c0c78d071a5a456c2ef88db11ae315485382a919b242649f4853f031a54dc9988c0a8553482c363866d090e) (ReplayFast.packedGroup 6 0x147c2da811f07b20904292820d0d9a45b42e784dd078207e423c8089065624f40b181571056062c03b833b0fc604f41c886390ea203040d480ed111602e43ed83f106d240a48128f831f420abc01d849a80ef0f4403b814484831b348b681f909ad048e09182178d9a45b40fc85e3041b110c32d899a8247067436685cf024617fc2da849520420c1490980dd0782110c22486cd22da07e423c854901120cac911815707ae0e4431c857b0fc60f4403bc07717e6352c18a801480ef1c8c439807682470674366916d0c0e173c0fc844f01b24de4285853508921a4425085490e52107c38581e302464f8a0cec6cd22da083c291820d0bc60672106c6cd22da173c10b85f1082106762e7820f0a4a147c2918241093e1b348b6847903f224f4044842f02ae062c0ce80dd09f64bb41f9841104261684206419d893e1d14366916d0a1e078c224819d034251442a4820c84831b348b685cf0bd6135c20882178cba090404e42138a4e0fca107c6cd093e173c282844308924ff406c80dd22da11e42a481f9089e02240ab8213072218e417a41f98cba11ca050c3e901be4f9c0f380a103d101160fc8c0f180e2fcc5fd863b008907e609881f91ae654fc6b68d751026221414141f9850a48dc85f87c48263358c6aa8d5f003a356a058c11f07b204c4a9f91c50162237c6a391871a9d04c608f83d91ac6357c66690bf00ee0c5434f89510fc5047e6078bf311ce2fea058c8150eea064482b894519b900be14283d90f95007e00b801f015a00bc6408c8d0e2222dc3918803192a029c5e2402f8b9e1a7435d802f0486180c390811f135e31e438892bf255a200c46683d7177a224c06f89c518ba029c64392db0162063413d81eb18624a340ad8942823f00bc12187210d7604c49cf88cd11962314449908d22963ad408f83d7136631ec4e283e10b6a0cbc911833916ba0f4c27688e882631a743a7802f04861c84462908d22960f5c46587450002173c05389c712b62eec1f0832f244604c446588c5211a1c844e38bbb07c214bc8d388cd11264b1435d869d07a2051c5d4813324ce0ccc2b98f5708ca15e42ab85f50c62313c791864d046e07c4a0941318e3a0e7c80084cd06ca446c09f832d1e4900be35d869d09ba1b34089802f0dc61c8c4d489ad177a3d1c1ee8315119a234442882db22aa44843bb828708d619141fa83f9013a09940f881ef046a1db43b282e6805f044c35d802f125604c2017c6070b9e1d1424f802f101e0cec47885410a7e0832017c8c5211a452c1eb86cd22da173c1098709005e1ffc208893f04965242017c5cf0bea168401741818e4616ec29b82ee8263047c4e38bbc823f1c8c75a88e080d308d421880688143045c08f854c805f07940ab931f0a7e1b349f3931f03ce1c242a080dd01b21e14019401f802e02840178001026227141f480a7030235345258d3b1a92332410b86030d724b3c00f9223119a23145c6889310d60ce4376901c83033d940c086e30e42331419b8d34830306042958d4482630c24153872117de04c4687402f802e0284366811303f200bc1078bf502fa2faa017c02f1a6d07e600b81130d9a02842e784dd0b1e1d1424f8213055214b438485410a7e0f6c10682970dc61bbc0fc8bf1026234420fcc3db0d3a083c1b98be117561704933813303f215cc43b84650736218c2bf429792e225cc1988c428143005c0508323138a029c14b86ed0dc61c8c3928d5d19ae0cde0c88266852f029c4e280a1066e0d1c6b0829719b50d1e00489c50d3a0d1c29b874f118a21ac80e8cc0868f029c1f489c51aba298466786b9042e4b3c91188cd0fd6224c19c94a317290ce606f85cf063e0a3c2918c310a0e08d481b433787b625dc0c0852b1ab10c8e0008322865308d4800432386121c8c1534309801234bc5f48a3101c10a9e1ae805881431b3408982a706121b8c3778723014230345fe869d1e8e064437288c50cee21ac01f430982261b3418482a881430a1410783d901423582184c3db043625c44bb8c4917f2094409686a309522e42153c1130d9a173c3a2849f04261c242a0853f0552083439182a6841b1b348b68607073e08340c193670fc60e4431c824b0de90aa60048d2f041e2fa2153c3db043625c461c88d317610a5e29b89632039085e05383e90b9e0d1c1a2854d086e045c85085fd2735044e3cc8296814f0fa42e792e10e12150429f8113014e1532109c49f0e8a1b348b686070b9e4c7c85781a1127e17c439387e4814314dc0c880a1076d0836960861105720f4a100d457078624e20bec1911eca0f6c05088c1224a0d6a09dc603218904c64698008805f084c5f84029846a05f200bc0170492005c017802919e2351c09891d5191e46ec1b08d388263352c64785c9217e0f6c8a588d7214e04c4335869f198e1fd49f44131991e344c6a38603217e291c67883db2296236c46b88df10821fac442889b214e1ddc5f9917507d22e2c15485b30a0640fc9c283d08053005c0178028819b231484691bb119a221444987210c62138c8784029805203346468c6b053a321a066c029019a33bc6a286c70e420162066c13b019a1c84098889d25663432066cd35113a33b2014c5c90052323463589af04861a7463c87111e8e1d2446583d70ff6033462e90990a064fa4384871104861c841008bbd048e))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc34e86bb07ca0d0c8cc913122be06340cd80c5063202e48df8cdf0066031c2988075255a04cc93384b30a960ff424981b3066a0ccc0ba84650b2e15fa062c69d254223443bb88cd110a1c4c44e83dd10060c5440c881f112e0fe4376846b01ea05cc1cc8267264102ae05583d5018a03b46b1811f9726357c18b83e5213e2fec08cc32507ba4022076c0c51016046436380ed169e30f435587230b7e49e43888c3281db047c84f80ec823f1c4c91c9361172104666748b770e4604b484f8bd6818b17240d1821521863cc42a880c50bea3d1405a40cd83461542055c293015626746b18cf71a7247540668ccd1a72456c46d88930d8e29641498d5f02322fec2eb80bf07ce0d0c8cc909f22be02e43b380330d9e356c27e93050c8a047c6aa411998960a4c1ee831516c207840f6839707ca0d0c898915f071e434c0e9867f057e0fb2066cd630183121c8ad88db110a211c6af869f0a260534907881921e210c46ad8bfb0c8a49aa055c0c1042a02ac4058215023203641f380bf0d8e0a4c46688c5110a42348ad8a371a6e1a741a19199237e427c8af80b91a6a00cc06686450c8e34cc08fc4230f19046610a80d901db23344629121110a42348ad8c3d1a6e2fac389869d07ba0c5440c8373112e139c1f28343072e0b9c11a838c81b34a844c140ab8182085467c8c2919d21c8c389821513ee1acc1498cf526c221e446588cf07ae0f7442b87c117ae02fc1a1909f22be02e40c6842919c214bc099877b036e103c0558e7281831c0c40580c10e061b1c14980d9119a23144208885211a456c61e8cc31a6e1c4c354851302220dc4878840f063219143c68d330c8e0f948df8d3481b34e7c9678cca81831c0c67c8c2919d21c4c391880317ae4bd467c8c29195e06343918713259e233c3e086a919ea1aec43c8ce10a5e499c09981b7036612bc1f782da817320fc12382bf21920862059c009198102c667788a31a11029e69c8ce9170a330c4b08d36814332bc0598b76812727cc523889d1495021e3648311241a0824156407987d2550a03bc5bd091e0f6c0eb405b891e16f41004029a1064cc42048768803f063418a83d92a6e204c86591211042449c0a183f4802f0a141ef932a802b007c00a8017195600a408982430d82320c4e28c65191e1c8c0538c970b7625ea014c01f002a32ac00b8bc700f2329c00a8017003e323c02d8243094e0f7436487231386137418a801d138e327446d9121110a00a464b836324b619dc33482eb103e2064325936880531abc28f85cf213216cc28193ad0e1201dc875921308561dc40148fe480b7147c24a83dd190614bc36487231386173c30386cd060a408490980c90886016c64b85bb0ec2236c46b912122ee164c33b82eb062a329a03ccbc71956323c641852f0e46319403c8243194e0f7418a869f003a271c4218c9d11b6236432287eb10ae024c5b292a50f1a257460d4079991e32ac5e386c919060f746328079192e1c8c653869f138e236c44288190a22083a03cc7230b7642aa00ac017002a01e408985cf014e17f4050408581a20e3203cc017002a044c1f480df0b9e22f485088b1032e1a4424e84a1014215342a4815b03d607cca2a4077a6da136c875921280b716cc9f48499026e05ea01dc6210a0d005600b801f0076005428f805b0bee02c202dc0150bfa005c00a801f23fa148c28f8525007617dc2f883c10ffe42bc91b90bf2292063447c86fb0e12247c46b90a7113e016c3228735299a08d41368805295e501c4008ba080b71f8c39d83d128564d0a00ac017003e016c00a404582622fea00ac01503ea07dc2e788bd007617d42fd80450162125426580850cc246c200ac5cf23fa00ec1e08045246e42fc8a4871b11ae45dc00a85ff0b6a125435780850c8a1cd432f866100f2021c2bb832b02ae062c03b833b072208d4a578d470de6356a043c30501b24de43438387248901e645e9271022e4604a66811900f1021638d88bd0e76446492b937908f1005638d85cf0b1a17b43998737010a24ec952924707a60c9400a81412581021645e822303aa21b202dc017003e016c8fe81f7093e173c45e803b0e8617d41e087ff215e4d2c20880c3246e42fc8a4818d034206ec0de852d0e12174446c88d7273a4ff429a8507072a0e8439a90a707a21a2c87582030656227c46182d70c46076a02dc017003e47f43a285cf117a00ec1e0805b246e021c03f8083074202e42f685b3018219141398727099a0d94308808481831f8c9fc82f507a2051c98f80ed0f52533205cc7ff215e1044384823f2999016e24f87450b9e22f401d83c1246e02e42ff85b300b619143938735099a0f6c04288f10a8214fc2d08621122a141406e867b00663e8ca038365126a4b02042c3d1110e0214218933329c602d40ea8664810b42fc8a4930911ae351c694894b18a1016e05c87e307a2173c2ff849f0e8a22f402d832b018202140a380ed0e56133408f80dd29c602d43ee925f248e15243db843f0a09047e45e84cd0e8a141c21f89370342152492f40ed8fc61d149fc82f505364c7c9a094cd0fba0ddc168924681831f8c23c808905ea055c98f94510315016e040807d01b24de40a393fd0a6a016c229868b0c4600ac018822f2952491c19280c50fb902e62e788bd089e17b49bc934b194100ee10b8123033a) (ReplayFast.packedGroup 6 0x5841f4884c826717d48ca801c82630b8c78041238b9a007208fd42b028e4be4a0d8886822f1ccca0383bf0add03fe38c81330ef61fbc1ab40f5822e11442388e3f04aa070401c40ed9eaa06c476b400d9dfa3ddc7db800d1f75039e0a3814525f2055206cc29109850316615939f185903062b892010ada11d417a40b9a0aa156c7c740b3a7f63c0a058c0d9189502be1e883d503720d24383834b0ecd02ae1ee80fe814f3dbc7f081b11dc9027638d865f24ad02162ab855f1f1501ee148821280f33f24a788f4a80eb3d2c7e481b11da5011602285bb10662fc2022c79f17f100fe1ee88a1223e483200dc01d0036005438e83e50e8e0e7c0e6911b067a47ec85b85cf010a00fc06f854d00f21024073403f87ca45c4042900100f6089c61f401d807e006c2e7801507ca0d0c0428029037247ec0c683c100ea00746058d4b1cda357a00ec5cf07ca0d0c8fd8075217e06e40cd818d00521d1c0228d471a722fcc00e831507ba271c6a088d711be1c6c14d91770eee14b443f83f5198e0e5c357838d2796150a03ac3e5068606e40cd81cd22861b4484f854d07aa127416290f8808b0f941a181b9031a00a42e7804507aa0c9492390150b76047a022c34311aa2fec0228d5b062a0f744e3871b044a237c3bb83f5072e0e3411a824f040652bc3229382807f027400d85cf002a1d1c01f85d7053202fc1f391430da205941a1925107aa0adc24e854c807f027400a803f0bb201d40c08bf1188635143898721100501d61ae83e5068647ec1d780c717f20f749568d1a807f0274000801b002a1a741f28343005206e40c6819b007e1aec06380af01561d3c462908d2296271c5f78bab12ce2f8438986030d3a1d3c46787c1119614c4099807506de15cc0d981b70926124419a833302ea0fbc3b180a6815702ac5f540af802a031c35d83e500521a740c080ab17ee2eb43899279273e233c3e088cd112606045d688cb12d60d0c0dc818d17c61a7438987490d7614bc09983e10ae606cc0db83330af2155c1f780a7115a313c3ec864d046d02ae35d83dd10f24ab43898c32814f455416d864b0c9a4df201fc343037206344058249068613743a3800917d2002429b939f118a21ac43f88cd110a000451880a7007e2e0a053c69d103e19140048d2b01661b143598d250c4652ac14d409d802a006c042c6cd22da08342e783e50686488c0fc809d0d2a1cd432b80850d9502768cc899b013a029c22182450336056c35340a79336027422488ba812745a42cd403f8d5614dc18b888d119a231446788d10fd6221443587c10eee00fc43f86770cde095c158916b0dbe097c057846b264207bc0d9816f07f501ee1f2805f90361842014c5c90acd006e00a80930036017c1e0858f0e8e47549ff807b18fe02ac5f980a7250a00a485f40ab8d8e0f743af80a791ae45dc45f8d1280f7163c8ea833d0e8e33c45bd807b25ba06346788d710d8200a4681407b8a6e3eac5ee8eb507ba09f418888db11ae237c3f591770eee0fe42c98669056206b46b8405f80360054049805f00124ffc17e8d1502f21aac34e8ba480bf006c00a8093113a4ffc0c08b750d56223446688c522422214435805f17aa0cf496e818d07ce02fc14c85d716ea1c740588317051a191485b939d0a5a01ec9b3887f080a192441c8cac80bf1b241ee895f2419006e049801500360f0419e93ff014233dc69c91d51726017c2eb80bf07ce4b740cf915b11b622143638a590182357c66686a1062e0a3432283c91aaa4f1c6ad86cf0c7a0bcc18184090065017e8ad88db22422e4c363873f17f60f7418e831117f622143f58b931abe0c943508ca50dbe04bc27082a51c92176c726401b802a024c19e801b00124ffc68f8009042a231c0598b8300be2fa200dc01501261d1c055801b017202845c280a70dc61c8491c8d35119a0f948008029224208d45f593271a6d029e05580150126006c05c86c7067a02845c2812d17d64b740cf83e7017e175c51b8747014e34dc18b8d0d0e22455432283c92446442c32440b9a2b6235c3b792bf017222345bf40b9842a2db43a7401b803633a44f983ae80371c8c00d40a18b92255a00dc33d0e8e006c4fb8b7719ea04b418b86bb17ae175c05f83e725ba067c911839f2002442c67081a5027e4afc38891550416233432287eb07920284155401b8752172410a88c70ace2db41eb80b90e2221e400d92ae81732dcc0968bd28157024c9ff801481270054055809301720f042c791d507aa03b40628b8b07ca427c5f983dd06220c9480440ed87aa33c48cb909f031a3eac6b840c58a6e456c24788d722ee46942cd40b981260f5400a80ab018a02e45aa8c2f188e1aac0bc40b98172031644e80c5169a309c44685370e4616ec25d40c5913a1c4c93d89ed13e2465c84f818d17aa03146774093802a024c1e080ab0526163c8ea80f5188a03b461640f58156163c8ea80f502461b1c149915f031a344c45f886f10ea1dd43fd87c311ba4a143af86ef0965048e24782930a6e25548ad40f5815633c46838d6b11ae45dc149895881db14dc8ad848f12a9024e00a80ab0126002461d80b9a542231443582fd23720922049c015015622740498c270e4616ec361877881270054055871324f6024c95088cf0f82232c3fd8857119a221444e871324f627b44f882930b1e)) (q (ReplayFast.packedGroup 6 0x46ec46d88930c6608d4383908a81171c1c3028607165a09fc59b405f80be00f6002840f0176134401e808f11c64d0404c403d81761cd4305808b000a103c26894e301d2003c01e86850c0e0e7c1e883a922822ac48de813d0dee3a847158da52926183a05dc005081e1a3433e86f90bb602ec26a85b500be023ca0f84cc80bf0e841cf805e81771c1c05981cd100d02ce39a87e3039a0f42057c463002501ae02b80050c0e182474c8dfb1c5639746f1846504ba4d6c08a87b1119243842a986211d15010e160873080730e7c006400f808617ec0078043296a00e42f6883c808701ac007401982ee05d4703400f8072010c00286070c1200640b180af0b0a17e4650816d037a36546e58e9f1d263a2c0dd8daf01e2003a057c0390032058c02185fd00c70014207868d0cfa136438285a901fa3a646ca8dcb1d3e3a4c078854502e212bc65b85bd0b76018a00cc5ed00310236346860b0c12069c18040198bea00e4002840f0d1a19f42f884d50031017e24b83d4803300e43de816700861c1c37c85b5003611840c486e122560f4400c819710ba1f8a01cc0390b0a006a007c463001e378a01cc0390e0a010c008805e8073010c002840f007217d42fe84d10202538c6d78e931d3237ec6e58e9f09ce03ac98a84630a8a05c48fb4039807201ae021870526ce017e2b6801a808f012c0248dd880731df437c87d301ca02cc3828005081e1c1c02184df0c0a182c2f885b500721cec03580470116017c70d848d0ce636d4a1a8d2081170b24115405f8c0e182c02f826b049e184497a83d080bf524c04584a7000a010c01e86070c12017c7f281971b4a115c2a981791f7a3a6c74884e71b59017e02a86850d1a1bfc05d838100be02ba023c705008d01ae131825b293a38b201cc7070df21c1402184df0b6a129c2f887d301ca02cc342868d0d1e1bfc30286070c121cd4a0f8807011a0f340b780bb0592057401c885d0c42034426e855302f2384c70880f700d505e6045806b1bf206ac6e4406b800a00f47de8063009638da01cc005081e1a1434694590a0a022c83b838b1b4a013401c845b1d110136002803d00d60134748406b800a00f4035886923be15146e784f91b8905be38386050c164e9444040478ad6006a021c16f0bd2176c2f085e50086058c0bc883c8087001420784d10dfe1be4a358e931d3211a4023940b023e0f2c0214047a9c636bc0238e1502ea022c002803d0efa372c9a085450206238c8ef8e4b04c63a820bcd34728f25024047416f8b9a00520b6cdfb1b2a06bc6e5403988d200e20b4c005081e4e2c77884d082cf51b47054163a83a38520aec7b504c20ffc12d81ab1f3902d605a816702d23f1a0aac6070e8a127c97440b39b7638140d58dee814b0294059414da9c61ff20a0c16102124cec93880f2815303740544037a7ce00da09ec7a51c0904de36482ea82673ce4801834f1fcd04c60cb8450824718e4402410d87e240c2052c2df02610076869945103c50036006801d021a2a2c9e69451014a0f449e69343023706ec37040a5801a007408693cd2652174c47c8d570149043600687870039008e15e82cf0d2d00360119453001903fe3f0873a81e715c402a84ac801b03cc011800d003a154c2fd85fd03da413c7ab905309a605c407f885f09ed03fe3c987ab115e3e340dd81c31f523c1c07ac0eb09ce4c52079c14d003903b67b8907f0a8a41b2062c055088a09142f140b1923611ac83f4023803a173407380c5003a1734011800d039602c4a71851f026d02c600e85cd2a5902660028dcb1c2a37eca2e8e988047514407680c50bee003400e93430162545c011809881db0ef406285f7003a1734058809c8133173404c40e58586220c492924c81b311a422e906e818b003400e85cd014b16142ff409da7ce0272046c08d0e82029201bd3df006d02d60ba84be8133026401b40b182120072006c5b5003a053400640a59f8e05bc0b98f26809b029402680471e2102963bf9321109e046ca6b84e71e2100e622f846520b9003600e81230be2161405a800d117a00e404c8109006d018e234851923ba13da01cc01d001a3e9c00085f10246271407385850bea02d42538679014a07440ea857d0ada408429a86fb0e124e247cf810903aa03940e8801d0aa649c48c0813d00720364a6687350f8e11b41d6825900c5029645e801d014a067c1e284c2814b007404ec03702c24f7a006c01d02120032031cf011ffa13d4762400d803a161405a8123001a02640d48023006d00e60768fd2806f49c4256815d035100362f88039024617d400e80e70cf202d49388585031a058483591d70afa1bec29687090a7a497c031809f014a4f7c1eb800d0d664fd498e87c909aa03d4105893d061a103c1cb83f51046429c3b78037018a05042de80b0806f4a8407f924f190500361f480e500aa00740b08325021a003422284790e76062c0a1400d8fba00740b08037027a154c90080c108b2027423a837f04661ebc00680f3267203b206cc049008e3bd205ac123026600742fa85f1117a02d4267858502c241ac8c591d703c61c1406e84ff01b23f9205ac01d01ce053405a4133803a04cc0a6c10907a1050e32d87ec8283002461d413782c204dc0f24133803a048c2fa80e7016a04dc099413d827a3c8c0b88fd2827b05d40b68f54826f) (q (ReplayFast.packedGroup 6 0x127c05483f28133001439a893507a20f4c32285b50e8a01341eb833b11fa04fc29f85410b3e168415c803303ce079406d80d50da6055c0a1404d806a452446b8045009a429c3b786e9216a25a2047c91d01c22afa046caf116162c843278b1a8117236c46b88850ede4b3c6308b3a81031cd439380808107141415186cd0331020623a80ff248901fe76a8f4d207240f4057903a80f73b6c82a8f59208a02bc8284067800a1d1442a88fc80cb001485b40478e222b32021cb1515d22c1c5908ad7066214bc3918fcf0e32406a01ac6bb0d8e2c12011c0050c8a16d43a294e3008619ec340868300f6172429a87270e6a008c066803503424e2c92f86b1059a0db4799800d00c6162c99d800d00ae011c0f4838900cd011e006838500c900d639a85c929c619142d8915d03ce1c2400d83d7220a018c03f80350cae00041f48047102e1e2c3d984e315fa2b742ef8aca806b0f5c1f4805700d61b2401a407f88ea473a011c0050d0219ec3a2802327161ad41ea861b068204fa03dc2c70b21013646b876f0e9a01160268af6808700142da8745008616742d184a50b3e147447e40438b6a4cec00287350bb61c9ca7186450b6a1d1400d8063008a16849a0861f27164d5c0d188fd010201fc03e80430d96142c36688b108fe10c40008f15008e0f74035cab1155e2ae410d8ac2808f4c2455f8243123a2cd40708b3680874d0403f808103464e2c0d08043008e120410287890c6e1152023c2c9126a18ac3c486370cc5010e00281a32716538c32287450d2e008c021836d008e0a44147862b1e661034091805700ca019e03380a5157a2adc3278ac280cf0fb43ea87b3205a004c28983f102662b2a032c1d10f5e1e2c3d980130a262ad458380e115b9011600d80630e6a176ca7185b503ce16c4384853f008a4414023868b00761adc1eb94e30c8a019432e893d0d9e18dc899803500af015c559406587d21b4a031c009162d013658a804d1675017e5768af109fa2bca023c0050e8a019c04d807b0d2d011639a85db0b6a0a7c4034035808a011c5988035160d015e57b8af500822b22026c69f11b6235c442876f0db6460c3fc4035883200d2023c7110d52193c8c1926d119a1c8c4428d3f103e2fb2022c04517ce34b46728d1320920c542df9026808b1aa4476874d24da233439188851a22207c5f0403b82aa00ea021c005047a019a00bc6c9002d00fe364803e807b144405840198642035a007c6bf001d004625e843c801f0f6489340058032010c230805500a200440078005081e244428685dd0bce134401e404380be39a400c80110bfa1be4021873b13760112021c0110086041c007868d0e0a1814303860904ee017c30e872f008a4d9c08b85e9082a011a022c0430df2039402f80628087010c00885f5000a103c268800f0099010e0088005081e1a34347867d00be134402b81c702024d9c08e82d5001e004438285e907a6010c07e8e9f0ada392c2eb83150089015e02f805700221cd438386050c1604fc2b4822d059216bc7258e5d07d639d2031c0110bd2018a02fc5f50021015e39a8011286e17d4a298005081e13440078353000a18145688acd08322b2200cc00f0b0a17b42fb8056802300442fb80190b0a003c02bc5e11076011e34687050b52011a01ec0050c0a00f2026c6f7008700143028b13165e106457a40198bda0042009cb1f0b7e2c12008c0130032010c047830f01064d1c021808f002617c42f28019001e0c3c139814b0d1e19f400882d502de39a2021c0430026003c2f887351d323a841938dca80231a3438285a9002223e405b851f008f1a4c74f401980260064023808f0be20c3c139806a808f0064021c0130be226ec734403d9232242c20c88fe8033004c2f880988027004c047940900324d1c00c8013011e00f43839105286e010c16c8b670e61010e0478707220a50dc71180fd11c61914007868f0c0a181c5688ad315ae2b54a6d8acd0e2a1b0414a4019802600f402680430032011a021c707056a18143058042809b02cc37f86f9023d011e002840f1c1624b46c484c51be1004e39a80130fc650aa009c047007a022c00780051cce39946c480131b7d011ea4e80b30e6a017c01e8005081e19f40238275020644cc9a093ad213e545c08780ba808f004402b808b0d0a1c1434786ff0cfa181c30486f929b60b4c040807f01f24e2c0b4808d094e176c032804702620132059c03d016502ee00780051cce21846df40b3800a382c7338dbf28ba37c2046c37f060d00f601e80b3011e50249a3803d0166023c0e3808d017601ae9b3806a817719f4002840f0d1a135438285db0b6216d2046c03d1376023ca0488e30176176c04640bb800a103c346947301a50236047941f28161be4072800f0176023200cc0190a12384a05dc7050d1a16c4342860501a215ac28286931c32393c72f408da6ce4cb2045c00508c61194748405fa926526201ec005081e1a34383867d0df200f413780e509aa022c047813f0c3a116404685db00be16d2045c005081e1be401e80e50e6a4864045808d801e001474c8e931b96004c6ca408b807a1cd4002840f0d1a19f437c80e509aa176c2da87e300bf1c1c37c870509be1a1434783d1077a0594046403d81fa003c347867d017617fc2db803d00be023c0b7864505aa50dc04587210d82) (ReplayFast.packedGroup 6 0x173407385850afa16d4a76904281632b0c5588aaf0462235c19893ab26522aec55b85310cce2b14390919f157e3e9c55a40af81360032055c00d002a0cec8f540a9a7fa141c3668ca0814b17b400040a3967a2c7c58988b7164d00962e78024800317c400040858272021405c409d82122b72002c0050291026e00288f0813300143d0408f800a4fc2046c0051059022e00282b68107001409a4081800a060a03ec00527d5017e002939280b300148f24045800a187a020c00506c900be0028358803b001488840138d3a43c2000c0130b6601f40008b290b662c34595801d15c60f6c95f88c5211a432c9b791870b6e2c940208aff0d261b1c017875b07d20a1455d4041938a3e9c55d91911631007695f88c5211a01048c989c515fe456c00e4041938e1c8c00ec1091631000603e801300022cfc58a801d15d20f6c0208b070b7a48bc863919e80832cfc29889c515860a1426e804107b6129c59d80450b762c849558b370e42461c46d88d7224220bc0078ad7046a0584011c39f0045011618a86c90a621d7c46d88d7224222148bb81df256a164c334881f12ca206200ecb15167e176c00e8b0718fe020a00ec01d0b76020a00ec4dd167614c4253805925562cdc39091bb24ea236c46b88a7224245dc95a85930cee19a40228005092a1d1c00e405989ba2cec35d84a716421c8c92d8d6b1ae249d433b866911b6229c89089c5008b464c18a881907ba207c4b28136803b4e4c1898aab0d5e4f1c598400180fa004c2d9808b010202342ed88b7000200d4047801d0b7a2b7458289011206038402f8ab4803b011423e4001916e1c4404c92ab0002271400e835d0e42016457380ab1561026658f8ae1121a243c07089c515710236009807d011602042ed808d116e0424047cb1f053a2bf2046c8b70e22042458f8f47118a42341a183e5138a488c8c989c7018e1b340fc820d12650206484890701022b7c44e8afb138a2adc0708b128103020439185370b7649ec93a87130e1e23145668b0f111a492c54f408b80fa018a041c109164102060848b0a8083173c2e6804080ff0e7c07f857c80fb006c00985b3003e01f4006803b0e3a058419d839f0afa03fc060407d800a172c7d3800d138a41ac0b0918b06760e7c3f187010a7a0e44220832d100a43fc938820709fe078a03dc15f01e501ae3228042802f231484688cd11260b2c00b405f87d200ba022c3d7005f02748ca401f8212006a00bd18710920f5c1944013802e16d4a769525002e007c2da806b00c653b420785db00262bdc5908ae916761c8c1ed914b11b621048908111160e22c42838ac3019200ba009c07d00f61c4446688c51082423403f803500260f74022875900ce1c8c8418ab8808b00d4022805f0eae4eba033c75923761c8c58e4013806a1d7c8a480130e46019a03fc49f116214143668001003a461c1ee83db1561007600e8b3480fb2c4c585831b15bd01ee022875280d70ebc2da406795e2044457e40458d3a1aa457a4041964231fc583401f803e16d201dc5cd003500ae015803109460fca012c49d1291008e19d8390803b023c12140178046005c2da85c90fc6051c0a2945129ce007403e80270a824b94012401fa676006a00bc0230b6a00ec031801716761f8c56a801f26762c7a00fc21b075e2b9a00bc5b52676008c3f1803b00c6176c2da8745002e168402280410dfa1c6c39581d1071a0ddc0e781a300c2068c1e886bb00ce4d5c9c584812576007c0354045802e1f8c3a281a3008a07a4a71806787a201fc03d83dd00d622c41ed805f9f4a2b82022c7e30d760fa4022806b27f21cec00f8060808b00141bc40178fc604a402f815b03ba0f4400b81e729c6011417a83a100ce01ac1ee807e80cf22c4274935d0706120a022c00507a21d142d88855094612949f88033071a091c02240178fc607741c083e905ea1cec03585b100c2121400b405f8fc604a40f281e303ba0fa4a7183d100d60c5402282f5074251bc764900b20223cdc057900e808b00143a292e50b62215434084850d12137c05180610f762a5c9da4041800a0df201dc0230fc60032011c00500464d9c2da87450dc2015c2e48727110e0d9400d807d00c605341d7805f008222c496f80a51162127c3a2803b06820374040839107e6020c1018940808300d4022804080bf00141eb833b03ca4f7c92f4045806a191446b80450ede48c40338657259e017a033d39f165d015e0028790809b454ca7a403b893e4b9428585350a7e1a2c01d40238b6a4cec2da80990036018c01188b1009a0f74960806a809b22c400d92c10c8a01ac02b86c9011601063229149230e1c8c58e86570119008e00285b50b92006c0318099019a1c9c0118745008201342d081a10c3e23f419d80350c8a0d143c4847508aa195c046872300f6004c2df91cd15f62c1c56e870d275d01362da85c90036018c1ee83d70e6a244c0f3806b01b61cd4033851d0a7e167c1c682470425010600285b5019a1c9c3228745013616840d0861f11fa010419f878908ea115432b808d0e460132020c6450081026e06687350c8a244c020c04107d201fa021c235295d0106035805700f6010c00980410d52094456340998b6a008c99d80050e6a16d42e486450e8a006c03183af07a60f4449a8f15011a1c8c04c809b014b168419d88fc8137)))) (q (q (ReplayFast.packedGroup 6 0xa48ad8723006e271c03f8d6b02a100fe4a9800280531aec01f91470a2200dc0608003009e191418b82a107ca00a458c804b224201541ea813d0272050c46b92f51616063417f4055a13e046403f404b806e030415080f9023614ca01fc037000622a4442876f26c2046c5674003806e2c843918069006e013c35082a10d7602f4066807f029a0f7413e89c70192451c46d87eb2242000c59485c9034601bc02a808701ed000e35d83dd0e46271c46d9121063a03ac3f5800308d600fc12c804b0a6e16ec39189c711b2216c1ee8b610ac6518a066c0bd0dae4bd40c686bb1ae22ca205ec15d11b6235c3f591211126221485380bd00d20c5c35d807f07ba51a40668ae8817b01a4027864526ba2ba405e80cc82bb1c8c35d914907b62ba2034c0370d76209c4108885211a53048a3851100d21c8c6b5915b138e01fc0a8c139025f2b744588ae280d32c8401bc03705420c9418b80c9021254e201bc10907d205849ce804f0c8a0c5c03482f7072e00dc35d882310421dbca608ae9215a2b1a01bc16102120fec0f691950b0a173499e803680d30c5c35d806102a20f6c140932f285d013e3508317051a22a48bb88a7211a04bc03481550ede013c084816107d24e74563936115d105568ad84dd0d76030414c92f5133a06343498b190eb2123c3384069825e1a8418b828d114e42344558891009e0a840ae815500d22b7457e8299133a35ac57f406987ae1aec08980670b6e1d5c0858243115a01a4319410b8d7608448a18269021604e20aec12f0d420c5c14688a7211a013c42191870e4605540abc0c115fa07fc58e415581e60272097c6a1062e0a34453908d0fe222a43f386bb0e7e01fc1ee89c704fa4e3484282eb230e1bac37884eb025e32940fd825329ca1e3c11d414d914e423403f89c70e46221407c414ba6ba1e6a0a4c1150ca9051e59180c1163d050e0a189c700fd050e46b876f0286051656793611641050e03f80e11542257c01f413d81c22a843908b1d20024d7411a932700fd04e63ac89c70b6e01fc97a86d703361a4c36880df004a142a08dc8cd01c22a8459092e3161503e646d88cd154201fc4e386e324722c82070d3ff01832c8434e8ae104a201fc45c8aa1051e0f6c35d8b0b0e223e5c3a488cd163a221440e40bda58a247200bc7df0ad900565e3813d00fe0054052801717722f2444e800d177e14e407c914e802b005c5dc8bc900fe005444e800d177e046c06040179792173c0a18bbd0b0a2f1405e81f700fe03849cf8017001902f60a18bbd178a1a745e486bb0b0a173c05280b7012a42c4288852502722edc5df80e1119a122c42088850962451c8a290f1081e2d0405e8bc08287154c09ec01500fd04e69cf8bc4817702ec65f41378b0a02da05dccc10176316c00f8aee817732f41ed813711ae461c65d88a901761aec34e82bb2246063c5e541378ede4e7c65e404f8d76013a05dc3db13a2191409c8cbb0e4232f4323914b1972236c46b88df0fd62214853877701762da495281368273191465f8cbd0d3a09449ae8bca826f0034577413582c254f2021cd1f1a3a346c34e813518f61aec1288be3008623344628885211a22941ed8b7f230e0a3c40e8d188087347468d813518f61aec9b092311866345c45283db00862dfa09ac01f1619010e95282290c4e19140218d18826703cc03f41318c8a047e9ae807e822f172c0714111a4622c3a087c81b258103262ed85f10bea17b405b401d803a494a010c021019102de01080b681830084060402580420092052c0210149000601080008057008401541078042178a081c021063d0406010843881ff008430c40fd80421a5207dc021129103e6010836681ef008420840f38042061a078c0210a9103a6010852681130084290407380421392038c021084101be01084c880db008423c4055804210ea029c021086d014601083f28067008401940238112008601080230019013ea6088a705e1008601089288047014c02880228043013c0c6893100aa014401088fb0346245c03685b70b7615f4488406d924224c4036807f07ba013c0c6802111f6068c48b86bb08fa242a036c04f031a008447d81a3122e248434e893100a6084448285bd06be242a010c9210d3a24c4037806d00e201cc1288a93004223d2027c93112421aec34e806f00da014c027805100e201cc07488fb07b6094447a83e92a2a008410c83970c2d03a649883e525ea0774776917100fe07b440688ee81cf0c4455440e5862a01fa070c95b0aa6137412183bb089a050c0ac857081bb3c54952847b0e664eea066c6bb07b603348b5409981321a0404640d7a21a003206ac279077d034e2c29210819f53b41bd85890ae100be14d871b0c5250049fc802f0fed02060409104819b12ac05d40c98d9e093431f864311e609e423a8447030a0efc07d8218818314e41b3915c81771aec350828105660c5c44f825707ea1b7c1fc825d08d605cc06740b980362bc205bc0010bfd02ce853876f03b222ca058c8d10eee23343f582ad0be60fd203fc0b1157202dc03f40b195862ac49d58ac50e4602ca03fcac50b9a2b0c55893ab1eca0f6c05886750e3a1c8419d8161157e161403f40b78dde2adc0048ab115864eac059c3db10f22b02058c0b1267a2aea058cab723260f440048ab70b1e2ac41ed80b102c2) (ReplayFast.packedGroup 6 0x72404085fb017e071405e816b022a4c4c01540818bea17a40e281c9017a06140fb85fb017e01a60348f1680571e5c273802b05ba020481582e106fe3ffa05ecef709ce3e4a048c0eb262a4da43cb87950f3a218c3dc88530a361cd405e811502d605241d585812102154c2ae86d50036018c4bd8090817b1cd47ca86d9017a3e0a05fc03d20fa3c4c07a84e701d61e74429851b0e6a41fc36c9029017b0fa4040403d81b2035401e400b9df23ebc7d68fb101d6139c234816b0ab20eac27b800b0eca217a019c40b0a8200ca003caed000e2c12046c0bb017a4ccc218844d04864c241eb8103011902f60f680df01c600540468243062a20a205dc58308824a3c0e185708133026459140b9967a2b9c4a68b12816704347ea40a584fa1fac1e38ca4813b2c4c00380ba8133000c550406f83ee041c196806e811b0f6c1ee8014808b001c0224051806e2c4a022caf900062a72016d3cd0b8a022403e4027805a009c022805081131c241a281250111016e363805a81171a8c59740878032236c57b8007025203cc08b807f02762cda040c275065501ee39b808080671294019406f81fe0e42036c6030d821c841d8889880d311a40a440678bde029202ac0490f4d014e013802d00f5011e0b080d6800b2b5c0238ad515b200147a3404fa5ee0062026caf7000e2cea020c07f01ca039a01fc105013100c637d8040805f03cc07d402b81d652b200bc477098e532420b40138cb200c40914007807e00640098007002e236c46b8841112645dc3b79183009a00ac2e985390e8a1a7c1b582f91662103c2c293db005e10c43228657115a2cda026c8bf165100ae46b876f11b622144238013000e121c35e80170d3e1b6c8c18645164216fc21384ef166e10c406485c90c82092c07b4013800e005c58a801911b622140098b0b0b7e00ac649807e8027236c44280130c8a235c3b7917d161a1d1425385390b0a44aca76802f0221012e0029182807f005c01f80068057001c24386bd002e236c46b8847110a1dbc2778013230610c4322802a807f1af434f8b3f162e1c449789183007e0b9459988cd0c8a2ab44208f5d0f1900fe34f804d230500de0018a9e805749ac28040299546000c5954007960e001c58440178a26005c0048afa804b00149b040178a261fe4003c00523062bea002c8c50ede423400b400187d20b7400c88db110a1aec36880f301be0004002828f20c630c41868321048e001c4e281290dbe1444a9a4021916e2b7a003c0c10d761a043488485092a014c046815b000e496c57140078032235c3b790a700060f6c2e781eb000e06342dd88c11651001e78480071dc1001600080f30182000c35d8aa3153616ec002848524b500161ed800307d2173c06f86d105ba39e478490a1000e0014770400181e60304391811307d2006446d889300061aec2ea849f05f61054218934b005606340008aa71536313c25c823520022a62000c8b105f611c408185eb03ea000200cc0030d76005c8bb802900fe008401b83d707b600fc06f802501822a6c00c8d6b051e418c4488ae3061a22ac02c88b10d3244d2012c01722ee00a403f8021006e1aec01f811300ce1d5c3688747213e02fc0129142807f00a403f8021002e45dc01b815507b60f5c56e806f00d900de35d918722921c8c0aa81568043005c3b786bb004200dc8a486e31e8d00de00b876f00424d84014807f00060f5c1ed810901e6027454d8ac7051e020c02a8ae30b7a00da010c02900fe00841ed810901e600fa010c02900fe1aec3af85b7009e13740b0804b07d200849ae88f303ca4f7c39c8140809f461c014807f160e468459b4029802e429c4e386ef1166021c034802907ba013c56e4087821201a64e38723002e1dbc0018aa101c20512014d38d0b6e0f748c380170212038c12180b3166d005e014874700d2042400b86d10226427c05f9143018e0096012808b0215005e0148109002e22a403f89c710321c8c34e8b2080d300a40368017115201a440c807f07c601be2db81090ace1a4a036c3430d764e34991875900fe0f5ca6f80c680d31a742db8b070b7a255c59440298d76223c00c8029007e0f6c00b88a9009601a434e8b07267a467c59440698db62064098403f80062a6c56e804f07ae0f7403f828f00aa00dc2de803e80ab1b3c1269083026a0c2c22580db01e1013e8cf803fa67a2b8a014c88f00321aec01f875f0b6e038c8c38017115203cc03f88190d3a2cda00cc0030d76051c3918d6b22b645243ac89c707ae0f6c2db807f15362b745718113051e127c946879a802f1fcc35d85110052005c0a387231ad6456c8a489c707b604bc03f40178d76006401f875f002e16dc071403f87ba04ca00bc0370b6e006428886bb230e090c079816100fe0c5489b8585026e15f411a81f7088201b400b4019803200dc01f804ba30e2c0c8cf933d164900fe1ed875715ba4a142898ae326522b6a01bd32323761e6a00cc511000618b401b938d264601fc1eb83db02962a6c32d801902c201b447940378b6e05842c281370afa41ac0fb80c5088a1c2403691ea80531d1c28888a900061aec05080291d6a0f940848aa10526457c09c8b21031a1bb437180c70d3a099c8df80b900fe1acc9c690f70d2500a635d810916321c8c09c40038d7600fc45488d7228e144435d8003114a)) (q (ReplayFast.packedGroup 6 0x9c004801b0146028400840098012005e08480068013173400680c9005a002c00491d726ce074441b4009801a009c95f88d10eee00b400583d70192232c42b834d0b0a154c38880090256015c9b380d3016a14b4408854b0a9e11942bf886710be219440487ab002e0e7412e814f1f1a0da47bf4017a0623e1c7e483f506d201240f880ef235900262e6800d0012009c95f88d10eee00b400581370a220f5c06488cd1082020c00b83970e6a0e941d383f707ea01cc07e81f103de00ac3548a91070204dc2c285530afa033c23880cb01da017402a8263075a029a00bc00d0e3a0bdc00b81590b0d005e2e681370b0a01c401881d1039601e48d18017005d00c62e6813700e200342c2857d01a64c1c29d8569027e106c039803f268a01d43eb802f87e20652005c71d0b0a17340fa81f7038a002c2be80d323ae4c1c17b83bf006215a2016c039008d00ae0138ccb113a32c2013c027005a329a013c0271aea00ac0178d5f167601dc0c894571a0e0bb44e28cd8804f35d4015802f1abe302c01392c311ae429c0168ca72a7e2cea015c02f1abe00ac68385bd1ae900ae0178d5f1aea00ac2db80e31ade1c840848ca701e6302c14292370f8a2cea017c02b0a721d140578b3a805b007c59d402b80362cea013cd7507ba302a011c00d0106006a010c3e5021d007635f80a4801f1a7434d8b30800f004400380c9167e2cec00e8af7009a003c0118021028d008e0088b3f0032236c4428129103e01fc36886bb0dba0c3457b920b00062aac01380230e8a130458a91151661008e57b83751651003e008801d009a2cfc59d801911b644840018aab000e03243228023028e009c9528b310c8e2cdc366863f046a003c08f4027800e004459f8005129a2c52011caf7004342c4594848b010d00760088b3f1676006446c87fb00062aac003801d0e362c540108645254a049c002820b0662253438c8351028e0e5c17b402180222cfc59d80031556001c00c88db2242235c853801d004601fc1478b150d6645dc0108719000a08a459b80271652271445f8b06804f2cfc9948059004e051a011d4c3001e008c0024021803a004459f8b3b00062aac3598007051e0084594932921d201640a38b37004f13f45834021967e2cec0018aab0032235c46c88db138a2c1c58a8531214e45dc1ed85bd091e166c010866b284e00141148b37295e008e11a862680431d0c036817f166d00760088b3f1676000c55586b30032236c442920b0d7603244938923000e2cc4300869b162a1c540108b07113601fc147802310b21b6c30a8613061a14442078413003a4e5c9d6834d090a2ca49da805b05160a240fe81930ed5008e322864726ba2cda010cb31162a1c5434d8221081e3e7c0a98613166e19144cd401d800a0f4438b92c905a500460318001000e0f6c0088005004a086c00e81470b7a161499d8b268023004438e80010d8e001c1ed802116261c4419d8027004608e49d78b270e4601f40a3402784524a94313806b166900060318001160a006446b876f1f2e2bea000c00700c60f6c0008005004a0cc4389821b0f5a051c39081171669000603180070002171c01387a300fd009e3a2809b0a7e1c7424f8027005d000603180070f4601fc00080f30145008e34e808a8043001c01083db00c50086064802107a6001c81f86ab050222347a988c5000a432c1d9832f01620fa40204021955a2aa4008c69d009d001e0038add00c203245758ae70032235c8bb8011028e00b4571848f0b7a424c56f401195d62b9c00c88d70ede2ba4012800500062a6c00882430452025a008caeb15ce006446d889300062a6c5748025000a001c56e84fd260a19142b2400780462bac574802b028e2b9c012800506760084064849f000e047400889352209008e0198aeb15d200ac0a38023016e171c010c02115c500ce015814700462bac574806715be22dc57185c726961ffc05481cf013e075400386ac80572bac0118ae915ce172c2c280b700c2009400180051536172c2c281f703ea02ec07f873b0c8a0232011caeb15ce2ba428f8adb00962b7a00ec23111ae4c5c8e090a48023172407b4007873e001c00883e502410046003872b00c9001e1e880c90056008c3a2872b0e6e1cd400e8007002200342f4800500c600b40a381bb010a10047cf904315be086c58a40118e8a1cac003801d0e6e172405b8011001a032439b83a3074201a2008c0c90e8a022404740078192008c3958745003a00ac39b8735000e172441887ff0b5a4d6405b80110089001e06487ff279a00342f4814700c616ac2d693590e4600d43408033000e013431293010b7e22244769278805703243a2872b0056008c39b803d011e01f42d285a704e20e8c040838129f600340618147016e021407e918c81031694a7d90ed04e200340748203072a06ec05b806981fa01cc48f8045a086027201ed4fb040a03a2015c5c90192008c88985ab0b5a06d49ac854100664034015821f001a00140a38045017100ae39b842d2086003404e402381920402005c1c9038a06fc2f485f50bf617f4011802b00163dca011c1f7030a17d42fd85fd20ea00f422c891b04f2008a01ec5fb0bfa17d483a81c51f2206fc7d685e9029241e2015c1c9038a07dc0c285e90bea17ec01e80bf005602440348ef6805717d40c281f70bd2) (q (ReplayFast.packedGroup 4 0x3419d871d073e4af417b857d001254ec091821d0406002c1c940038002018c0028017000e000c010897f079e026401388b70051000e0038b3f00060014925800f067a1d1c1e7807b002201fc59f801911b622144a74011967e0014a5e8002800b00540118b3f000a01fc00e801100322ca446b9177004a2c1c2de8b07091e2c542988092804b0044594874700be2bdc58a91691049001635f801500c6006418a83dd11b6237c890877707ea0d0c1cb80050cd60ba411a921c800b0014031802507ba0c5400c88df0eee0fd41cc898102e6236c4428923124e206440f846b267d007600e8023800a0094031401d80062cfa008c0a100210056006800680171c74005802307d20f9400a839f062a00ac0568b59003a1b8c096402b815a1c441cf871d003b1afc34e873d07ae21e41b98f470dd61c8c46688d1224222143bb828d0dbe191417b801b16b62604328801d25124c62013c037162d008e1f480c9248e0c941f295388007000c55540118046001a005c01107d20ea41e980e50192006c1cf800b0165004606483e907520f4c3df4009803e02aa000c0010012007c5894001800200246404001801234bc0158011004e05f4000402b8022009c44e85d88023004400480428023002469780110012008c0284011804e1c0c01180108013) (ReplayFast.packedGroup 1 0x6003438e833b000200ec00d801f02c20f4c2c2839f0afa1cec029953b23d6032423a80d1002601bc04a80dc8003000400d81610076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34683 : (runProg 6 (evenMask 217) (s34683,get4 s34683 0) p34683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s34683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7633 u30 30),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4538 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),(R Z5301 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3775,(R Z7849 u46 46),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R Z4708 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R (R Z5547 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6614 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4005 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R Z4853 u78 78),Z1176,Z1176⟩,⟨Z2021,(R Z5743 u120 120),Z2021,Z2021⟩,⟨(R u121 Z2940 121),(R Z6961 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4252 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1373 91),(R Z5151 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5974,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3355,(R Z7228 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3614,Z7662,(R u65 Z24 65)⟩,⟨Z899,(R Z4569 u106 106),Z899,Z899⟩,⟨Z1738,(R Z5361 u126 126),Z1738,Z1738⟩,⟨Z2602,Z6358,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,(R Z4759 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1913 117),(R Z5577 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),(R Z6694 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4036 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1211,(R (R Z4874 u78 78) u126 126),Z1211,Z1211⟩,⟨Z2060,(R (R Z5775 u106 106) u120 120),Z2060,Z2060⟩,⟨(R u57 Z3010 57),Z7071,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4378,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5185 u126 126),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2328,Z6042,Z2328,Z2328⟩,⟨Z3413,(R Z7339 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R Z7738 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z947,(R Z4606 u120 120),Z947,Z947⟩,⟨Z1796,Z5385,Z1796,Z1796⟩,⟨(R Z2663 u123 123),(R Z6456 u30 30),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z276 u78 78),Z3866,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1114,(R (R Z4780 u78 78) u120 120),Z1114,Z1114⟩,⟨Z1957,(R (R Z5671 u106 106) u127 127),Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6801,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4154,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z5059,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z5805 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4414 u126 126),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1481,Z5229,Z1481,Z1481⟩,⟨(R (R Z2423 u15 15) u48 48),Z6134,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3456,(R Z7430 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7801,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z4648 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5527,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2707 124),Z6526,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z330,Z3907,Z330,Z330⟩,⟨Z1135,(R Z4817 u78 78),Z1135,Z1135⟩,⟨Z1981,(R Z5709 u106 106),Z1981,Z1981⟩,⟨(R Z2885 u64 64),Z6853,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4213 u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨Z2210,(R (R Z5834 u120 120) u127 127),Z2210,Z2210⟩,⟨Z3237,(R Z7141 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z752 79),(R Z4509 u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5268 u106 106),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6214,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3505,(R Z7479 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3586,(R Z7643 u30 30),(R u1 Z10 1)⟩,⟨Z859,(R Z4547 u126 126),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5306 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6308,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3782,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1041 53),(R (R Z4718 u120 120) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1877 53),Z5553,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2744 117),Z6634,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4011 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1180,(R (R Z4858 u78 78) u127 127),Z1180,Z1180⟩,⟨Z2026,(R (R Z5749 u120 120) u127 127),Z2026,Z2026⟩,⟨(R u121 Z2944 121),Z7006,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4274 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1381 91),Z5160,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u124 Z2276 124),(R Z5990 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3373,(R Z7250 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7678 u46 46),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4581 u106 106) u126 126),Z908,Z908⟩,⟨Z1761,Z5365,Z1761,Z1761⟩,⟨Z2610,Z6382,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3827,Z225,Z225⟩,⟨Z1095,(R (R Z4764 u78 78) u120 120),Z1095,Z1095⟩,⟨Z1925,(R (R Z5583 u120 120) u127 127),Z1925,Z1925⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,(R (R Z4044 u78 78) u126 126),Z436,Z436⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4881 u78 78) u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 Z2071 112),(R (R Z5781 u106 106) u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7078 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4385,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1447,Z5194,Z1447,Z1447⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨Z3420,(R (R Z7358 u30 30) u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R (R Z7750 u30 30) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,(R Z4618 u127 127),Z956,Z956⟩,⟨Z1803,(R Z5393 u120 120),Z1803,Z1803⟩,⟨Z2670,(R Z6477 u46 46),Z2670,Z2670⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1119,(R Z4787 u78 78),Z1119,Z1119⟩,⟨Z1965,(R Z5679 u127 127),Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z6819 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z4169,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5071 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2158 u46 46),(R Z5810 u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7123,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4419 u127 127),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1497,(R Z5234 u127 127),Z1497,Z1497⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6150,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3471,(R Z7440 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R Z7808 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4685 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5532 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3967 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1151,(R (R Z4824 u78 78) u126 126),Z1151,Z1151⟩,⟨Z1988,Z5717,Z1988,Z1988⟩,⟨(R u57 Z2918 57),Z6887,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4222,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,(R Z5128 u106 106),Z1331,Z1331⟩,⟨Z2226,(R (R Z5858 u120 120) u126 126),Z2226,Z2226⟩,⟨Z3323,Z7152,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z756 79),(R Z4513 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5276 u106 106) u127 127),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6234,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3530,Z7504,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7647 u30 30),(R u1 Z15 1)⟩,⟨Z882,(R Z4551 u127 127),Z882,Z882⟩,⟨Z1717,Z5329,Z1717,Z1717⟩,⟨Z2579,Z6326,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R Z4730 u126 126) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5558 u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),Z6654,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4016 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),(R (R Z4863 u78 78) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,(R (R Z5757 u106 106) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2952 57),Z7017,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,Z4293,Z609,Z609⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5168 u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2310,Z6006,Z2310,Z2310⟩,⟨Z3380,(R Z7279 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R (R Z7693 u30 30) u46 46),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4587 u106 106) u127 127),Z915,Z915⟩,⟨Z1765,(R Z5373 u106 106),Z1765,Z1765⟩,⟨Z2634,Z6406,Z2634,Z2634⟩⟩,⟨⟨Z243,Z3831,Z243,Z243⟩,⟨(R Z1100 u30 30),(R Z4770 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5659 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),(R Z6769 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z453,(R (R Z4048 u78 78) u127 127),Z453,Z453⟩,⟨(R u57 Z1242 57),(R (R Z4892 u78 78) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3094 124),Z7086,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z663,Z4390,Z663,Z663⟩,⟨Z1464,(R Z5204 u120 120),Z1464,Z1464⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨Z3427,(R Z7392 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R Z7756 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z4630,Z970,Z970⟩,⟨Z1814,(R Z5410 u126 126),Z1814,Z1814⟩,⟨Z2679,Z6486,Z2679,Z2679⟩⟩,⟨⟨(R Z306 u15 15),Z3879,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1123,(R Z4793 u78 78),Z1123,Z1123⟩,⟨Z1971,(R Z5696 u126 126),Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z6827,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4181 u126 126),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1310 u30 30),Z5082,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2162 u46 46),Z5823,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7130 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4475 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5257 u127 127),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2438,Z6162,Z2438,Z2438⟩,⟨Z3489,(R Z7447 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,Z7824,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z4692 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5537,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6570,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3981 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1160,(R Z4840 u78 78),Z1160,Z1160⟩,⟨Z2000,(R Z5723 u126 126),Z2000,Z2000⟩,⟨(R u57 Z2926 57),Z6898,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,(R Z5137 u127 127),Z1337,Z1337⟩,⟨(R Z2240 u123 123),(R (R Z5865 u120 120) u127 127),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3333,(R Z7168 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u32 Z772 32),Z4519,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1623 32),(R Z5281 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6254 u30 30),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3536,(R Z7524 u30 30),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3608,Z7654,(R u65 Z20 65)⟩,⟨Z890,(R Z4557 u106 106),Z890,Z890⟩,⟨Z1729,(R Z5336 u120 120),Z1729,Z1729⟩,⟨Z2585,Z6338,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R Z4752 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5565 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z6674 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),(R Z4028 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1200 32),(R Z4868 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2052 u48 48),(R Z5763 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2956 57),Z7056,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4306 u126 126),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u32 Z1405 32),(R Z5179 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2320 u46 46),Z6022,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7297 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R Z7733 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z4598,Z940,Z940⟩,⟨Z1788,(R (R Z5378 u106 106) u120 120),Z1788,Z1788⟩,⟨Z2649,(R Z6434 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z251,Z3837,Z251,Z251⟩,⟨Z1107,(R Z4775 u78 78),Z1107,Z1107⟩,⟨(R Z1949 u46 46),(R Z5666 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6789 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z464,Z4142,Z464,Z464⟩,⟨(R u57 Z1254 57),(R (R Z4897 u78 78) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),(R Z5794 u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3098 124),Z7109,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4406 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),Z5224,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,Z6118,Z2412,Z2412⟩,⟨Z3443,Z7423,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3713,(R Z7772 u46 46),(R u4 Z149 4)⟩,⟨(R u4 Z980 4),(R Z4644 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R Z5417 u126 126) u127 127),Z1818,Z1818⟩,⟨Z2696,Z6510,Z2696,Z2696⟩⟩,⟨⟨(R u79 Z316 79),Z3883,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1127,(R (R Z4798 u78 78) u127 127),Z1127,Z1127⟩,⟨Z1975,(R (R Z5703 u120 120) u126 126),Z1975,Z1975⟩,⟨Z2878,(R (R Z6844 u30 30) u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z526 79),Z4198,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1316,(R Z5105 u106 106),Z1316,Z1316⟩,⟨Z2196,(R Z5828 u120 120),Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z7134 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4493,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1555 32),Z5263,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2481 112),Z6182,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,(R Z7451 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3754,(R Z7837 u46 46),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4702 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5542 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6592,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3994 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,(R (R Z4848 u78 78) u127 127),Z1169,Z1169⟩,⟨Z2009,(R Z5731 u127 127),Z2009,Z2009⟩,⟨(R u121 Z2932 121),(R Z6928 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4248 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1368 91),Z5142,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2246,Z5958,Z2246,Z2246⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4530,Z811,Z811⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5288 u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2498 112),Z6274,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3550,(R Z7561 u46 46),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,Z7634,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4540 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5302 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6298,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3776,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1033 53),(R (R Z4713 u120 120) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1865,(R (R Z5549 u106 106) u126 126),Z1865,Z1865⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4007 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2022,(R Z5745 u126 126),Z2022,Z2022⟩,⟨(R u121 Z2941 121),(R Z6972 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4258,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),(R (R Z5156 u106 106) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2273 112),Z5978,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3357,(R Z7234 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7663 u46 46),(R u65 Z25 65)⟩,⟨Z901,(R Z4570 u106 106),Z901,Z901⟩,⟨Z1744,(R Z5362 u127 127),Z1744,Z1744⟩,⟨Z2607,(R Z6362 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1077,(R Z4760 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z5579 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z6702,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4041 u78 78) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),(R (R Z4875 u78 78) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2061 112),(R (R Z5777 u106 106) u126 126),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3011 57),(R Z7072 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4380,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R (R Z5188 u120 120) u126 126),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2330,Z6046,Z2330,Z2330⟩,⟨Z3415,Z7340,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R (R Z7744 u30 30) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z948 91),(R Z4613 u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,(R Z5386 u120 120),Z1797,Z1797⟩,⟨(R Z2665 u123 123),Z6462,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1116,(R (R Z4782 u78 78) u126 126),Z1116,Z1116⟩,⟨Z1959,Z5672,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z6803,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4158,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5064,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2131 u106 106),(R Z5806 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7115,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4416 u126 126),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1487,Z5230,Z1487,Z1487⟩,⟨(R (R Z2425 u15 15) u48 48),Z6138,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3458,Z7431,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R Z7804 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4673,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R Z5528 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),(R Z6538 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z334,Z3943,Z334,Z334⟩,⟨Z1137,(R Z4818 u78 78),Z1137,Z1137⟩,⟨Z1982,(R (R Z5713 u106 106) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2914 57),(R Z6859 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4214 u106 106),Z546,Z546⟩,⟨Z1328,(R Z5111 u120 120),Z1328,Z1328⟩,⟨Z2212,(R (R Z5837 u126 126) u127 127),Z2212,Z2212⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4510 u127 127),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u91 Z1590 91),(R Z5269 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2487 112),(R Z6218 u46 46),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,Z7499,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,(R Z7644 u30 30),(R u1 Z12 1)⟩,⟨Z864,(R Z4548 u126 126),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5308 u120 120) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6310 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z175,Z3783,Z175,Z175⟩,⟨(R u53 Z1043 53),(R (R Z4719 u120 120) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5554,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z6638 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4012 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R (R Z4859 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2027,(R (R Z5752 u126 126) u127 127),Z2027,Z2027⟩,⟨(R (R u121 Z2945 121) u123 123),Z7009,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z595,Z4278,Z595,Z595⟩,⟨(R u91 Z1384 91),(R Z5163 u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5994,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3375,(R Z7252 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7682 u46 46),(R u65 Z30 65)⟩,⟨Z911,(R (R Z4582 u106 106) u126 126),Z911,Z911⟩,⟨(R Z1762 u106 106),(R Z5369 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,(R Z6386 u46 46),Z2611,Z2611⟩⟩,⟨⟨Z228,Z3828,Z228,Z228⟩,⟨(R Z1097 u30 30),(R (R Z4766 u78 78) u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R (R Z5586 u126 126) u127 127),Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z6736,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,(R (R Z4045 u78 78) u127 127),Z440,Z440⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4882 u78 78) u127 127),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5782 u106 106) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7083,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z653,Z4386,Z653,Z653⟩,⟨Z1458,Z5199,Z1458,Z1458⟩,⟨Z2344,Z6078,Z2344,Z2344⟩,⟨Z3422,(R Z7366 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R Z7751 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z958 91),(R Z4620 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,(R Z5395 u126 126),Z1805,Z1805⟩,⟨Z2672,(R Z6478 u46 46),Z2672,Z2672⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1120,(R Z4788 u78 78),Z1120,Z1120⟩,⟨Z1966,(R Z5683 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z6821,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4170,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1280 121),(R Z5072 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),(R (R Z5812 u120 120) u126 126),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7124 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4420 u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1498,(R Z5248 u106 106),Z1498,Z1498⟩,⟨(R u112 Z2432 112),(R Z6154 u46 46),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3472,Z7441,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R Z7812 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4686 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5533,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3971 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1153,(R (R Z4825 u78 78) u127 127),Z1153,Z1153⟩,⟨Z1992,Z5719,Z1992,Z1992⟩,⟨(R u57 Z2920 57),Z6889,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4223,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1334,Z5132,Z1334,Z1334⟩,⟨(R Z2236 u123 123),(R (R Z5859 u120 120) u127 127),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3325,Z7155,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),(R Z4514 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1611 32),Z5277,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2491 112),Z6238,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3531,Z7507,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R (R Z7648 u30 30) u46 46),(R u1 Z16 1)⟩,⟨Z885,(R Z4552 u127 127),Z885,Z885⟩,⟨Z1720,(R Z5330 u106 106),Z1720,Z1720⟩,⟨Z2581,Z6330,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z192 1),Z3789,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1058 117),(R (R Z4731 u126 126) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z5561,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),(R Z6658 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4017 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1186,Z1186⟩,⟨Z2033,(R (R Z5759 u106 106) u126 126),Z2033,Z2033⟩,⟨(R u57 Z2953 57),(R Z7027 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4294,Z618,Z618⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5170 u126 126),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2316 u46 46),Z6010,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z7287 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7694 u30 30),(R u65 Z34 65)⟩,⟨Z916,(R (R Z4588 u106 106) u127 127),Z916,Z916⟩,⟨Z1773,(R Z5374 u106 106),Z1773,Z1773⟩,⟨Z2635,Z6418,Z2635,Z2635⟩⟩,⟨⟨Z248,Z3832,Z248,Z248⟩,⟨(R Z1101 u30 30),(R Z4772 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1946 u46 46),(R Z5661 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2789 117),(R Z6775 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨(R u57 Z1244 57),(R (R Z4893 u78 78) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z5790,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7087,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4392,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R Z5206 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2376 112),Z6106,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3428,Z7399,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R (R Z7759 u30 30) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R Z4634 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5411 u127 127),Z1815,Z1815⟩,⟨(R Z2690 u60 60),(R Z6494 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z307 u15 15),Z3880,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1124,(R Z4794 u78 78),Z1124,Z1124⟩,⟨Z1972,(R Z5697 u127 127),Z1972,Z1972⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6835 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4182 u126 126),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1311 u30 30),(R Z5086 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2189,(R Z5824 u120 120),Z2189,Z2189⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7131 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4478,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5258 u106 106),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u79 Z2440 79),Z6170,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3491,(R Z7448 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R Z7828 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z4693 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R Z5538 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6582,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3982 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1161,(R Z4844 u78 78),Z1161,Z1161⟩,⟨Z2001,(R Z5724 u127 127),Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4238 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R Z5138 u106 106),Z1338,Z1338⟩,⟨(R Z2241 u123 123),(R (R Z5868 u126 126) u127 127),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3335,(R Z7184 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4520,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5283 u126 126),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u112 Z2495 112),Z6262,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3538,(R Z7526 u30 30),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7655,(R u65 Z21 65)⟩,⟨Z891,(R Z4558 u106 106),Z891,Z891⟩,⟨Z1734,(R Z5338 u126 126),Z1734,Z1734⟩,⟨Z2599,Z6342,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z207 65),Z3800,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R Z4754 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5573 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6678,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4029 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1202 32),(R Z4870 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2055 u48 48),(R (R Z5764 u106 106) u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7058 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4310 u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1406 32),(R Z5181 u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2321,Z6030,Z2321,Z2321⟩,⟨Z3388,(R Z7303 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R Z7735 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z4601,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1789,(R (R Z5381 u106 106) u127 127),Z1789,Z1789⟩,⟨Z2658,Z6442,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3841,Z264,Z264⟩,⟨Z1108,(R Z4776 u78 78),Z1108,Z1108⟩,⟨(R Z1950 u46 46),(R Z5667 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2808 53),Z6794,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z466,Z4146,Z466,Z466⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2123 121),(R Z5795 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7110,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4407 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1474,(R Z5225 u106 106),Z1474,Z1474⟩,⟨Z2413,Z6122,Z2413,Z2413⟩,⟨Z3446,(R Z7424 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3719,(R Z7787 u46 46),(R u4 Z150 4)⟩,⟨(R u4 Z982 4),(R Z4645 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5522 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),Z6514,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u79 Z321 79),Z3884,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1128,(R Z4814 u78 78),Z1128,Z1128⟩,⟨Z1976,(R (R Z5704 u120 120) u127 127),Z1976,Z1976⟩,⟨(R Z2880 u64 64),(R Z6845 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4200,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1320,Z5106,Z1320,Z1320⟩,⟨Z2198,(R Z5830 u126 126),Z2198,Z2198⟩,⟨(R Z3233 u64 64),(R Z7135 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4498 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1557 32),(R Z5264 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6202,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3500,Z7458,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7838 u46 46),(R u68 Z167 68)⟩,⟨Z1023,(R Z4704 u126 126),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5543 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3996 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,(R (R Z4849 u78 78) u106 106),Z1172,Z1172⟩,⟨Z2010,Z5738,Z2010,Z2010⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4249 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1369 91),(R Z5146 u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2264 u48 48),Z5962,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3351,(R Z7198 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4533,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5290 u126 126),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6278 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3566,(R Z7568 u30 30),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R Z7639 u46 46),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z4545 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5303 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3778,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R Z4714 u120 120) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R Z5550 u106 106) u127 127),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4008 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1178,(R (R Z4855 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2024,(R Z5746 u127 127),Z2024,Z2024⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4266,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1378 91),Z5157,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5982,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7669 u46 46),(R u65 Z26 65)⟩,⟨Z903,(R (R Z4573 u106 106) u120 120),Z903,Z903⟩,⟨Z1750,(R Z5363 u106 106),Z1750,Z1750⟩,⟨Z2608,Z6370,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1082,(R Z4762 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1917 117),(R Z5580 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4042 u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4878 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u112 Z2065 112),(R (R Z5778 u106 106) u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3013 57),Z7073,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z644,(R Z4381 u106 106),Z644,Z644⟩,⟨(R u124 Z1435 124),(R (R Z5189 u120 120) u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2334,Z6050,Z2334,Z2334⟩,⟨Z3417,(R Z7349 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R Z7745 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z952 91),(R Z4614 u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1799,(R Z5388 u126 126),Z1799,Z1799⟩,⟨Z2666,Z6470,Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3873,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1117,(R (R Z4783 u78 78) u127 127),Z1117,Z1117⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z6808 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4166,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5065,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,(R Z5807 u120 120),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7118 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4417 u127 127),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1495,(R Z5231 u120 120),Z1495,Z1495⟩,⟨(R u112 Z2428 112),Z6142,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3469,(R Z7434 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,Z7805,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5530 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z6546 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3954,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1146,(R Z4820 u78 78),Z1146,Z1146⟩,⟨Z1984,(R (R Z5715 u106 106) u126 126),Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z6874 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4218,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R Z5113 u126 126),Z1329,Z1329⟩,⟨Z2215,(R Z5855 u126 126),Z2215,Z2215⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4511 u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5272 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6222,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3527,(R Z7502 u30 30),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7645 u30 30),(R u1 Z13 1)⟩,⟨Z873,(R Z4549 u127 127),Z873,Z873⟩,⟨Z1706,(R (R Z5309 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2560,Z6318,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1044,(R (R Z4720 u120 120) u127 127),Z1044,Z1044⟩,⟨(R u53 Z1881 53),(R Z5555 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2747 117),Z6642,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z384,(R Z4013 u78 78),Z384,Z384⟩,⟨Z1182,(R (R Z4860 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2028,(R Z5753 u106 106),Z2028,Z2028⟩,⟨Z2946,Z7010,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4282,Z599,Z599⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5164 u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5998,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3376,(R (R Z7253 u30 30) u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7688 u30 30),(R u65 Z31 65)⟩,⟨Z913,(R (R Z4585 u106 106) u127 127),Z913,Z913⟩,⟨(R Z1763 u106 106),(R Z5371 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,Z6394,Z2613,Z2613⟩⟩,⟨⟨Z237,Z3829,Z237,Z237⟩,⟨(R Z1098 u30 30),(R (R Z4767 u78 78) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z5654,Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z6738 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z447,(R (R Z4046 u78 78) u127 127),Z447,Z447⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4889 u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2083,(R (R (R Z5784 u106 106) u120 120) u126 126),Z2083,Z2083⟩,⟨(R u124 Z3092 124),Z7084,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z654,Z4387,Z654,Z654⟩,⟨Z1459,Z5200,Z1459,Z1459⟩,⟨Z2345,Z6082,Z2345,Z2345⟩,⟨Z3424,(R Z7384 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7754 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z961 91),Z4626,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z5396 u127 127),Z1808,Z1808⟩,⟨Z2673,Z6481,Z2673,Z2673⟩⟩,⟨⟨(R Z302 u15 15),Z3877,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1121,(R (R Z4789 u78 78) u106 106),Z1121,Z1121⟩,⟨Z1968,(R Z5685 u126 126),Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z6824,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4174 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1288,Z5077,Z1288,Z1288⟩,⟨Z2160,(R (R Z5813 u120 120) u127 127),Z2160,Z2160⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7128 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4470,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1499,Z5249,Z1499,Z1499⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z6156 u46 46),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3475,(R Z7444 u30 30),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R Z7813 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4688 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5534,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z6558 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3978 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1154,(R Z4838 u78 78),Z1154,Z1154⟩,⟨Z1995,Z5720,Z1995,Z1995⟩,⟨(R u57 Z2921 57),Z6892,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4230,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R Z5134 u120 120),Z1335,Z1335⟩,⟨(R Z2238 u123 123),(R (R Z5862 u126 126) u127 127),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3327,Z7160,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4517,Z758,Z758⟩,⟨(R u32 Z1612 32),Z5279,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6242,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3533,(R Z7508 u46 46),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7649 u30 30),(R u1 Z17 1)⟩,⟨Z887,(R Z4553 u106 106),Z887,Z887⟩,⟨Z1723,Z5331,Z1723,Z1723⟩,⟨Z2582,(R Z6334 u46 46),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z193 1),Z3793,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1059 117),(R (R Z4732 u126 126) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R Z5562 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6662,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4018 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1191 32),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2042,(R (R Z5760 u106 106) u127 127),Z2042,Z2042⟩,⟨(R u57 Z2954 57),Z7028,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z619,(R Z4298 u120 120),Z619,Z619⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5171 u127 127),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2318 u46 46),(R Z6014 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R Z7288 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7702,Z35⟩,⟨Z917,Z4590,Z917,Z917⟩,⟨Z1782,(R Z5376 u106 106),Z1782,Z1782⟩,⟨Z2639,Z6422,Z2639,Z2639⟩⟩,⟨⟨Z249,Z3833,Z249,Z249⟩,⟨(R Z1102 u30 30),(R Z4773 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1947,(R Z5662 u127 127),Z1947,Z1947⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6783 u30 30),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z461,Z4126,Z461,Z461⟩,⟨(R u57 Z1245 57),(R (R Z4894 u78 78) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),Z5791,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7091 u46 46),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4398,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),(R Z5207 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6110,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,(R Z7760 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R Z4641 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R (R Z5413 u120 120) u126 126),Z1816,Z1816⟩,⟨(R Z2692 u60 60),Z6502,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u79 Z309 79),Z3881,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1125,(R (R Z4795 u78 78) u120 120),Z1125,Z1125⟩,⟨Z1973,(R Z5700 u126 126),Z1973,Z1973⟩,⟨Z2865,(R Z6839 u30 30),Z2865,Z2865⟩⟩,⟨⟨Z523,(R Z4186 u127 127),Z523,Z523⟩,⟨(R Z1313 u30 30),(R Z5087 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2190,(R Z5826 u126 126),Z2190,Z2190⟩,⟨Z3228,(R Z7132 u30 30),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z5259,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u79 Z2442 79),Z6174,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3493,(R (R Z7449 u30 30) u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R Z7833 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z4694 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z5540 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R Z6586 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3984 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1162,(R (R Z4845 u78 78) u120 120),Z1162,Z1162⟩,⟨Z2004,(R Z5728 u120 120),Z2004,Z2004⟩,⟨(R u57 Z2928 57),(R Z6907 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4245 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,Z5139,Z1339,Z1339⟩,⟨Z2242,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2242,Z2242⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4522,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5284 u127 127),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6266,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3540,Z7536,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7656 u46 46),(R u65 Z22 65)⟩,⟨Z895,(R Z4565 u106 106),Z895,Z895⟩,⟨Z1735,(R Z5339 u127 127),Z1735,Z1735⟩,⟨Z2600,Z6350,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R Z4756 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5575 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),Z6682,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4031 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R Z4871 u78 78),Z1205,Z1205⟩,⟨(R Z2056 u48 48),(R (R Z5766 u106 106) u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7064 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4312 u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5182 u127 127),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2323,Z6034,Z2323,Z2323⟩,⟨Z3390,Z7309,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R Z7736 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z942 u27 27),Z4602,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1790,Z5382,Z1790,Z1790⟩,⟨(R Z2660 u123 123),Z6450,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1110,(R Z4778 u78 78),Z1110,Z1110⟩,⟨Z1951,(R (R Z5668 u106 106) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z6798,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z469,(R Z4149 u106 106),Z469,Z469⟩,⟨(R u121 Z1268 121),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7112,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4408 u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1476,Z5226,Z1476,Z1476⟩,⟨Z2415,Z6126,Z2415,Z2415⟩,⟨Z3451,Z7425,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3722,Z7797,(R u4 Z151 4)⟩,⟨(R u4 Z984 4),(R Z4646 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z5523,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2701 124),(R Z6518 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u79 Z322 79),Z3885,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1129,(R Z4815 u78 78),Z1129,Z1129⟩,⟨Z1977,(R (R Z5707 u126 126) u127 127),Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R Z6846 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4206,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1325,Z5107,Z1325,Z1325⟩,⟨Z2199,(R Z5831 u127 127),Z2199,Z2199⟩,⟨(R Z3234 u64 64),Z7139,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4505 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1562 32),(R Z5266 u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2484 112),Z6206,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,(R Z7464 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3757,(R Z7843 u46 46),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z4705 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R Z5545 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4001 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1173,(R Z4850 u78 78),Z1173,Z1173⟩,⟨Z2012,(R Z5741 u126 126),Z2012,Z2012⟩,⟨(R u121 Z2934 121),(R Z6936 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4250 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1370 91),(R Z5147 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u60 60),Z5966,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3352,(R Z7205 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5291 u127 127),Z1659,Z1659⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6280 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3568,(R Z7591 u30 30),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z7640,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4546 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5305 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6306,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1039 53),(R (R Z4716 u120 120) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1874 53),Z5551,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6630,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4009 u78 78) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R (R Z4857 u78 78) u126 126),Z1179,Z1179⟩,⟨Z2025,(R (R Z5748 u120 120) u126 126),Z2025,Z2025⟩,⟨(R u121 Z2943 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4273 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1379 91),Z5159,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2275 112),Z5986,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3372,(R Z7244 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7675,(R u65 Z28 65)⟩,⟨Z905,(R (R Z4574 u106 106) u120 120),Z905,Z905⟩,⟨(R Z1760 u106 106),Z5364,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2609,Z6374,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,(R Z4763 u78 78),Z1088,Z1088⟩,⟨Z1924,(R (R Z5582 u120 120) u126 126),Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z6725,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4043 u78 78) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1231 u120 120),(R (R Z4879 u78 78) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u112 Z2067 112),(R (R Z5779 u106 106) u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7077,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z645,(R Z4382 u106 106),Z645,Z645⟩,⟨(R u124 Z1436 124),(R (R Z5192 u126 126) u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2339,Z6054,Z2339,Z2339⟩,⟨Z3418,(R Z7353 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R Z7749 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z954 91),(R Z4616 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,(R Z5389 u127 127),Z1802,Z1802⟩,⟨Z2667,Z6474,Z2667,Z2667⟩⟩,⟨⟨(R Z280 u78 78),Z3874,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1118,(R Z4785 u78 78),Z1118,Z1118⟩,⟨Z1963,(R Z5678 u126 126),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6818,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4168,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5067,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2157 u46 46),(R Z5809 u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7119,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4418 u127 127),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1496,(R Z5233 u126 126),Z1496,Z1496⟩,⟨(R u112 Z2429 112),Z6146,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3470,Z7439,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3730,Z7806,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z4678 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5531 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z6550 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3966 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1150,(R (R Z4822 u78 78) u120 120),Z1150,Z1150⟩,⟨Z1986,(R (R Z5716 u106 106) u127 127),Z1986,Z1986⟩,⟨(R u57 Z2917 57),(R Z6879 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4219,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R Z5114 u127 127),Z1330,Z1330⟩,⟨Z2224,(R Z5856 u127 127),Z2224,Z2224⟩,⟨Z3319,(R Z7148 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z755 79),(R Z4512 u127 127),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1593 79),(R (R Z5275 u106 106) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 Z2489 112),Z6226,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3528,Z7503,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7646 u30 30),(R u1 Z14 1)⟩,⟨Z879,(R Z4550 u127 127),Z879,Z879⟩,⟨Z1712,(R (R Z5312 u126 126) u127 127),Z1712,Z1712⟩,⟨Z2576,Z6322,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R (R Z4729 u126 126) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R Z5557 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6646,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,(R Z4015 u78 78),Z387,Z387⟩,⟨Z1183,(R (R Z4862 u78 78) u106 106),Z1183,Z1183⟩,⟨Z2029,(R Z5756 u106 106),Z2029,Z2029⟩,⟨(R u57 Z2951 57),Z7013,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z607,Z4290,Z607,Z607⟩,⟨(R (R u91 Z1390 91) u123 123),Z5166,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2295,Z6002,Z2295,Z2295⟩,⟨Z3378,(R Z7254 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7691 u30 30),(R u65 Z32 65)⟩,⟨Z914,(R (R Z4586 u106 106) u127 127),Z914,Z914⟩,⟨(R Z1764 u106 106),(R Z5372 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6402,Z2623,Z2623⟩⟩,⟨⟨Z242,Z3830,Z242,Z242⟩,⟨Z1099,(R Z4768 u78 78),Z1099,Z1099⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z6744 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z450,(R (R Z4047 u78 78) u127 127),Z450,Z450⟩,⟨Z1235,(R (R Z4890 u78 78) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3093 124),(R Z7085 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z657,Z4388,Z657,Z657⟩,⟨Z1461,Z5202,Z1461,Z1461⟩,⟨Z2346,(R Z6086 u46 46),Z2346,Z2346⟩,⟨Z3425,(R Z7388 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R (R Z7755 u30 30) u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,Z4629,Z966,Z966⟩,⟨Z1813,(R Z5407 u127 127),Z1813,Z1813⟩,⟨Z2678,Z6482,Z2678,Z2678⟩⟩,⟨⟨(R Z303 u15 15),Z3878,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1122,(R Z4790 u78 78),Z1122,Z1122⟩,⟨Z1970,(R Z5686 u127 127),Z1970,Z1970⟩,⟨(R u117 Z2845 117),(R Z6825 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4175 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1302,Z5080,Z1302,Z1302⟩,⟨(R Z2161 u46 46),(R (R Z5816 u126 126) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7129 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4473 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1531,(R Z5256 u126 126),Z1531,Z1531⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6158,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3488,(R Z7445 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R Z7823 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z4690 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5536,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R Z6562 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3980 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1158,(R (R Z4839 u78 78) u106 106),Z1158,Z1158⟩,⟨Z1998,(R Z5721 u120 120),Z1998,Z1998⟩,⟨(R u57 Z2922 57),Z6893,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4233,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,(R Z5136 u126 126),Z1336,Z1336⟩,⟨(R Z2239 u123 123),(R (R Z5864 u120 120) u126 126),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3331,(R Z7163 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z770 32),Z4518,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),Z5280,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2493 112),Z6246,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3534,(R Z7518 u46 46),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7650 u30 30),(R u1 Z18 1)⟩,⟨Z888,(R Z4554 u106 106),Z888,Z888⟩,⟨Z1724,Z5335,Z1724,Z1724⟩,⟨Z2584,(R Z6336 u46 46),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z202 65),Z3794,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4751 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5564 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4020 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,(R Z5762 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2955 57),(R Z7031 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4305 u126 126),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R Z2319 u46 46),Z6018,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z7296,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R Z7708 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z4592,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1787,(R Z5377 u106 106),Z1787,Z1787⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨Z250,Z3835,Z250,Z250⟩,⟨Z1104,(R (R Z4774 u78 78) u106 106),Z1104,Z1104⟩,⟨(R Z1948 u46 46),(R Z5664 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6787,Z2806,Z2806⟩⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,⟨(R u57 Z1253 57),(R (R Z4896 u78 78) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z5792 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7108 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4405 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),Z5223,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3441,(R Z7413 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3710,(R (R Z7763 u30 30) u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R Z4642 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R (R Z5414 u120 120) u127 127),Z1817,Z1817⟩,⟨(R u124 Z2694 124),Z6506,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u79 Z315 79),Z3882,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1126,(R (R Z4797 u78 78) u126 126),Z1126,Z1126⟩,⟨Z1974,(R Z5701 u127 127),Z1974,Z1974⟩,⟨Z2866,(R Z6843 u30 30),Z2866,Z2866⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4190,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1314 u30 30),Z5104,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2194,(R Z5827 u127 127),Z2194,Z2194⟩,⟨Z3230,(R (R Z7133 u30 30) u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z746 79),Z4490,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R u79 Z2445 79),Z6178,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3495,(R Z7450 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3753,Z7834,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4701 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z5541 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6588 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3993 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1163,(R (R Z4847 u78 78) u126 126),Z1163,Z1163⟩,⟨Z2008,(R Z5730 u126 126),Z2008,Z2008⟩,⟨(R u57 Z2929 57),(R Z6913 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4246 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,Z5140,Z1340,Z1340⟩,⟨Z2244,Z5954,Z2244,Z2244⟩,⟨Z3339,(R Z7192 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4524,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5287,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6270,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3546,(R Z7542 u46 46),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7657,(R u65 Z23 65)⟩,⟨Z897,(R Z4566 u106 106),Z897,Z897⟩,⟨Z1736,(R Z5353 u106 106),Z1736,Z1736⟩,⟨Z2601,Z6354,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4758 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R Z5576 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),(R Z6690 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4033 u78 78) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,(R (R Z4872 u78 78) u120 120),Z1209,Z1209⟩,⟨(R u112 Z2058 112),(R (R Z5767 u106 106) u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4374,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5183 u120 120),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2326,Z6038,Z2326,Z2326⟩,⟨Z3412,(R Z7333 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R (R Z7737 u30 30) u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z945 91),Z4604,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1792,Z5384,Z1792,Z1792⟩,⟨(R Z2661 u123 123),(R Z6454 u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z275 u78 78),Z3861,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1113,(R Z4779 u78 78),Z1113,Z1113⟩,⟨Z1954,(R (R Z5670 u106 106) u126 126),Z1954,Z1954⟩,⟨(R u53 Z2810 53),Z6799,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4150 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5803 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7113,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4413 u126 126),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1479,Z5227,Z1479,Z1479⟩,⟨Z2418,(R Z6130 u30 30),Z2418,Z2418⟩,⟨Z3454,Z7428,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,Z7800,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z4647 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5524,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2706 124),Z6522,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u79 Z327 79),Z3886,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1134,(R (R Z4816 u78 78) u106 106),Z1134,Z1134⟩,⟨Z1979,(R Z5708 u106 106),Z1979,Z1979⟩,⟨(R Z2883 u64 64),(R Z6852 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4210,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1326,Z5109,Z1326,Z1326⟩,⟨Z2207,(R (R Z5833 u120 120) u126 126),Z2207,Z2207⟩,⟨(R Z3235 u64 64),Z7140,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4506 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1568,(R Z5267 u127 127),Z1568,Z1568⟩,⟨(R u112 Z2485 112),Z6210,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R Z7470 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3763,(R Z7844 u46 46),(R u68 Z169 68)⟩,⟨(R u53 Z1030 53),(R Z4706 u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1863 68),(R Z5546 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z6610,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4004 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z4851 u78 78),Z1175,Z1175⟩,⟨Z2016,(R Z5742 u127 127),Z2016,Z2016⟩,⟨(R u121 Z2939 121),Z6940,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4251 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1372 91),(R Z5149 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2267 u48 48) u60 60),Z5970,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3353,(R Z7211 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z819 1),Z4536,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2502 112),Z6286,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3569,(R Z7627 u46 46),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34683 ok34683)
