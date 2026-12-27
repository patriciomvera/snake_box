import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s17044 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95665834098734) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 828744798566613014) (lf 33538124849165) (lf 33538124849165)) (lf 977398781112287384) (lf 3342673)) (node (node (lf 11476770955) (lf 102262903521338) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930775) (lf 972878680487821344) (lf 34638441930775) (lf 34638441930775)) (lf 1108013067185733798) (lf 837764097751072812)) (node (node (lf 5838921751) (lf 96763667415072) (lf 5838921751) (lf 5838921751)) (lf 14295834821) (lf 2023603) (lf 102263641997370)) (node (node (lf 3422871587) (lf 990869989521358862) (lf 3422871587) (lf 3422871587)) (lf 14295916739) (lf 3195149) (lf 9060728944))) (node (node (node (lf 1597579) (lf 12080234548) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 8191147084731138834454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832853205) (lf 3514795)) (node (node (lf 783705509597364358) (lf 117661971955796) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511308765289616048152) (lf 999913472794427424) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 909387) (lf 837765197262700590)) (node (node (lf 5973155865) (lf 675616912067182604) (lf 5973155865) (lf 5973155865)) (lf 4899528773) (lf 8121147495) (lf 917509)) (node (node (lf 11611218085) (lf 999877188910546958) (lf 11611218085) (lf 11611218085)) (lf 102762974726246480931749908) (lf 3244321) (lf 94566321930284))) (node (node (node (lf 188423) (lf 98964368916532) (lf 188423) (lf 188423)) (node (lf 11879686313) (lf 8191291199919214952470) (lf 11879686313) (lf 11879686313)) (lf 14967062742) (lf 3252619)) (node (node (lf 11879456911) (lf 14630764634) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 882802288551755824) (lf 68723570860077) (lf 68723570860077)) (lf 7584194605) (lf 954862085975212084)) (node (node (lf 14698373275) (lf 7674701295563557027852) (lf 14698373275) (lf 14698373275)) (lf 15638012101) (lf 1024123) (lf 8926462030)) (node (node (lf 3825541157) (lf 5682272796012252938260) (lf 3825541157) (lf 3825541157)) (lf 103367511432038939215151126) (lf 3260721) (lf 963864886579478572))) (node (node (node (lf 1253511) (lf 116555749425206) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 891802890870751264) (lf 33538930286629) (lf 33538930286629)) (lf 134156258181316) (lf 3408255)) (node (node (lf 12013756563) (lf 116556689178708) (lf 12013756563) (lf 12013756563)) (node (lf 1564857) (lf 8191345261806441168952) (lf 1564857) (lf 1564857)) (lf 13577312605488510992464) (lf 116557158711350)) (node (node (lf 6375612431) (lf 8117243010447808053262) (lf 6375612431) (lf 6375612431)) (lf 100949364644899552838074382) (lf 115457101795695841518534718) (lf 117656804786262)) (node (node (lf 3959791659) (lf 792714902304587796) (lf 3959791659) (lf 3959791659)) (lf 9076798002144061571222) (lf 3195197) (lf 837765196524503086)))) (node (node (node (node (lf 286739) (lf 12080037940) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 972859988789952534) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 104576584825608357357961242) (lf 3490135)) (node (node (lf 13624369291) (lf 981886980865081402) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 122052099407904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66527500755017) (lf 954857684640038917)) (node (node (lf 963853893275631750) (lf 855785090914435128) (lf 963853893275631750) (lf 963853893275631750)) (lf 56630687899719) (lf 1126035163149123762) (lf 1089614)) (node (node (lf 12013854883) (lf 7969732108252646506510) (lf 12013854883) (lf 12013854883)) (lf 14430134419) (lf 3244303) (lf 9060728952))) (node (node (node (lf 7158066364012550996100) (lf 12080513076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 8560117995003019984918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1826911) (lf 3342697)) (node (node (lf 1187857) (lf 14228062292) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 6789194542823244169252) (lf 33539064487979) (lf 33539064487979)) (lf 614443) (lf 981880385338818606)) (node (node (lf 12416393365) (lf 792710503452639244) (lf 12416393365) (lf 12416393365)) (lf 5436416069) (lf 8523800663) (lf 983045)) (node (node (lf 30239724216359) (lf 8117423154432903200782) (lf 30239724216359) (lf 30239724216359)) (lf 9003002018649834406084) (lf 3260709) (lf 116559775957036))) (node (node (node (lf 1237127) (lf 12482723894) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 855768595756744730) (lf 3691421747) (lf 3691421747)) (lf 1827033) (lf 3449251)) (node (node (lf 14027202705) (lf 983152) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 990888681219260464) (lf 1564735) (lf 1564735)) (lf 7584211047) (lf 98964972896308)) (node (node (lf 120956615032972) (lf 666610812324053006) (lf 120956615032972) (lf 120956615032972)) (lf 1663051) (lf 2056411) (lf 963886877416013908)) (node (node (lf 11342766245) (lf 8191029990041315360788) (lf 11342766245) (lf 11342766245)) (lf 122610110882003) (lf 3359031) (lf 981879285088993324))) (node (node (node (lf 1384581) (lf 8322482230) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337364) (lf 855775192826560544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134156257886372) (lf 3539327)) (node (node (lf 10182836929063844724740) (lf 981902374967394390) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1597507) (lf 8191345265104976052286) (lf 1597507) (lf 1597507)) (lf 958547) (lf 119855827861558)) (node (node (lf 6375563287) (lf 6493947546356924235790) (lf 6375563287) (lf 6375563287)) (lf 1513254010252492816) (lf 3260675) (lf 1035947770123173978)) (node (node (lf 11745468587) (lf 7674701299961603538964) (lf 11745468587) (lf 11745468587)) (lf 66526426882133) (lf 3350935) (lf 11677925422)))) (node (node (node (node (lf 1138821) (lf 98964502659124) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 7010501420816051503126) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 120410684874907) (lf 3293529)) (node (node (lf 1206988890464952324) (lf 102262903865402) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1515577) (lf 972881979022753824) (lf 1515577) (lf 1515577)) (lf 15638257833) (lf 981879285827190828)) (node (node (lf 2214797335) (lf 972881979761164350) (lf 2214797335) (lf 2214797335)) (lf 98531217821732469624815622) (lf 8389566549) (lf 14362386518)) (node (node (lf 29140078370853) (lf 7010555459613533536270) (lf 29140078370853) (lf 29140078370853)) (lf 51133264076883) (lf 3277077) (lf 810742494550982700))) (node (node (node (lf 303109) (lf 98964368638004) (lf 303109) (lf 303109)) (node (lf 62125695688721) (lf 7674701301061115166742) (lf 62125695688721) (lf 62125695688721)) (lf 69825364451407) (lf 3375473)) (node (node (lf 5435957263) (lf 14362214486) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550600218) (lf 7674701308757696561188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941707) (lf 98964972421172)) (node (node (lf 1269787) (lf 7010501415318493364236) (lf 1269787) (lf 1269787)) (lf 7047094345) (lf 7986667575) (lf 1089660)) (node (node (lf 127005338427555) (lf 7674728318260832927758) (lf 127005338427555) (lf 127005338427555)) (lf 9003002018649834291348) (lf 3227943) (lf 11543707692))) (node (node (node (lf 598021) (lf 14362001462) (lf 598021) (lf 598021)) (node (lf 12550840499) (lf 7010555466210603302938) (lf 12550840499) (lf 12550840499)) (lf 1777873) (lf 3391869)) (node (node (lf 5570224147) (lf 1032312) (lf 5570224147) (lf 5570224147)) (node (lf 69823216705583) (lf 7969849220534656024624) (lf 69823216705583) (lf 69823216705583)) (lf 8523735143) (lf 98965107228724)) (node (node (lf 2214813719) (lf 675618011578810382) (lf 2214813719) (lf 2214813719)) (lf 44535523139599) (lf 14020088513050675347548) (lf 1035944471588290644)) (node (node (lf 11879653541) (lf 792714901499150356) (lf 11879653541) (lf 11879653541)) (lf 122610110881943) (lf 3277113) (lf 810743594062610478))) (node (node (node (lf 1384601) (lf 117660227125306) (lf 1384601) (lf 1384601)) (node (lf 828761849185206420) (lf 828759092217905184) (lf 828761849185206420) (lf 828761849185206420)) (lf 108203214782563847118798886) (lf 116557292929029)) (node (node (lf 14295408787) (lf 119855224062042) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 8117504250012521594950) (lf 14161584323) (lf 14161584323)) (lf 974899) (lf 9060614198)) (node (node (lf 6375530511) (lf 8191048001141289992206) (lf 6375530511) (lf 6375530511)) (lf 6107603027) (lf 3383707) (lf 119855828140122)) (node (node (lf 11745452195) (lf 693636808134836246) (lf 11745452195) (lf 11745452195)) (lf 12691760790363645214744) (lf 3227973) (lf 95665833754670)))) (node (node (node (node (lf 1204359) (lf 8043618184630142189620) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 792716001816215574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9224362949183415074970) (lf 3440987)) (node (node (lf 1171471) (lf 917582) (lf 1171471) (lf 1171471)) (node (lf 66524279119897) (lf 936857579513495584) (lf 66524279119897) (lf 66524279119897)) (lf 893003) (lf 94566321848325)) (node (node (lf 3825410069) (lf 5534662810227242549260) (lf 3825410069) (lf 3825410069)) (lf 1035937878814244998) (lf 2007221) (lf 14630469639)) (node (node (lf 95119098552483) (lf 7010591488410552565774) (lf 95119098552483) (lf 95119098552483)) (lf 48933972254741) (lf 3277079) (lf 810742499248603180))) (node (node (node (lf 1351813) (lf 981883682330198068) (lf 1351813) (lf 1351813)) (node (lf 11216124826914660876304) (lf 8560145016600784257046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6376054863) (lf 3482023)) (node (node (lf 3288604689) (lf 126458467762266) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998013082) (lf 8191246172719034187814) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1663147) (lf 12080021509)) (node (node (lf 12550627475) (lf 7674638245168773726220) (lf 12550627475) (lf 12550627475)) (lf 14564270279) (lf 13872496543863466164312) (lf 1032199)) (node (node (lf 2751782949) (lf 8117504219226196017166) (lf 2751782949) (lf 2751782949)) (lf 52232775720983) (lf 3522861) (lf 94565516820524))) (node (node (node (lf 598041) (lf 983094) (lf 598041) (lf 598041)) (node (lf 12550824083) (lf 8191183115727181119514) (lf 12550824083) (lf 12550824083)) (lf 15906709669) (lf 3506557)) (node (node (lf 14161191059) (lf 119855089664078) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 8191345257408394657840) (lf 8523341879) (lf 8523341879)) (lf 8523735087) (lf 1089590)) (node (node (lf 2214780943) (lf 675618013457858574) (lf 2214780943) (lf 2214780943)) (lf 52232104501263) (lf 14093884496544902529118) (lf 116557293224020)) (node (node (lf 15637815465) (lf 1044916484389994516) (lf 15637815465) (lf 15637815465)) (lf 122609976533143) (lf 3440955) (lf 810743598894448686))) (node (node (node (lf 1006739467) (lf 12483231802) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476296204436) (lf 972874282441244704) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 128108608413863) (lf 9060728837)) (node (node (lf 7822230218758660702340) (lf 747675610113163278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11953868501719538221060) (lf 8191345275000580702288) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023669) (lf 12483338298)) (node (node (lf 10551960982613441822734) (lf 78069352366094) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 6107586627) (lf 3260681) (lf 126452897906790)) (node (node (lf 1417261) (lf 8117261029244364079126) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 3211591) (lf 981880384332185646))))) (node (node (node (node (node (lf 155659) (lf 95665968316462) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 82467398877206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1794139) (lf 3424597)) (node (node (lf 13624254603) (lf 102263037739066) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 999900278654697504) (lf 31339772698647) (lf 31339772698647)) (lf 1108016365720617126) (lf 11543085061)) (node (node (lf 84023517546404981246148614) (lf 138001460477984) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 954873085387358340) (lf 2056403) (lf 102263507845178)) (node (node (lf 11208532131) (lf 999877188910317582) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 3244301) (lf 8322482181))) (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 7010591492808599076886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810651) (lf 3359079)) (node (node (lf 79174434898054) (lf 119860995244116) (lf 79174434898054) (lf 79174434898054)) (node (lf 12416622761) (lf 1044949469739221024) (lf 12416622761) (lf 12416622761)) (lf 909355) (lf 11678031918)) (node (node (lf 10268893333) (lf 7010438364923710062604) (lf 10268893333) (lf 10268893333)) (lf 5436416071) (lf 8121147479) (lf 1089648)) (node (node (lf 12148121765) (lf 7231979438893234110478) (lf 12148121765) (lf 12148121765)) (lf 119311307530389) (lf 3277089) (lf 102266124582956))) (node (node (node (lf 319495) (lf 98964503134260) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 8560262110191096102934) (lf 11879686289) (lf 11879686289)) (lf 14967087321) (lf 3375481)) (node (node (lf 14026940559) (lf 15435956326) (lf 14026940559) (lf 14026940559)) (node (lf 68723570810925) (lf 891809487940714544) (lf 68723570810925) (lf 68723570810925)) (lf 8389500973) (lf 963869285364187188)) (node (node (lf 981886983751221386) (lf 7969849200743446724620) (lf 981886983751221386) (lf 981886983751221386)) (lf 14564335817) (lf 1040507) (lf 8926494798)) (node (node (lf 3825606697) (lf 675621310113693716) (lf 3825606697) (lf 3825606697)) (lf 103367511405016791359471638) (lf 3309873) (lf 963864886713696300))) (node (node (node (lf 1384583) (lf 117655797940278) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 972867685371379744) (lf 33538930286613) (lf 33538930286613)) (lf 134156258181284) (lf 3441023)) (node (node (lf 14161240211) (lf 116556689244244) (lf 14161240211) (lf 14161240211)) (node (lf 1564849) (lf 936853181466918972) (lf 1564849) (lf 1564849)) (lf 13577312605488510992432) (lf 116557292929078)) (node (node (lf 6375858209) (lf 8191029986742780477454) (lf 6375858209) (lf 6375858209)) (lf 1712209) (lf 3162371) (lf 117656804851798)) (node (node (lf 3959808043) (lf 7010555462912068419604) (lf 3959808043) (lf 3959808043)) (lf 9076770979996205891734) (lf 3244349) (lf 116559910174766)))) (node (node (node (node (lf 548883) (lf 954862082686631988) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 990874387567869974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 104576584825608357357895706) (lf 3211609)) (node (node (lf 1155085) (lf 981886981804605498) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 882809985133166624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 66528037642313) (lf 954857687928700972)) (node (node (lf 117657945956486) (lf 882806688678707256) (lf 117657945956486) (lf 117657945956486)) (lf 56630151012419) (lf 8389599349) (lf 1105998)) (node (node (lf 801734203301724323) (lf 8191093037137563779086) (lf 801734203301724323) (lf 801734203301724323)) (lf 14698569923) (lf 3178773) (lf 9060728956))) (node (node (node (lf 1089541) (lf 12080578612) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 855766396733718550) (lf 1450033) (lf 1450033)) (lf 52232909938767) (lf 3391851)) (node (node (lf 1140973581) (lf 14228095060) (lf 1140973581) (lf 1140973581)) (node (lf 33539064422427) (lf 792723698397610020) (lf 33539064422427) (lf 33539064422427)) (lf 109412288176133264657432618) (lf 95666572230702)) (node (node (lf 14563877013) (lf 855760899175350284) (lf 14563877013) (lf 14563877013)) (lf 5973286981) (lf 8523800631) (lf 1089656)) (node (node (lf 56628540203047) (lf 8191210130727875624974) (lf 56628540203047) (lf 56628540203047)) (lf 8117540287063797563540) (lf 3309861) (lf 117659287601196))) (node (node (node (lf 1368199) (lf 102262903357494) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 990876586591125530) (lf 3959857203) (lf 3959857203)) (lf 1827025) (lf 3187075)) (node (node (lf 936845489248256140) (lf 1015920) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576148527) (lf 999895880608219184) (lf 34638576148527) (lf 34638576148527)) (lf 8523751535) (lf 98964972961844)) (node (node (lf 14765211796) (lf 6493920524759159963662) (lf 14765211796) (lf 14765211796)) (lf 6107553867) (lf 2056379) (lf 963886877550231636)) (node (node (lf 11879653543) (lf 8559964871516177481748) (lf 11879653543) (lf 11879653543)) (lf 119311441748167) (lf 3408183) (lf 981879285223211052))) (node (node (node (lf 1253521) (lf 8456699958) (lf 1253521) (lf 1253521)) (node (lf 93091568007182266614972436) (lf 936839987327189024) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1892455) (lf 8925921287)) (node (node (lf 10182981044251920580612) (lf 117656200806486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4765294659) (lf 7674737355146901635140) (lf 4765294659) (lf 4765294659)) (lf 958515) (lf 126452763508790)) (node (node (lf 4228079631) (lf 6789095451536813932558) (lf 4228079631) (lf 4228079631)) (lf 14027391120) (lf 3293443) (lf 119855828041818)) (node (node (lf 11611234467) (lf 8560145015501272629268) (lf 11611234467) (lf 11611234467)) (lf 66526426882073) (lf 3547567) (lf 11677958190)))) (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 8191093041535610290198) (lf 1433647) (lf 1433647)) (lf 9224371956933029675210) (lf 3342681)) (node (node (lf 11610988683) (lf 102263038115898) (lf 11610988683) (lf 11610988683)) (node (lf 66524279136309) (lf 990896377800671264) (lf 66524279136309) (lf 66524279136309)) (lf 128108541313192) (lf 94565516541957)) (node (node (lf 3825410071) (lf 990896378270679102) (lf 3825410071) (lf 3825410071)) (lf 98531217821735768159698950) (lf 8389566517) (lf 14362402902)) (node (node (lf 88253503491431971867082756) (lf 7674638246268285353998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933972369429) (lf 3293461) (lf 98967589650476))) (node (node (node (lf 565253) (lf 8043735278220454035508) (lf 565253) (lf 565253)) (node (lf 62125695672361) (lf 7969849206241004863510) (lf 62125695672361) (lf 62125695672361)) (lf 6376087631) (lf 3408241)) (node (node (lf 2214731789) (lf 14362280022) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 7969849213937586257956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941675) (lf 98965106638900)) (node (node (lf 6107127827) (lf 7010510422517748121612) (lf 6107127827) (lf 6107127827)) (lf 7047159881) (lf 16577781975) (lf 1106044)) (node (node (lf 783718705347707014) (lf 8191237152325639897102) (lf 783718705347707014) (lf 783718705347707014)) (lf 1761367) (lf 3309863) (lf 11543740460))) (node (node (node (lf 335889) (lf 14630469686) (lf 335889) (lf 335889)) (node (lf 12148170915) (lf 7674638252865355120666) (lf 12148170915) (lf 12148170915)) (lf 122060556402896) (lf 3416479)) (node (node (lf 10134659219) (lf 1032316) (lf 10134659219) (lf 10134659219)) (node (lf 8523341883) (lf 8117423173124600873008) (lf 8523341883) (lf 8523341883)) (lf 7449927759) (lf 102263507337270)) (node (node (lf 2214813711) (lf 6051207674188580175886) (lf 2214813711) (lf 2214813711)) (lf 52232238784583) (lf 14020088513050675347516) (lf 116557158940756)) (node (node (lf 12416524453) (lf 855765297221861396) (lf 12416524453) (lf 12416524453)) (lf 135804250415303) (lf 3309881) (lf 98967723868206))) (node (node (node (lf 1646745) (lf 119859250413626) (lf 1646745) (lf 1646745)) (node (lf 1098979476296319140) (lf 96761050169376) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 108203214782563297027211302) (lf 117656804573189)) (node (node (lf 12147957909) (lf 119855224160346) (lf 12147957909) (lf 12147957909)) (node (lf 13624729795) (lf 8191327255104513048646) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 8926462006)) (node (node (lf 6375858199) (lf 738668406630514702) (lf 6375858199) (lf 6375858199)) (lf 5704933443) (lf 3178761) (lf 119855828156506)) (node (node (lf 12550791339) (lf 6493947550754970746902) (lf 12550791339) (lf 12550791339)) (lf 12691900403601495359512) (lf 3260741) (lf 954858786567913518)))) (node (node (node (node (lf 1597575) (lf 837768494254080052) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 7010555464011580047382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9224371956382669815962) (lf 3490139)) (node (node (lf 5301739535) (lf 983118) (lf 5301739535) (lf 5301739535)) (node (lf 11511025036863824265240) (lf 999907975236206624) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 892971) (lf 94566321848327)) (node (node (lf 5972893717) (lf 639588115048153100) (lf 5972893717) (lf 5972893717)) (lf 8486466154191170060422) (lf 16443416757) (lf 14630838362)) (node (node (lf 99517413499043) (lf 8191183109130111352846) (lf 99517413499043) (lf 99517413499043)) (lf 51132995510293) (lf 3490079) (lf 810742499382820908))) (node (node (node (lf 1613957) (lf 981883682867068980) (lf 1613957) (lf 1613957)) (node (lf 11879702701) (lf 7969885235038023893014) (lf 11879702701) (lf 11879702701)) (lf 8523604055) (lf 3391859)) (node (node (lf 5436088337) (lf 14630649946) (lf 5436088337) (lf 5436088337)) (node (lf 1126002723126591642) (lf 8191291208715307974694) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1126030764565676202) (lf 12080685108)) (node (node (lf 14698111123) (lf 8191147079233580695564) (lf 14698111123) (lf 14698111123)) (lf 15638012103) (lf 13872496543863466164280) (lf 1106046)) (node (node (lf 3288670247) (lf 8191291195521168441358) (lf 3288670247) (lf 3288670247)) (lf 48934106488855) (lf 3359023) (lf 94566322126892))) (node (node (node (lf 598057) (lf 1015862) (lf 598057) (lf 598057)) (node (lf 837768498751226002) (lf 855768595756974106) (lf 837768498751226002) (lf 837768498751226002)) (lf 16443580613) (lf 3539325)) (node (node (lf 10403111059) (lf 8322416718) (lf 10403111059) (lf 10403111059)) (node (lf 8523341871) (lf 855785088431390776) (lf 8523341871) (lf 8523341871)) (lf 7449731119) (lf 442375)) (node (node (lf 4228128791) (lf 7010438366023221690382) (lf 4228128791) (lf 4228128791)) (lf 100949364644900102929465414) (lf 14093884496544902529086) (lf 116557293256788)) (node (node (lf 15637881001) (lf 6493992585651732906004) (lf 15637881001) (lf 15637881001)) (lf 135804653068439) (lf 3506491) (lf 11677384750))) (node (node (node (lf 1812045835) (lf 12483264570) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 999895880608120864) (lf 31339772796967) (lf 31339772796967)) (lf 1108016365787996358) (lf 94566925910060)) (node (node (lf 1237015) (lf 999877189246369806) (lf 1237015) (lf 1237015)) (lf 1459212463387459588) (lf 2007251) (lf 12483354682)) (node (node (lf 158331889188880) (lf 855761998686978062) (lf 158331889188880) (lf 158331889188880)) (lf 6107586579) (lf 3293449) (lf 126452897923174)) (node (node (lf 33538393350181) (lf 8191048005539336503318) (lf 33538393350181) (lf 33538393350181)) (lf 14564384921) (lf 3227975) (lf 981880384600621102))))) (node (node (node (node (node (lf 286731) (lf 95665968349230) (lf 286731) (lf 286731)) (node (lf 90673421184014633310388236) (lf 855766396733489174) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 52233044189267) (lf 3408215)) (node (node (lf 10403045515) (lf 954865383100809274) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508519) (lf 1044936275599491104) (lf 65424767508519) (lf 65424767508519)) (lf 1908841) (lf 11543085063)) (node (node (lf 118207768879251) (lf 120952923586592) (lf 118207768879251) (lf 118207768879251)) (lf 1630279) (lf 2056371) (lf 102263642095674)) (node (node (lf 11476967587) (lf 1044913185855111182) (lf 11476967587) (lf 11476967587)) (lf 14698602707) (lf 3260685) (lf 8322482183))) (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 7969822184643240591382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14832853205) (lf 3424615)) (node (node (lf 95667176464518) (lf 126458065109076) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716906541208) (lf 1044953867785797664) (lf 101716906541208) (lf 101716906541208)) (lf 811083) (lf 11678048302)) (node (node (lf 12416393367) (lf 8191029985643268849676) (lf 12416393367) (lf 12416393367)) (lf 5973286983) (lf 8121147447) (lf 917511)) (node (node (lf 6641602578041397330052) (lf 7674701296663068655630) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119311307415701) (lf 3178789) (lf 837764096744439852))) (node (node (node (lf 581639) (lf 98964503199796) (lf 581639) (lf 581639)) (node (lf 797232803100295312) (lf 792718200034033690) (lf 797232803100295312) (lf 797232803100295312)) (lf 1827037) (lf 3408249)) (node (node (lf 11879456909) (lf 15436054630) (lf 11879456909) (lf 11879456909)) (node (lf 1423171021246464044) (lf 936845484885508144) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1941677) (lf 981883683739484212)) (node (node (lf 10403094669) (lf 5534689832924518449166) (lf 10403094669) (lf 10403094669)) (lf 15638077641) (lf 1007707) (lf 9060712526)) (node (node (lf 7046832169) (lf 7010438369321756573716) (lf 7046832169) (lf 7046832169)) (lf 103367511432038939215052822) (lf 3277107) (lf 981879284283686956))) (node (node (node (lf 1646727) (lf 119854821228598) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 999889283538255904) (lf 31339638464533) (lf 31339638464533)) (lf 129757942939812) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 981902374027870294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515697) (lf 972881979022753852) (lf 1515697) (lf 1515697)) (lf 13577312605488510795824) (lf 117656670355510)) (node (node (lf 1812127759) (lf 8559964868217642598414) (lf 1812127759) (lf 1812127759)) (lf 62127843434569) (lf 3195139) (lf 117656804884566)) (node (node (lf 3959775267) (lf 7674674278363839266836) (lf 3959775267) (lf 3959775267)) (lf 9076798002144061472918) (lf 3277117) (lf 119858445107246)))) (node (node (node (node (lf 548899) (lf 981883680853508148) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 999881586956828694) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 104576584816600607743361050) (lf 3227993)) (node (node (lf 9887652990688889487364) (lf 102262903799866) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104703966975552176150) (lf 891817184522125344) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 66528037642281) (lf 963864887317676076)) (node (node (lf 117657878806662) (lf 999900278990553144) (lf 117657878806662) (lf 117657878806662)) (lf 56630687948871) (lf 8121131093) (lf 14228168788)) (node (node (lf 1351717) (lf 8191102044336818536462) (lf 1351717) (lf 1351717)) (lf 14698569875) (lf 3195157) (lf 95669054717996))) (node (node (node (lf 106501) (lf 12080611380) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 999881586957058070) (lf 62125695688749) (lf 62125695688749)) (lf 69825364451415) (lf 3457387)) (node (node (lf 2214731791) (lf 14228111444) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665770) (lf 7010555471708161441828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1958125) (lf 95666572329006)) (node (node (lf 14564139161) (lf 936825693675978764) (lf 14564139161) (lf 14564139161)) (lf 7047028805) (lf 7986798679) (lf 983047)) (node (node (lf 88859811084653856798556166) (lf 8560145012202737745934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9003002018649834406036) (lf 3162407) (lf 119858310889516))) (node (node (node (lf 1630343) (lf 639030) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 999883785980084250) (lf 3959873587) (lf 3959873587)) (lf 14832836817) (lf 3219847)) (node (node (lf 1204243) (lf 1032304) (lf 1204243) (lf 1204243)) (node (lf 4228341815) (lf 1044931877553012784) (lf 4228341815) (lf 4228341815)) (lf 7584211023) (lf 98964368424965)) (node (node (lf 14765211788) (lf 8191020979543525720078) (lf 14765211788) (lf 14765211788)) (lf 14698504387) (lf 68727329235005) (lf 981901276059746388)) (node (node (lf 12416524455) (lf 693635708623208468) (lf 12416524455) (lf 12416524455)) (lf 122610110881991) (lf 3424567) (lf 94566322405420))) (node (node (node (lf 1384593) (lf 12482887738) (lf 1384593) (lf 1384593)) (node (lf 99517816152213) (lf 999890383049900064) (lf 99517816152213) (lf 99517816152213)) (lf 57731273252903) (lf 1105925)) (node (node (lf 10182981059645284720644) (lf 1035947769384976474) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 13356277955) (lf 8191246189211708604484) (lf 13356277955) (lf 13356277955)) (lf 974947) (lf 126452897726518)) (node (node (lf 6375563279) (lf 7010456380421731205134) (lf 6375563279) (lf 6375563279)) (lf 1728595) (lf 3416479) (lf 119855693889626)) (node (node (lf 12550774955) (lf 8191246162823429537812) (lf 12550774955) (lf 12550774955)) (lf 66526426865737) (lf 3178821) (lf 11677974574)))) (node (node (node (node (lf 1335429) (lf 7822257255745224917044) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 8191102048734865047574) (lf 26941189316623) (lf 26941189316623)) (lf 9224371956933029675162) (lf 3359067)) (node (node (lf 11611021453) (lf 14227767374) (lf 11611021453) (lf 11611021453)) (node (lf 66524279136297) (lf 999903577189629984) (lf 66524279136297) (lf 66524279136297)) (lf 909421) (lf 94565516541959)) (node (node (lf 5972893719) (lf 990906273875329104) (lf 5972893719) (lf 5972893719)) (lf 127008023044291) (lf 7852433461) (lf 14630469637)) (node (node (lf 10773096719422698307588) (lf 7969786151448175050766) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 51133264076869) (lf 3326229) (lf 8043591158634331406380))) (node (node (node (lf 1155205) (lf 954862085505450036) (lf 1155205) (lf 1155205)) (node (lf 62125695672337) (lf 8117423158830949711894) (lf 62125695672337) (lf 62125695672337)) (lf 8523604059) (lf 3441009)) (node (node (lf 3288473613) (lf 14362312790) (lf 3288473613) (lf 3288473613)) (node (lf 1126004372998078634) (lf 8117423166527531106340) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1958091) (lf 837768495663366196)) (node (node (lf 6107127819) (lf 792710504258076684) (lf 6107127819) (lf 6107127819)) (lf 13490512069) (lf 16577773782) (lf 1032197)) (node (node (lf 1035920284480454790) (lf 8117459183229922230286) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 48934106587207) (lf 3326247) (lf 11543756844))) (node (node (node (lf 598033) (lf 15435874358) (lf 598033) (lf 598033)) (node (lf 12148170899) (lf 7969786158045244817434) (lf 12148170899) (lf 12148170899)) (lf 843875) (lf 3441021)) (node (node (lf 10403094675) (lf 117655261069390) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 8191210149419573297200) (lf 4228309039) (lf 4228309039)) (lf 7449927727) (lf 102263641554998)) (node (node (lf 4228128795) (lf 6493929531958414721038) (lf 4228128795) (lf 4228128795)) (lf 44535523106831) (lf 14020088513050675216444) (lf 116557293158484)) (node (node (lf 15637749925) (lf 936830091722489876) (lf 15637749925) (lf 15637749925)) (lf 119311441649815) (lf 3359035) (lf 8043591159733843034158))) (node (node (node (lf 1646761) (lf 126456320278586) (lf 1646761) (lf 1646761)) (node (lf 1098979476296319124) (lf 855780690384781344) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 135805324288199) (lf 119855827861509)) (node (node (lf 14295441557) (lf 8456700016) (lf 14295441557) (lf 14295441557)) (node (lf 14161600707) (lf 8191345269503022563398) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 9060712502)) (node (node (lf 6375858191) (lf 792711602964267022) (lf 6375858191) (lf 6375858191)) (lf 5704933395) (lf 3211529) (lf 126452897808486)) (node (node (lf 12550758563) (lf 6789095455934860443670) (lf 12550758563) (lf 12550758563)) (lf 12691900403601361141784) (lf 3342661) (lf 963865986225324078)))) (node (node (node (node (lf 1204363) (lf 837768495059386420) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 7674638250666331865110) (lf 105015105872015) (lf 105015105872015)) (lf 1810525) (lf 3539291)) (node (node (lf 5301985295) (lf 1015886) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289750364184) (lf 1044943972181000224) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 909411) (lf 94567060717612)) (node (node (lf 3825475609) (lf 7010402336126691033100) (lf 3825475609) (lf 3825475609)) (lf 1035945575462789254) (lf 2023543) (lf 15435874309)) (node (node (lf 11611185315) (lf 8560117990604973473806) (lf 11611185315) (lf 11611185315)) (lf 102762974726248130400632900) (lf 3522847) (lf 837764092583657516))) (node (node (node (lf 1105927) (lf 981883683135504436) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 8191246163922941165590) (lf 11879702697) (lf 11879702697)) (lf 8523604047) (lf 3424627)) (node (node (lf 5436219409) (lf 14630715482) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504365) (lf 828759092486406192) (lf 33539064504365) (lf 33539064504365)) (lf 1941613) (lf 12080021511)) (node (node (lf 12550627467) (lf 7010591487311040937996) (lf 12550627467) (lf 12550627467)) (lf 14027399365) (lf 13872496543863466033208) (lf 117656804573262)) (node (node (lf 3825541159) (lf 8191327224318187470862) (lf 3825541159) (lf 3825541159)) (lf 47834326425623) (lf 3457327) (lf 954857687324721196))) (node (node (node (lf 79791760605869320014184452) (lf 1032246) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 792723697592205344) (lf 1482805) (lf 1482805)) (lf 16443580581) (lf 3359103)) (node (node (lf 12013723795) (lf 8456634446) (lf 12013723795) (lf 12013723795)) (node (lf 12819325103) (lf 7674701319752812838968) (lf 12819325103) (lf 12819325103)) (lf 16040911023) (lf 1105974)) (node (node (lf 6375612439) (lf 7674521152677973508110) (lf 6375612439) (lf 6375612439)) (lf 100949364644900102929465358) (lf 14093884496544902398014) (lf 116557293273172)) (node (node (lf 1400875) (lf 8560036929110215540756) (lf 1400875) (lf 1400875)) (lf 9076798002144061571270) (lf 3522875) (lf 95665565122606))) (node (node (node (lf 9597722763) (lf 12483280954) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796951) (lf 855785088431357984) (lf 31339772796951) (lf 31339772796951)) (lf 1108016365787996326) (lf 94567060127788)) (node (node (lf 5838675991) (lf 855766399216762902) (lf 5838675991) (lf 5838675991)) (lf 1459212463588810756) (lf 2007219) (lf 954865384644313146)) (node (node (lf 1335331) (lf 936826793187606542) (lf 1335331) (lf 1335331)) (lf 14430150867) (lf 3326217) (lf 8926494832)) (node (node (lf 26941055082509) (lf 738672804677025814) (lf 26941055082509) (lf 26941055082509)) (lf 14564368585) (lf 3457359) (lf 981880384734838830))))) (node (node (node (node (node (lf 548875) (lf 837768490630168628) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 936831191234117654) (lf 792728653582860428) (lf 792728653582860428)) (lf 104576584825608357357961290) (lf 3424599)) (node (node (lf 11476885643) (lf 963872582355566650) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 104457765879840) (lf 30239992635415) (lf 30239992635415)) (lf 66528037642343) (lf 11543830572)) (node (node (lf 83573018345606) (lf 138000520937520) (lf 83573018345606) (lf 83573018345606)) (lf 56630151028807) (lf 1728691) (lf 102263642112058)) (node (node (lf 12013838499) (lf 7010501416418004992014) (lf 12013838499) (lf 12013838499)) (lf 14430134467) (lf 3293453) (lf 9060712568))) (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 8191183113528157863958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1810645) (lf 3457383)) (node (node (lf 95667109314694) (lf 14227996756) (lf 95667109314694) (lf 95667109314694)) (node (lf 1531963) (lf 1044957166320730144) (lf 1531963) (lf 1531963)) (lf 811051) (lf 954858787574546478)) (node (node (lf 14563877015) (lf 738667307118886924) (lf 14563877015) (lf 14563877015)) (lf 7047028807) (lf 8523800679) (lf 1106032)) (node (node (lf 1368103) (lf 7969849201842958352398) (lf 1368103) (lf 1368103)) (lf 134704738771093) (lf 3227941) (lf 11543363628))) (node (node (node (lf 1171591) (lf 98964503232564) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 828746997589868570) (lf 1466419) (lf 1466419)) (lf 14967054545) (lf 3424633)) (node (node (lf 14026940557) (lf 15436071014) (lf 14026940557) (lf 14026940557)) (node (lf 1423205656064065580) (lf 972874282441343024) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1957999) (lf 981883683873701940)) (node (node (lf 14832328845) (lf 5682263785514463297550) (lf 14832328845) (lf 14832328845)) (lf 15638143177) (lf 1007675) (lf 9060728910)) (node (node (lf 7046897705) (lf 7674521155976508391444) (lf 7046897705) (lf 7046897705)) (lf 103367511432038389123694614) (lf 3424565) (lf 981879284820557868))) (node (node (node (lf 1253509) (lf 119855089664054) (lf 1253509) (lf 1253509)) (node (lf 33538661720085) (lf 792724797103849504) (lf 33538661720085) (lf 33538661720085)) (lf 134155989450916) (lf 3506559)) (node (node (lf 1220629) (lf 981902374833176662) (lf 1220629) (lf 1220629)) (node (lf 12752191664) (lf 8560262132181328658494) (lf 12752191664) (lf 12752191664)) (lf 974965) (lf 117656804573238)) (node (node (lf 4228079639) (lf 693632410088325134) (lf 4228079639) (lf 4228079639)) (lf 62127843434513) (lf 3227907) (lf 117656804900950)) (node (node (lf 3959775243) (lf 8560117993903508357140) (lf 3959775243) (lf 3959775243)) (lf 1777753) (lf 3309885) (lf 11677859886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964368441396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 1044917583901622294) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 104576584825607806998102042) (lf 3277145)) (node (node (lf 1206973497100812292) (lf 102263038017594) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730988573316399126) (lf 936853181466918944) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 13282196222757367775272) (lf 981879285692973100)) (node (node (lf 1677910037) (lf 118753900298300) (lf 1677910037) (lf 1677910037)) (lf 98530627489893313900199942) (lf 8121131061) (lf 14228185172)) (node (node (lf 29140078338083) (lf 792711603769704462) (lf 29140078338083) (lf 29140078338083)) (lf 1744981) (lf 3227925) (lf 783720901618548780))) (node (node (node (lf 172037) (lf 12080627764) (lf 172037) (lf 172037)) (node (lf 62125695688745) (lf 7231979443291280621590) (lf 62125695688745) (lf 62125695688745)) (lf 6376087639) (lf 3285391)) (node (node (lf 3288473615) (lf 119861129461846) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550665754) (lf 855774093315112996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056429) (lf 95666572345390)) (node (node (lf 972878684850667668) (lf 999876089398689804) (lf 972878684850667668) (lf 972878684850667668)) (lf 5973352521) (lf 7986798647) (lf 1106040)) (node (node (lf 88859811120682653817520134) (lf 7305793436785970806798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9003002017000365523092) (lf 3211559) (lf 11543642156))) (node (node (node (lf 598023) (lf 14227767350) (lf 598023) (lf 598023)) (node (lf 92484965266054652776169490) (lf 792718200839471130) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1810649) (lf 3375485)) (node (node (lf 1543675923) (lf 1015928) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 7674701315354766327856) (lf 69823216705591) (lf 69823216705591)) (lf 7584210991) (lf 98965107212340)) (node (node (lf 14765162636) (lf 5682272792713718054926) (lf 14765162636) (lf 14765162636)) (lf 14698504331) (lf 68726792364093) (lf 1035944471454072916)) (node (node (lf 15637749927) (lf 8191048004439824875540) (lf 15637749927) (lf 15637749927)) (lf 135804653084887) (lf 3227961) (lf 94566322470956))) (node (node (node (lf 1646737) (lf 116560715481146) (lf 1646737) (lf 1646737)) (node (lf 101716973625493) (lf 1044926379994693664) (lf 101716973625493) (lf 101716973625493)) (lf 108203214782563847118798918) (lf 9060335621)) (node (node (lf 12147925139) (lf 119855089844314) (lf 12147925139) (lf 12147925139)) (node (lf 13624713411) (lf 8191291225207982391364) (lf 13624713411) (lf 13624713411)) (lf 974931) (lf 8926396470)) (node (node (lf 4228046863) (lf 8117261024846317568014) (lf 4228046863) (lf 4228046863)) (lf 5839167571) (lf 3514795) (lf 119855828107354)) (node (node (lf 11611234443) (lf 8191291198819703324692) (lf 11611234443) (lf 11611234443)) (lf 66526426865689) (lf 3195205) (lf 95665028448302)))) (node (node (node (node (lf 1138823) (lf 7896044232040197341236) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 6789194535126662774806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9224371956933029609626) (lf 3391835)) (node (node (lf 774698310208405636) (lf 14630469710) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279136281) (lf 1044939574134423584) (lf 66524279136281) (lf 66524279136281)) (lf 893027) (lf 94566926450732)) (node (node (lf 2214797333) (lf 990910671921840216) (lf 2214797333) (lf 2214797333)) (lf 963880284776317062) (lf 2007253) (lf 14630821978)) (node (node (lf 10773132748219717271556) (lf 8191147080333092323342) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 51133264076821) (lf 3162391) (lf 810742498443296812))) (node (node (node (lf 1220741) (lf 963869284760207412) (lf 1220741) (lf 1220741)) (node (lf 11215841098488869093392) (lf 8191210135125922136086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825364418639) (lf 3457393)) (node (node (lf 5435957261) (lf 14362329174) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078618) (lf 792724797909237798) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1958059) (lf 837768495797583924)) (node (node (lf 6107389979) (lf 7010555458514021908492) (lf 6107389979) (lf 6107389979)) (lf 14027399367) (lf 66527500640313) (lf 1089662)) (node (node (lf 1384489) (lf 8191246159524894654478) (lf 1384489) (lf 1384489)) (lf 48934106587159) (lf 3457325) (lf 954857684640317484))) (node (node (node (lf 335897) (lf 917558) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 8191147086930162090010) (lf 12550824099) (lf 12550824099)) (lf 15906709701) (lf 3473789)) (node (node (lf 12013707411) (lf 119854284357710) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 8191327243009885143088) (lf 69823216672815) (lf 69823216672815)) (lf 8523735119) (lf 442373)) (node (node (lf 6375612443) (lf 6789077437138304417806) (lf 6375612443) (lf 6375612443)) (lf 52232238784527) (lf 114852565098911132447113276) (lf 116557159006292)) (node (node (lf 12416589993) (lf 999880487445200916) (lf 12416589993) (lf 12416589993)) (lf 135804250415255) (lf 3391803) (lf 810743598760230958))) (node (node (node (lf 7379454317793767374980) (lf 12483166266) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098977826827436180) (lf 936845484885409824) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135805324288167) (lf 9060712453)) (node (node (lf 14295670933) (lf 8456732792) (lf 14295670933) (lf 14295670933)) (node (lf 1459205866317692932) (lf 8191327260602071187536) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 111830139851395718072385586) (lf 9060728886)) (node (node (lf 10551960982613844508694) (lf 828740400520101902) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 6107619411) (lf 3227913) (lf 126452897874022)) (node (node (lf 12550758539) (lf 7010456384819777716246) (lf 12550758539) (lf 12550758539)) (lf 14564384981) (lf 3162439) (lf 981880383795314734)))) (node (node (node (node (lf 1335435) (lf 837768495193604148) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 7969786155846221561878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 68725718605909) (lf 3318163)) (node (node (lf 81605370723237347941498886) (lf 1032270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511308765289750265880) (lf 972891874627551264) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1007727) (lf 95666571755566)) (node (node (lf 5972959257) (lf 8190993956846249820172) (lf 5972959257) (lf 5972959257)) (lf 1646665) (lf 8523817079) (lf 15436144742)) (node (node (lf 12148056227) (lf 855761998687207438) (lf 12148056227) (lf 12148056227)) (lf 102762974726248130400632852) (lf 3211553) (lf 11543167020))) (node (node (node (lf 122887) (lf 981883683269722164) (lf 122887) (lf 122887)) (node (lf 11879702673) (lf 7969930271034297679894) (lf 11879702673) (lf 11879702673)) (lf 14967070935) (lf 3506547)) (node (node (lf 9731956877) (lf 14630748250) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 855780690384879664) (lf 68723570860085) (lf 68723570860085)) (lf 8389533805) (lf 12080701492)) (node (node (lf 14698111115) (lf 855760899175579660) (lf 14698111115) (lf 14698111115)) (lf 14564270277) (lf 13872496542763149099064) (lf 119855827861582)) (node (node (lf 7046766631) (lf 8191345238716696985614) (lf 7046766631) (lf 7046766631)) (lf 52232641372183) (lf 3244337) (lf 963864885774172204))) (node (node (node (lf 1187975) (lf 119852807864374) (lf 1187975) (lf 1187975)) (node (lf 33538930286643) (lf 855774093314916384) (lf 33538930286643) (lf 33538930286643)) (lf 15637979301) (lf 3383707)) (node (node (lf 14161207443) (lf 981901275053113428) (lf 14161207443) (lf 14161207443)) (node (lf 12819316910) (lf 8191327247407931654200) (lf 12819316910) (lf 12819316910)) (lf 62129454063665) (lf 8926117942)) (node (node (lf 4228128783) (lf 7969669057857863204878) (lf 4228128783) (lf 4228128783)) (lf 100949364644900102929432590) (lf 14093884496544365527102) (lf 981902375571374166)) (node (node (lf 3154485291) (lf 6789194534027151147028) (lf 3154485291) (lf 3154485291)) (lf 8191327264458147414166) (lf 3178813) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 102262098214970) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 936849882931986464) (lf 34638441930791) (lf 34638441930791)) (lf 1071984270166769830) (lf 837764097616855084)) (node (node (lf 3691175955) (lf 91266109194272) (lf 3691175955) (lf 3691175955)) (lf 14295802051) (lf 2023635) (lf 963872583899070522)) (node (node (lf 2617548835) (lf 972855590743441422) (lf 2617548835) (lf 2617548835)) (lf 14698586323) (lf 3178765) (lf 9060712560)) (node (node (lf 33538393350157) (lf 792716001010778134) (lf 33538393350157) (lf 33538393350157)) (lf 14564368537) (lf 3211601) (lf 95665834033198))))))
set_option maxRecDepth 524288 in
private def p17044 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcc17b42f980660be2046c02d0119023e016808e812300b404841038082040a04fc03f013d06b602181ac835f010c0d740ed805e03b217ec03305f903ae01780ea86230114188430f808a0c3a189c045062515762a1855c88e3115423845fb8cbe188a2e4c65f0b91003e317800e8be718bc2f945a98c5e16a22c2c62f0b09170631785c089eb190427a45f18c8217c22d8c6410b61163e320858e8bd719042fd45b98bd616e22cec5eb0b39180631086088b3718842cd44ab8c7212aa2fac6390c6d17be32486468b8f19242e345e98c92180a2f3c5e90be917862f486288b8b17a430945c38bd218022d9c61f0bcd16b630f85c28b57187c2d9457d8c3e16aa278c64d09e115ee32685ee8aeb19342f045638c96158a2b9c64b0b5913de31f84f6849f1714127405d8afa01722b5c57b00b915a62ba805c8acf15cc02e400f8ad2003a2b2c56b001d13d62b3800e89e3159400742b1886a0b4c09b82af09ea150c15884a909e2128c2b086178cc2194c30b840e96f3150c5bc42ad8a8e0ab2159c54705650abe2a382ae8aa315042a845578a82155a2b0c5430ac1102e2a2840a881f151420744078a8a101a204c545081110362a2840c968701245a14b5d808e2d7259cc1c916712cf60258b3c967700dc59d4279809a09e25b9c04916e52d5626b8b54879f15241e742b58a960ad20d9c04b036506d602581b48637013418d4319809a0c6218bc04d062d0c76026831c882f152420b44158a92105220dc5490835104e2a484128833152420c40a7808e029a084c04902110436024810c8217012408540a5808e0292050c0470141028e02380a2812f00d404b40f9806e03e2083c049020d069601c81a4860700ec18142b78a960ada587c541161d2cfe2a08b3e8ac7158c0074b9d817202f453f4b9b83ee07d42848387071200a25cccab7157a0a0c50c4b97829e052c03f809689a313442384b95808e012c1114b3f8a8a150c47949ef809a0f7a4f6c9ef129a0d544f64a4b9496282c0b2898089ab115426a852f035611c22adc5410ab5154e2a085528b6f18e42db45558a821552588c1e31621156e2a98b3f0ab517f631c85fc972710b42ac4b23964613da5c8c4d108dd15de320857700b9165e32585968c77194c31d84f68af315e402e4b8f8c161636326858c8c1b18343208b8d8b4205ea418c43110612e2e33185cd8c92173231ec6490c7a13da5c4c6410c1917fe2ff85818c9a16022e8c2830ba115e62bc80eb0c5e164259bc32507ea2c0e02e8b370c1d169e32085a68bbb2c0c28884990aa10ec615885dd081d0eae1d584fb07612e1e17a82ed075117762ee85eb0c39181e3248606968f17ac2ee46278c72189a32ec547059e2d1a2eac547049a0b34156455b8cba17542a1855b09e20ab25c2cb210c9d2e0e0a082b897030504583447388aa11ca5bfc52709a215625bec30d08dd2d7606080a295fb0d0403b42bb8a962bf415d8aff04ae09645ae4b75966e017257ec54b097207d40fb8afc96b716842e7c6410b9d174e30f85d296af0ddc1e04571899615c2316c4cb0ab112ae31684aa8ca3152c283825704b22d6c20d456d8ada194215cc54b03e60b7415c45718a8a2dd42b88b5696d32da4303461587ce0eb22b8c6150ab215c4273864f0aa12dee32f861496af1514205840909422d5a2afc5430abd2de626b855e96ef14ac2ae4b758a82197433085710ada193c30b840b08121264274855096e7036c0864b718a960ae25b7c29116db08ac17343e587020e0c01443df87ca13fc1ef4b6b89b2150c29582d70ab52da6324866296cf150c2a88b4d16cb150c29384d10ab5186e0e781c908c515be2b7861a96c70ffc03b4b618a960aea58cc4310a862d842a8864f0ae2185432e8b1896c310c41a584d70a86139c2748559163a101a5afc6530c2d2d761a78b5b869a00a258ecb1d0c2d2d66312866296af13bc2ac4b558a5210dc2ac463389c61944329863296a72c0431845bb89822d2c27185bb0cbe18c25a8c4cb169f150c2ad4b4d967e1972312c6490c492d2e0ef822d042d2d2625b84ad041118ae31584aa88e70c342394b47849a0ab25a2c1e3049a0aca5a1c127020d15662a185589683185459fc65f0c9d16f631c85bc967b06cc26e81b49677034c07c4b39809606cc26e8b268ba30a7c02e85d1166f18bc2bc427985da0c62138c27109fa09e21e7c3850829036606c80d70a110ad612882b487930f241e78508966b2cd45528331153d2cd6199832f15452cce28c827496632a341938a96965f06ec0e28a6e965b070c14d4b2b809a0cec03b4b2985c20b9453a4b278392012c0c181b48bef192c2fb4b258a8614ac16c8560964718f432485d89643197c2ea4b1f8a86093429582b3162e156a58ec56d0cc12bee57d841a960f152c5834b1b81ee052a58cc54309ae0d2c2ac84ef080d2c4e09b82b282ef04040bb4b0f8a26130c16185528baf150c58985710c9e2c3c2eb856d0cc215742af84e7092a154a587c2af09d62c3a58bc661162b194c2eb4b138a86175432e82af09e21572588c24b05592c3e158849b0aa52c362a582b496170d042494b098a86185430b85710ada193c3308551092a1562583c1ed05712c16149853c8c57194c3154b038a8a0dc420f84069603197c32e4aff8832141c15d4afd88322bee1c5838d0051) (q (ReplayFast.packedGroup 6 0x2342c385ad0b06173c0018a5f1846016402d8c170472084c00682a1053e097459d80f9140a008c1418a69039206ca004c00314be08ac61180d5001203e413782e6801b122c22f8a968013000c52f80390ae62a446118055063e0e94545832d06420ca454b8a8d151e075459580c312f601e404785830b0e17c42d68a87000a11e45348215182d00161c782fb05d20c62001c04f03fa003400189d3000a076c5b64005806e308c18f8077009629a40bf80508007013c00681fd1846000c0bf800514d2012c0e78afd01322a2a001c04f001a07f461180090006099453e81db01322a2c0288afc813315cc548832907362a3c2268a928007016402a805b032615f42c9858701d2000c046405180aa016c023897b00f230b2004c009009e00340fe8c23063e014404c8a8d06422a2c57e801b06050026027800d03fa308c1c7805101322a341908a8b15fa01240238a0512f6033c03c8c26800b016402a800500122fe204cc00d009e308c02681fd00a20c7c03b80130ae62a4402c809f0b220264075409f80aa027a028c05900b6073c0ed8a6914fa05fc13280ed00a2064a027c1fd0ae62a4402c805500b62a5c598832d1516013c1c783a513a60c4c2c1808d0006001407585910b520652189c57315220cb454583a513a60e3c61180590b1e03ac0668099819e28141ea8108809f2cc454b832d0b4a2a2a006c1fd063e003454b8b3106620cb45478a8b05da0c0c061897b00f215cc548831f074a309c4e980cf140a0f545d0400d81322a2c1948a8f018625ec03c81fd00aa30ac036809915160ca454780c312f6003400481fd00b60652006c07906422a340fe805500b602342c1857f0b4e06540be800d02fe29a423c804e813307f418f8099000601e44bd80c3151e0c8c54682ed060615cc548805900aa0e3c1d289d301d6164404fc585012102660fe8c2f063e0c0c1768a8d01320c8c4bd80c3151d026618f81fd185e0c0c1768a8d05d2009c036808b045615cc5488c2300aa02640658c3102fe29a42238a9506b2100424983b308d60c4c2f581b30b12084c04f4c3183fa015402d8c2c985f015402d8c27001230b60ca8c2b8b4e160c0464c29888e05c454a4c278ae62a4402c8055071e0e944e98bf9811a2fe40754573865e2a3c18f857312f6030c1b5457386662a5c1958a8b064a2a34176831f08be297c1978a8f00b60c641b5846b08f2031c0648a69125629d40bf821503fa06b42b981948b5f16042d74c2587b20c5a611cc2315220cbc547806b063e0daa0cbc265032d1696176831f0605065e02c805b032e014407645738ae61692028c57d0b25013e028804f0ac605fc0da8a6898470fec60f8c2188a22a3a60fc31f06460ca45468ba11515307654582ed0605306e12a8028983305c44bd4c1780aa016c0ff8236982b05c450244f380fa02fc05144ed89da13cc609cb4f18232c5c15646338c661542607c17f032d2bf601d8afc981b01f404b4c0b8bde14ea604c495169d301e05780ad14ed301605d80b112e9191626185110aa5155632285549807149c5b28b590c3d30062f7866297bf108c5ef4bff86aa0f1a5fec16512f52fee1b783c097f316142c84bf78a3e15725fac0db02112fce124828a97e3077c26d4bef85b2180a5f6c2490c792fae25482b297d30b6c5f44621857e18825f4c4d90abd2f9e16385b30ac92f96290863c97c707a41124be1834609da5cdc25117360ad25ddc0f717752f7e4658bdf11752c4e28c8b1297bf109c42b88cd0a562c444534bdd894a101a5e8c2dd17a123d6295852511e914be12485130a5d2f6e26b8b24878304041f483c097b3048c0834bd784a22d825eac1a308c513565ac84d48a5f1154297863c97a70b344474bd183e60ad25e7c1e10582175226dc09d09b608625e6c5e30b1e03a25e5c34b11312d5e0808b56979312e41064bc7820214c45ab4bc58696027426d835c9787049c0854bc18a3603dc1d64bbf8a2e0eb25dec37d07592eee28d8274977307d45864bb784a209d25dac1a3098a11a25d9c1ed1619126628f850b09312ec6330856d0aa12ebe0fa81f707c92c461b88baa96130b7458844999612101c24c84a10aa22d342ac4bad8a2a18f25d5c511083e177458484070cc22eaa5b4cb6907812eae2508558974707b40a08b608c3711ec24084ad09ba186c5d181b297532d342a94ba7830e06925d2c14105752e8e0c1846297430bb418b46018aa62e1415744f78c0213da5cfc37d0751196632c8550972318dc29c85fb8bf6190a5bec54305a6092c2b0863b0cc1021604280a08c8b15b43224b7781b604940834b4b83da2d825a2c1db09252b9e2d6856a94872a94521815b15cd2c7e04280a69627068c1394b1183e62c3257fc1c7037a13422eecb5f0ada17722cbc1030b2e159a57dc51708c1197e0428b5c8ca70214051464d86fe104a325c37104870d2c20342418486090403b43dd81b6041a1c4c3df07ba0e240834649887e0e14209464783b2124a320c0c1014918fe1f485388763151c1d845dd8a8217722ddc22d0b7518e62a48afa8c6f14b45be462f8a962bfa314c5471625188e1678b1e89a3115426846218a8e2c4230fc4551721184e2678b4a8c130b2c5a246038a862dda074c02f01d111be22a846e832b00c40ca41978062065a0c9c03103250bee01982fa85ef) (ReplayFast.packedGroup 6 0x43c0668ac7073203ac2c885f305f90286050898e800b27840818005158e0a040db42eb816e2b12140c3bb021e010401781b5003a0bac1cc82f90bda15ec2fb82810ad10c3e1dd8041036a00742c585910bee2dd4140c30f0152026c6154005820600144f08347077e03ec00c8013004602a403b812d157a2e645398281036602b461743bf821e010401781b50aee16840bd8a7282070c840db400593c2043c020802f036a0014563845f15820bac08183bf1596117402e85e705f20e6c2218ac888bb00740548a7307b702b46154103808206d406681030b322dd40548a73017630345624005800a06de22f8ac0836b311c55e81bd156e06dc01183db036900161cc82eb000a2f5417c43db988e2af40e08aab038e2b340de8ab708ee11741ed8a19120e29cc628850901c6313a628c3db14320384627c151149d31360a88a729897008c0f481b2989305745394c4787b62864539815b05c22afa23cc479036930f600e8c3c988b05745654c41983a3102621cb93034931060968347080130fe19d831687b706dc61f8abd024a0f6c1524c3f836e008c48381bd0382071c55b8aab159a06d423b8c3a985f30bc4c743db920e0f6c28c80de987b30dc615c0a3131d0f6e06980db149e037427c827514e604940ab8c2b07b62b2a61dc45d01bd30e64c78c3782b2054c50c80db149d30d61c7839918670c0c5604c3185da0cd41814c2f843a2afa616c4f3131d30ae0a8810b1431307660e8449159530a62cf817a984f034c0844c1d87ee30745394c23862e2b0a60ec15702ba286460e8a4e98430dfc20a4051808a014212dc013003201da0c3c18704b50046008801700ed0d0e1a18083879a0c5a040c081010612ea000c02f02f6167c2d0858d0aee00040754b4183922d022bcc02f0af1307e017811b065e15e260ec12717e9306e2b585d305353066021832708da15ac2d581ae971f03ac5c783f09687036c5a14c1783820a0414d4c1583b6074c2314ba1866a2e82606c34506d5302e019832b16e901f605f807c97f300e401a820e80fb01f40504bd58be61662573c4a9081908de57382368aff15fc1044bb9827e04ec0144bab8996147c5a742fb8a320bea581cb0307e12cb62b585d316592e6e0c4825a972713142304b91824e0f5419c840096db037c0864b418306069259dc257177118e623481d508c11836283860c83eb12e40fa81f70c712cc61bb840e96570dc42188baa951b14ac5a7431d863a190a174c53305d1274e5d485588c6f115431b490382de25e2121c5511682090a32cc56f097e1962352c4cd08aa121c5c84651824a042a319c06b020d183620d834f0ca117c62948b928bd715dc5c645bf898a08322d7c6630bde14e20f7c1eb03de306a2d6cb470cd22d3a2d3c43f079d16965a784a305590e4e2e385ef0c7a09a41c9853c8b1f14ec2f786348b1330045a7458783c20ab22c1c4850aff08ac2714573830606ca0bbc2d902ed11360d184c50411111e605866287a72c045a743cb84aa03bc13a43a586fe10945e0431d9602156218dc513057e154a189c6a30d4a2e943f242fb898a2f52174c54b17350a7e288855081bf037c06e850884db07c40d884dd0441076612b81f516c1065e07481938536174c2c9417d833a0366262846280b711d41e9831a80af02cc0168041019e15e2029c05b00ae014c04fc60d07e1026628c8468811b13e427f83ac80b312fc3194051864e15da027c4b109720822013c2a305cd00260e080310082044c5ba40058236033c1dd810280070c7c02a8059184615cc548800314ea001406480c1018a2a3c4bd892b06460ca403c8a8d15160bb4181838f074a274c004808f0b06163c07580cd019e04245024005804e2a2c1948005151d009e0018a75184600ec0138a8f06460cc45468a9703b22caa013c03b000629d42b98a9118460c7c01381d900ee011c4bd804918522812013cb31000629d418f803b1846013403b81d114be072c534817f03ae29f4176857315220c0c1c783a5032e274a001c5731522000c54683231841000e001892b0ae62a440028a8f183e0f341ea84f3140a306454a400d817e3032002c57308a22a42001c31f000a000c54b8b31065a3072001c00314be00340018a5f03aa001401c8c2306420ca45468a8f1656030c4bd8321151a15cc5488c23063e002420040058ae62a4418f8005152e2cc41968a8b07ee2e82005c0cf01d500262b98a91079a0f5460a8a94800b145c0018a5f000a2a34190800c800b15cc548831f000a11d41e9831c800b000c52f81d5184600e4595838f0016117c5458329151e030c4bd8009000a084c10a81b314d1001612e800513a601645438c1701da163c2df400b8006297c005800d88be2a2a005c00314be0754611803916560e3c00289d306522a3c061897b001206940fc807900b2015404685830b1e17c4075800b05f5002603c800314be15cc548805500b60c7c481802702fa060c0c38a690a1208541e5831b08d6023c2d781ac800b000c52f85731522015418f89030012292403d800d074a0e8c1d38a8b065a0c8454b8a8d011e07542c185f1000a11d40278509030e09b40d28b0704b50036004808b0ae62a440068a8b06522a3c226814c809f117406c400d950e000c52f8c23063e003453e826f01f20094181400d8012292403d805503fe))) (q (q (ReplayFast.packedGroup 6 0x17ce0ae8159134117b61138a83140205c44bb4227844e289c0b089568bcf270c4eb817112911776497891b02e224822eac37108660d2c20745d382c225520d5c1ab0ae5172624384e283eb07d43068b608b872b2c0ab8a4e8b83063413545bb8516172432145b985de12ea2d6c4cf09c516a60a780c5172d168e0cf80288b3b0bbc181405d80ba170c1b445998846169a2cacc3108cd164656989e3072e2b422c7c52307d214f22c5c485031a118a095c12b01f1161e0268315005115de32980de824f049c084442b91ba23c421588ea844308845ae82288ae71484264848708e217ec29d44178a8a0dc431d40798a1a01e2091c4dd0442160c23e410b8ca2042c0918274882b108c1c6c4ed1772105420b838d069e00a2276c38b069a104a268c251169503be1a6834f177200a4077814a8967141c2094495828a106223fc553170a175223cc1ed041111de2238baa836f0f6c32784a3036d0ec621a81370abe157425184a109de0ec223ac423174911762c784e288b70b5c1ea8c011755110e2dc865a87b72ea45a743d986362e1431043d784960af42c343d58526149429d421f897e087a10cc4bf04310f460df8c18832f04640cb43c18a620f0212dc52b04b503ae19980ea80af147c02b40ab887602aa1e6c49d09d90efe2988bfa8737133c2dd434589962a321a1c42917bd0d0620f85dc867b048c61341cf839e11e219dc4d30c6d0ce60588c06866f02f4602432b8a4e2bfa190c43d17b50c7e29384d08633149c30f430f8a8e18220e4c1c90ae50bae28c8bb48503060c59c4279866a09e212dc2cf0b5a1972113c15902ba266a10fcbb11519038e12a80e284332ea4546411b82362e3a108c433178906de59082ac836b125424d8c12832b137423f417f83a206920bbc51708cd04162998480820705fc0ca40eb838e04842bb40e981820212063c5c10b4502260638096810f022404384ba81cb05844ac40e384a600a2070c3370631037e11384b7043d03362678218815705dc2ce8669164901ee21d807a810706740c5407b97de05dc2cd866680f314b41f486a480b712fc18d40578a16274a028c1e30c4500764de8af706aa2bca005c10f0015004e1ec8108800b01e40024001800229ca002c0ab011d0006000806d1879000600080d501a6293c6268a188003015c00e8005159a01445638333002627840da8a7300b62b041cc800080b7036c5278333036a033402d8579008a055c5618acb07b22e8202dc333005e06d40418335158601142f5405794e602b4059805a803b00145668051158e0ccc00989e1036a03340128a190082007456083990af2015c1d983bb15860c5c19b807b1589016e616893480af03ac2ca85c506660fc200eca19008200145668051158e0ccc00989e1005e06d402d8a7301be015c00e40df8666020c020802f036a0cf456280a1817617aa041c0251869016e01283b307762b0c19a831680af02ec581405194e601445618339004a0c5c1ea83cd188a2862028ca7300a20076562801d186e0cac4c740518026001456689e1005e06d453980bb00a22e32009c0df13c100164f080df00ae001455589e10032004c02d8ac7068e29cc0418077017e30e2041ca73036a03340118127025a286455e826501d216442c985a90ba6305c55f80830366087461c4083981e2ada03dc0bb14e5016e002805713c2040c012805b0106007404b80cd01d616442d481b500f62b0460584c5041207a400e8a73015a028203dc45700f5020e0da80cd0152031c60f8ac480f72aac0da81f904120654625817f156d016e1c7830e80af278408189350502016c02b8ac70236038c06681b5004a020c070807b0af20c9461140e3836a033418f834505d615e2070c9350502278402d8057158e13f427d808304b604140728653131e30dc5394083819a046c0758591020606d40548c0b08b62b0202bc45b1582038450c810f036a020c5398ac30642015a070c347020606d406680190026049c03b80a901be15e41908ac3183a2e4206fc11714e5016e4f0890700b6043c08d811914322b1c55e81b701bd016e49a805b015201ee055898f003a028a02dc9350502278408180cd036a15e418f80eb0b22161400e8025120e023c003807b00f2293c4c780db01c6038450c850904222b1c02d8ac306462b14195c0c30145084606681b50af20c7c075802f004a0844561847506310a064f08025071e0a04563830f87322b0417ec34106050a061c789e1004a0d1c1408ac9073630ca140c3470502286406d8127149e10041e88a7302ae2b2a17cc5d305410a06539844318890846192830e840f081c2598210800b001453941b787ae3102081c02305f900160db89e1000a286408b8103036a033400e80190026008c17c8281158a0d1403b8127158e0e6417e83db0af10bf60228043158611e455b428185f2040c0028a1913c20bf45638127068e0a0217ec0bb022e06d4066801d073215e401f8c2a85f327840028a1901b6293c08b8103036a0334012806f00d602a41408ac7073215e40228157158630945654281983a001450c890708020f5c61d4103800a2864012831f02062b0c22f8ac106562b1c1ea8316800b00940028ac308be2b04140832b06522b1c562834318922b2a140c00515860a04041ca73067600940ae808315950a0622f8ac113c2) (ReplayFast.packedGroup 6 0x4c409d84b10972188c18784a703c218f40db87430e8a1fc43dd8bb9047619420dbcbab0cc617bc292850d087a06dc16f87d715d20a4c4de41b7896a12e425881b705c62e543d98209041a2bcc0c18afe836f14942868ae9171e0e445828798833710fc1c285250a1a1dfc3be884105260f3415e87cd0846106c20a85a70c92236c09884b1096a135c190843d0c46198c25381e30bde2df43ff853d0476082c1c882e115c1013e21f82cf049a14942868b23036e20a45d58bdb0cc2107458a85a70c9213b435f86bb0f2604c45dc819d061e013c11d87d281df066c07782cf1756198458a86630bde173433285f5049a132c12e843f070a150c292850d071e108c20d85a70c9213b4098813b0962188c157830f0936129c0f381e503c20b1c1b1863d0bc6177c243848d06ea0dcc2d881ad051e01042b18677013103be0cd84230b4e192446d813109ae188c0f181e10ffe03bc3e6419b887e0b3c126850d071e2c8c0cd8bdb083a169c32484ed069e12c409d86210d0e02620cdc24d059e2c8c21f84230b4e192409887af01de0b7c58f819b0fde014626c805083371f843f340ef896212e45fc84b50476013c5ca819b01dd0d7e16c8af68453132c29282d9175611dc3328663090a121c2de85fd0b9a23b41448533034e236423e8105087a137418287fb013a0d841af84a909be136a00bc01704520b6443f4059897e154432a85ef0a762dbc02c4229802e08a443fc88b1126223c20f850d097e15443278b7b126a220a114c525045221ec2868bdb083e21ca1b1c53909c20f9c1b146a1845a2fc2114c889111a2cac43f4017802e08a2102c5b7040916ee2928293049216ea2dfc1ed0b7d0efe29983e0802f0e3c21180168633121c18c422984520b6443e4229845221f41708877077e2bdc43843bf9756198c2f7854308461494286843f0d420efc40e88810526092421e853d121a18f41c88ae0877f2eac33185ef0a8614942868bdb10da204c21e8293049214f44868bdc845321f421188771756198c303822904260efc43885a7087e2c7c43687e1813a10f44d546a18846169c21f8649027604fc27684b1071e1bec04c42299756198c30383bf10e21a845d586630bde173433285f50996108c2d3843f0c9204fc27684b9096a08a45ba85250fc22074110829304922fb25bac13f0a1a1be425f8bb916ea1f7c43a81b104411a865d586630c0e0efc4388423071e169c21f8649027604fc27684b1013208a625a84b9008e012c11486a096af0a4c5f940998a320262573c1b507b50f4e1b883d28cbb193c2518b210cb918160ef822d0409162e1ea858b04d50aee29283e9085e2d5a00bc141149e0aec302814d002e017c26880968c0b0504527814b057600645ea440d849a151409b8bc5081a2b9a06ec0dd0219155e1608bcf170a155a27bc3410c090f4e20f84f7092e12741e985508b7716ec2c74bfb896a088a5f6c1a705112bde1df843b0c0e2bda2ffc5410a1a0a4c15f831b08fe195425385fe8433132c10c4be5857e0f321cfc50d073d2f8625f855097ab018407c4bb180d60912488c23b17a911862308c310c3518a628f850d0c5116965d88baa879b0a4c167824d0a3e151c2d283cd0bfd1576167824d082610642148131122215721dfc43b077d2f7e16183da97bb0e4431e4bdb8996087a5eac1e908992e6624e856095cf2b9c1594b2383c20b043228b8505590ade12c82b692232c5c1594629886a0b34126854706e204dc5e2840f09521294591862889ef150431d863d0cc219545cc43c1849a0fa41b785250a1a0b341e0891109ed2f16166824d026e18725dac48708dd2c7628f862c8c332c742f843d785a60f5a203c63d0c32101a5d8c661162a0f5a5d4c4b704192e666048550883704fc1a7841a9723135c21e8558971f08ec10684f317c506de16982bf049606d40db831a921f14341b783e90a46243c31e4b8d8bde14342908487151a0e4429c4b75890e246c5b784e28c8b0b043224b398296053c03f814295ff13cc1114af78cc6180a579c4b9069a0d3c5fc8028813311a404c4ad3807200dc13b4a1b94ea286c0ac89908c9710c43254acd96be2f72564c42d16212b0e5808baa9583132c25f83da87a70f4c32745a58bb2198c2d243cd894e0f32549c4351621168e4d48a3502b22a4a234c03b007211a204cc5a301310e7e1b7839e841707a45f1822109e6060c1054ab78caa17bc2c74a8d88aa2f92544c22b04191a96288854106de1a921b1c36308a5293e01a8037029128b6080853117fe05e210dc043007e086a4dec3910a792686025804d090525e625c820a8b9313242e44935883e10cc32545ff8a4a09241c943698bfe0da2238c4c9090e14842384921898a11921d0c4230282169a019c02f00660e8248dc4870a4214ea483c1370ba91a9622a86a48c7f143431f458f8a1a163a20bc50d082d18fe291863e881b176420688f1894a18f2352c52d0c79105e22a8521082d0e7e1f4839e8cb7035407c461d8a8e186430e863d168e129c15943938a1a0e4a328c19d0411190e049814c8b73131417585b90c410bf6279814c840f00e401a820685530aa431e409981320bf4231463782c22642310c2eb05fa0bea30fc51917c118362928bec8c13031404b45f794f629140b489fe8be725e45018171151103962f980e51459)) (q (ReplayFast.packedGroup 6 0x9be1b8836f11d106b6286800d0a4a23cc1b881ac84170b340f284230c9210fc1e78131041604ec276838508361434006824d04de0a3c25f8601057e20ba147c00d11a509d6035836a84df12d425c84b103ca15241c7800d049a234c59185b90d3a0262105c00d1199079600681e51181079e2928293057e155429e41e5801a079420f88d283cb0dc40eec50d0a4a06b20dbc91105bd06b6166840c8313154425f88cc82f32c545af85b08087145c5c9401789961382006c00d026e005a013c4271635005e00682cf004e2eac3308b1516be19942fa84cb049a0acc0ee849b0952005c0db804309d2143c20783271061010e0db8017049a0b3c0138bab0cc22c5415981e103ca079c253849b055e01440bc800d0a4a198c2e680430bde151c31e837b06f20ddc0c4829307aa246c14582890a7a12342458115035a0fc42e285b483130b1c2f18b8909ea0624242820a836f00342a3824d059e009c5d586630cc22c5415984a70a4a142c31e837706f20dec5ed8405093615b418d801703ca079c25481dd00a205e433285f5099606dc19386b8836f093429282cf1756198c2e680430cca17d42fe84cb0aca13c42d585f90c160624246848b090e06b41888289052e15a40db83271041005e12682cf004e2eac3308b15056607840f281e70952129c24d805102f200342b686630a4a151c00b850b17b60c6c31e840506f60de41bb826f0f260dcc3d5426f8a4a2eac33185cd008619942fe84cb0d12159427885630b5617e43058189091a122c24381ad06220a2414b87b70ace06de1b3835a83132eac33185ef0cca17d4265852509c214e423b832f052e0fc200bc24d059e2eac3308b15056607842548b5f0f7a005c274850f081e1e6421683730f81005e12682cf1756198458a82b303c21a640f281e7094e0abc02885250cc6173402185ef0a8e18f41bd8379002e159414983d50b56246c144848d035905e6314800c802f1a6400b40438086010414740178d362f9a006c2cf004e2eac330856d0cca16f42658547054e09bc213800d0a16086425f831b002e13140c481310556052c07b80f501e2136c413837f0832041c1a484b9095605e410982df05ce23f4484822b0506085a0c4c26f004e003400b84bf059e2eac330856d0636142c58a86650bea198c2658525049a151c02882b303ba129c193863d06da05e628b84c508d2109c41386bf0fa608ec104820d033a068404a80d101e205e2068c517075e0eb41808b62802f12fc1678bab0cc215b418d83b10a16109c00b8131029603dc3c940178a2e109c1678bab0cc22c5433185ef0a4a09342a382b3094e18f41b6879301ee2f040a5814f075e0f9c01a807f05fe14f404b829100be038c13a400d84de109c16780271756198c2f785c7049a003428b84c5002e04c40a580e701a20a4c287858a81a3109c0a580f71059005e013826f001a131428b82a7002e0b3c5d58661162a198c2f785cd0b8e19942fa84cb0a4a09342a382b303ba126c25381890526143c1ea860d051614f4242848b076e0344231811b0b810626193882c801b109c16782a70a2e0bbc098814d0296293c07b80f1036e15241bf85a70832003425884b9096a0d3c1a684db0c12025c173805f05be00a41118189036214d428442ef859e2eac3308b15049a0acc0f087b284df0a9c00b82cf004e2eac330856d0a4a09bc2858219097e2f6c18d841d06420cec15588a310460bac31082ef05e2157219dc2cf1756198458a86650bea132c12682b303ba208c193c2fb0b061132190c26f07620a9c00b87a884df0a9c00b88aa80f70eb423180e70b81009e4658321057e142c1e682cf0a4a09342a3842700f6009c414837301ee052c45881310675009e21382a704de03dc0a5813100a2244421380f7029e025401a87f70d560e941fe83ff05be0904013807684df0c8415f882882f32bcc24a407b879a232c2138321057e0ec428582cf0a4a09342a3879706e603dc3df814b026201ec19d87c480f7109c07b814b02620dcc3df86930d2a14941d287b904de0f9c21b86630cce040403d85cd0c0e17bc2cd828b02f20f1429c8297052a02b419385ea86770ddc216833b0c3a16c65f5840e8b4b121417d44db8a2e03dc07a8c1505490f364538629054e005c45343b185820c821c5c50f07a903be0d380ee86eb07a410442b185622c5c1d84373884e0df41fb8bc086c72d1c33485db0ade0ddc21685610942103a13cc3e10a6609e219dcb470cd217641bb842d173218f2190c5250a16066a187c487067509be5d58b4f09ae1ee2114c0e70c29082e17d86cc836f20f43e485a511dd06d626b84310ac1066e12682cf036a154c32e8ae6828714cc077c4dd08f9013e036806b05490096137814e804303540954017802e013c010835f115d0086010802511de2f9441c4025804a2f944134025849a143441e82930451008645f88bb0a860b3c5d58663049a14345ed8b8d083a2c8c1c787ad0e3622e4175862105f60084012849102862ce40a680f3012a2bf2027c017009e03bc0cd8be506be2092077c017009e03bc0cdc35f116903be12682cf16460d7c292838f084622c425f8bab0cca17d426587ab0c420bec1c5834d090a157427181dd04561132027c2cf01de013c0cd8bab0cc22c54331824d099610fc2a185250a1a108c2d3864909da) (ReplayFast.packedGroup 6 0xe625489b113660d4c4d74015802a1cc201ac2bf0075005600a82db00721c8c265870d0db2144410f841f006a1c5a00ac0150d4500ee1688122807300ec21385170e46132c01c872b0a1607bc24281768247078c1e2410f8c5a2d345f0403789960b6410f4035806e00d4034c423029d019e26584e280570104087401580560c7c3278b21040e1cdc0cd8015001a0f5c358401580560c7c3278b010caa17bc2e6827f0e6e1cc40cd850b08d200e401d801508ce119427c84fb09fa12b40918233063e19542f787370e62066c285851f00ce14f4149826880cf1cc410382c300d2019c01582a5063e195439b819b0a16147c2a1803b039e09a658486d2839f171c1498249072609a41cc890a8247147c370874f0d821d4c23e829304922c740d3853d08520a341f380fb07720f843a4401580560c7c32a85ef0e6e1cc40cd850b0a3e11a42428539002a0fa4370838b0d81005618f86550bde1cc40cd850b0e6e147c242853907ce14ec3278b010cae17d413f82070986019c00a83ed05261b4c37586e503e60b7429986ef09962c740918429039e0e221f6c31f03361cdc015864f160208ce35886c905b22eaa015c31f0caa17bc32b85f50e62081c26187370336142c28f8469007200ec12e851917a2119c242853b0a721be4090802b001a1b8433586ef07da132c11984e2863f1cc410384c30336142c2a982c109de1cc40cd850b040e130c2a88b0f08d2106436082b9083e0504362427f8e62081c26187370336142c28f84690a8600dc01c845504fe199433186610c4e17bc2b68b0f0aa2106c18f853b0a720a4413886b10d8209ec5ee427f8e62081c26187370336142c5b2827f0aa60b0427584ef97a21be2275c7310e6e081c58782d90d6109fe39b87310336081c28f84690a86195420d87370336147c5c8827e8837115401c803b090a121c23385190dde1d4c36482c3083509fe32a85ef0cae189c39b873103362d94285851f0a760c7c13f86de840f11a427582070d1513ae27582070e6e1cc40cd851f05720504549868e89d7066c39b82070cfe003433d44db899612fc4e9419b8336081c34b419b8e6211a43ab85110e6e136c379852b03361c0c2758b830ed913ae379873108d21d5c39b852b16561d0226dc73105860b043658bd10e051066587855305821ad2112c225167a037a1bfc37f08421062234c72b0e6e00e401d81770a2e1cc424284690e46142c26581ef083a1084275871683df147c01b803b0756136c1d783e70e220dfc29c81ef0e2d13ae58c8708897b01042cb4469897a11a2274c16d02ca28320b4c98302d22542273ca4917fa2812121c511097e090a103c23b040d136e01b803b07ee0eaa26cc4bf16cd134e169824b057e2b9a1b4c43b087a1cf2002c00506aa0da2254c4a915de0d5457644a986b20d5c57544a7801a2052251c827083e208a0bcc52b049a05e224bc0b902f50a6e076858d18510796141829a821f043c0f2449584021e4a23fc0b30bd511ce42e88ad11a200cc43e43cf86960f3a11cc1c3017208e2231c1c10bd5113605c829a888f12fc58c443395f226fc1aa8af484df135c137441b84920a4c1c94413887610f446a440d88423082069c0d317b1102e02782e688130b6416d87dc824b04945fa41dd857e0772202c2c103c20b441e2c4d907890e760eb824486c7130c5ef42b38a520e720bcc42d06ee0d8c0bc82b30cc2128c2b043ef96ca2d6418f439f8a5a0e7a158c4c305610f561b88bac879f10cc20543cd96b605ea1e2c55b078a13ac60843c5969e139c2ad43c3897e154a179c48308fa0bcc61f43c1820228821dbc99f150e056451543b185fe0eba1d6cb7b1602102c20484a109de15821cfc4d308e50e7621489d285d314641288ad305d1093e4bf816f1411003e007827b049d0de649a889e86eb108c324434f806621721a6c43d112d0cee2288aa0853704740bd8b5b05350cb6006879e846b0fb41f7832c846708d41198c1a865b070c05e8b2c86432d342af4311883e22a2178c66517d10bbe295885885d714a456442c78996157a066c1df045a0332121c371083e090a158c1e1058211fa157c52b0335084e10982de8557147c2238b1c854710f45bc428f8766110213ac37f0842104a137c51f0ab1082e2af83410cc107be60085f083cf03dc28d8bb6836f03dc17581b70c3e0bfc0f741e5819e15e20eec2d3056107561a38b4483130a8c0c441b7898a03dc17581a3041e187c17f809301c506b611d8374831307541384033801a082c45b8033031220bc0d688cc831300341058189116d06b61498ab700b506260198847059a04042dd403383ca00cc20e820b001a09342a382a7051e22dc0d68429089206241e081b70f6906b628c87370e760e3c27684150c42094c0cf87b504e619141488ab68313151c32282c1121e195202cc07304e900ce0d6820b0a1a003429282a7051e062432a803306de23ac25f85570bfe1f0c41b891105f61fd416f8485099e0162019c5ef0c0e17a4211850d0a4a09342a3863d006624140ee83e9073e163c31f839d122e045c14a832d08a2245405d85eb008a01041e141dd8846125c105850d001a0a9c16685570bfe244c3e181b7106d06b6006820b04de1434292824d0a8e06b40c486550bde18f424b81dd11d20fa431f81e7090a20fc17d85570f95)))) (q (q (ReplayFast.packedGroup 6 0x5640ae8996804f0ce419b8992801703dc0a5807f024a0144005825d071e0dcc1fe83ff17ea009c03b80a9018a02fc1708081089a25d44ff816f1651049607b85191776141c1d782ff07020f5a043c97513fe05c453d408193a20a6c4a540519782141c07b814f029609dc03f8183004f03dc1294015890a03dc0138335024a0f9c0ea82910c3e005422d85010502268437d84b7098e052c09880810d5a1bd4028878a810312fc19386350bde1cbc285853e804f049404080f7029e0e740134081866a0d1c07b85190312124c04383af0a0e09dc22c819f0101021e19a834701ee062424984dd08be115c13b833b0a0a021c0e7412581ee14645dd82710a0e0492040c4ff0a06137414083d50102021e043814887070a0c60d438180be038a19dc5010a0a124c17f84dd05020204071428189ba26820e7c50113420bfc071400b8016156a0d1c947139a05644e0400b80160a041158427004d060e0cf83d4815f02bc4be402781ee0cd40ea81cf0306068c0cf802700fe0f54129c05f07ad073e07b851904ee073c280850704a60ebc17f814b00fe00a402f89a116920f5a19ac0f717820eac283845f04ed0a0600580f7177609c42838427030703dc28c812588be0eba076c04d066a01da005c4271636002c076812505020e0426f837308920cec1c18a0702e6060a1c1c00b024a04b45fa43819686283c2248aa702e60b8454b4281801603b412e838f0502137c1c0855101ee271c07b815b05c227a21c0cb7700150a06005825d071e2ddc2a8800b01ee0b841cc418385c22a3a092c0ed001603dc1c7842706e60eac0c184df004e09740928ba105c20a042a88a0715322cd454f80cf0776046a140c9d513d2056c4e34183884e03dc0a780ed08f6109c5e08383070203dc1d58373001609741c7802700fe060c5d0812505020b842a883988307012c0c1447b817202f4551439993b2151c4e542f597420c5c17a83ae81db109c076418381c600a40c1827685f305840ac89c885db0564492429b82b2057c4e24281965e2a9454e83250a5907160ad8964832705640af8a3881db114407b814f029601fc5e085070c3e0222005c427032603dc00584df01da279412e838f14fe2e74226419381ee053c07b814b00fe0bec04440ed884e002c14d8bbb0a0e0a045e0838f04ba07140c9811901ee09c426f822b06e6009c173845116e6281c0768283015e29ac4be821d03910a6e140800b09be2eec28380f7084e27542288bc0850302e400581c501ee2eec138829b00820a02076c0ed0056164c24582f88503140408e825d084e071c1768487091617ac38e847b0502120214dc11d017209741c7829b1776141c1cc800b09be03dc213837317820ffc0848451138d002e07b825d071e002c54289e70aa302e4226c1170535002e07b825d071e15442aa8113038611340c9800b05061634537859f092d11360e189dd13b20a0c2264555804e15542adc0f70aaf109c0a7455584ba155408c838f01da16342cf8bbb0a0e051c5e08b43092e283a176c04d05d915561cc80f713960dcc08645519776140407b827100960a04593847b084e0bb22a3c15b13d50bb607b814f0296141c07b8519028e01fc1d782ed01c5041e1cc8106832704640c980ec8a5b27640158a0e887714a421d451b85b60b643ed44f59522269c0ac8a3289e314cc1f144ef858e2c7420444eb852e0a2c08a853c89d327dc524815912d9059e274816b02aa059c4a844e989ce054c0a8895a893b05a424e815102ae258a0b4c4e9093a05a2274c96713e205c452644bb82e229b21cec0c5073905e609b8178880b07a426284ba84b7130c20241e183c20b0412d44d589aa2daa0c2c185034912a627e85070751128642b8293119112760a984e880e301c45d8449b92d229140ac89f287eb03ec525815102b225ba126c809049a204a1e6c32f07e9071e0e3811d079a0a8223ec06f00ea091223bc52b051111d64fd815912e111be424824910250abe28982bf055d11a60e185ea876b148c31285ef151a11bc1da8538856b0a4c292853c83d7079c17082b4810707ac04141b383c6094c0d942ad857e0ab2203c4a1093a101a1c6c04b03060e32233c22d0b5906de26081b680b30164229443b887604045b48466850f181c1b786a5050e0f1a233c43b1649116e128819b162511560608652883710941f241b7805a00c4302419783760a0c1318196802b00540db40d1802a03420fac01503e9105600a8414883300542c3440b802a16a21c6c01507190fb600a847481c7005407143e5802a2e921ecc015175d0f5e00a8b968483005412043d5802a0f92014c015005101de00a807687a713fc28184fb16d90c8619083c28183030420543cb8a8a0f52179c4b505e50f162178bc6877314645db43998a320f2a13bc51904ed0e4e21c8a2c871314441e9431f8a1e116a085c51902150c6e28f8476855b15b458a824b0636126c15642d1828218ba165c15312c10a3629989a084ff057c0b78a0684e7047c08e853c84d3147c2d78b9084ab28f41aa8a408467057c0ad8962843f01340238aa113060d5454d40db81b618cc042420780de01b424941ef8a16144446f40df84762f8c06f82811691078e28c8272839f146412a827683370b845d94015802a1cda0bbc51317c1048e25f82cb07b100ee0af816f13fd) (q (ReplayFast.packedGroup 6 0xd1a219c5171779021e043843280430534010814e8ac7147c2d78baa8a2b0a4c55e42f1887a135c04e82f084cf099c0a543538f220b04407433587be0d4c1be8279173d09de08e80b908d10206040833504ed130e53a899102a6294219dc51506e214ac124833a897b2e1c1f144a5894a2cc225dc1bd050612f224dc32f024215aa1d1c3a30a1112261cb844c84ab09544b1444384b204e45a5440782b212ea0e5c1010b3906ce0e581b287970c1c2448c0286bb07bc2294203898615dc2218202868f01244f742f186ba17f4178433b880e0f2a191c8b501ae22da107c50b0a3e2b0206bc8b110a214ac38984bf0abe199433085f50ada158c41282af02ee2c3c438841d0f560fb44578a93114207b426584c501be083c191807d01260cec0a58b4b03b2034c06b802902d20bfc22484a88677024c26281ed027205141d5849b033a12142bf432385c60832107c517098a07b45838b3b176604e409e83ab005215e407a814505fe0b9c120820f0c720cec1a384a881bf0b7419184f301bd158e428852b0ac621c4389800b07da228454988ae859705340a5807d01a60b2a0d9c1c9036515e60a282e50b7d15de261855280bb02bc02e41cd839a15da215cbd701f10de62bc842a85df213c006886e83df108c17788bf05de108c45d837905de108c213841d03de2f843278b01006e219428f8b9110bd0de6177842311810bbe1bc8427083a0bbc2cb88aa85df0de4213858306e2107421a8a9309320bba2c1c41d114e22a4087c435021d0de64698427083a160c4568379119916762928b56841710d41054597919e15a444e437997c2193c5bd83788b27132c105432d865a1e8a24ec49d1191163e56186308b1312fc00b4569886215a22c1c50b0a22238a1e5c3cb1649159e05d8586837f0cc40df8b028abf0b641a2454782be288a281c857001a21da275c10116e62832216c5670a4210b213fc43504fd0f3e32c83ce87630ec42f3449d90c21274442442d89922ed2085c42d0a05037606e810a836313740d8449f8a4a13aa143c531050d101e24f84068307070c0c14467823a044c0908a0882cb119c2a3897702ca28022a3c15302a2255a0e7c1cf1509064e4d68193152d01d603980748a5b14b44694115822a157c2a38a8089f7147c2c4853c87c31f1c11687f886a713e427d83e0810f0d4c04343578b0620ea1a9c35306ae26d208ac11f022916364ba84df1309162e20c81048b0f0cbc58143f3865e0fca2b4c5690c95160e41988190066203215ac50f0569043e28f850b021d140e1bb85028af315e4218842d11a915e646b843711c9159629485648ae312141ce45658a5615922b7c50b108a144c47b45698ade199c137432d865a1ec22b3c5fb123506c60f881b08acb147c431434f91a20d3c456456391660034428456185ae139a1e5c6630cc22b341e540b1816201722aac1d3034906165a08184849f155412744058dc604043a543b185f22532176c92f05da247a1d7c9ab146e056454a43238a9608ec0f1c3b1075e10120cfc19f03c5025e19180970b45045608a81211401157e08e8111144915760fd855b9316284c0ac8a648447088c5e9885684470b6442b4185830a088a2aac15b02be257a2a3c113141114fe45b810110b906c60d8822281970254065452d90f6233c006885a8a0b0afc1608792863b147c18e853a8a07132c30c840e836b0d2c30b81b489ff260c0b78a0c893b003401988e088eb21cc006885288cf27d44b58159148d0c8e191815b02b226a2191ca3502be2582059c0b9016624ea002ca61000a25ca13fc4bf0ae105a60dc816908ea057413f432189960c82002c3230009039607285f2837304c424e4179859e05e2081c4c108cd02be05c80ae816f06e40814005816e0012269c51309a500ee50d803b12aa056c4ba41c582ce064c0e244e995aa18dc53a43c38a160f0a247c331091d139e5a88b5300cd12b608e8111144d0d663d6822d0fc902b605d80ad1375099605c80ad132d021e1328af080a3021c02885d3144109961ac89b883ab07542fb425384a6099224dc39d033a0eaa133c33d0029094e13389df04c2276a013c02704a50fd609b86008777126c1dd815302a225521ddc97502ca27fa165c3bb07ea0b2c525447b82b6057c4ac4197819e065a04bca0b02de260203fc07f012d11665658a7302ba2862133c26504ce098c554433f867e167222bc06f00d610021ddc3f513f107560ea815d02a2295a1d8c4b117910ebe2568ba887570f5428b83b100510e7628b80d884cb2aac55e826513c10e66258897887031f3c15f87a48677145c6214339897e13043d9429b809e194a05fc0bf05350cd60ad8159134902fe05c80be853702fc05e80b51259059e4c28167141d01d603a82a482cf05bc54b4015802a059a13fc161129d09de4ae827f146109c605d83310bd5009e05c802682cf139c0b3896702de27c2129c0af004d07564f98157144102be05e80ae839f28a40ac899c834726640ad8956831329dc5298151143905260a481a28017109c0054183837a299a0a4c14902a605444a24149938605944a4401582ce13a40af815b129d002e00a82fb001504960e881d704e100460088096817f02fc05980bb127102fe49480b714ed0206040897c8017002c03680f707ad002e07b800b029d020613f8a8e80a3) (ReplayFast.packedGroup 6 0x8c41b384e480ef213c03b886f001a22a203bc077114e213c5b586650bea040c22d87a880ef229c411884f063e22a2032c8a500ca229c45284871151019626a884e80c7107401a40618a1e147c1b1405f816629ec05a892e80bb0bfc00c400f801e106a02dc00f0755015e00782e8809b003c068404b801e07d2024c00f0131011e0078414807b003c1f64039801e038a01ac00f07c900a600783d8803b003c120401b801e0f5200cc00f0051005e0078076802305744bd400f801e017c032836a801f005c3bf80170036004400c84290f0e003c2438b7f0cc617bc367838b0de9003e243842916fe19943138471063219845af803d04ba002c33b875b0e8a016c03c830b05561d9421f8771120e175420b81350266060400740178036004400c8727003a10a425f8b7f0cc617bc33285f50c4e112401e804700921cbc285830f0632246c24385c90cde0c24233832b00ba005a00ec01b002200643938449085200d4031801108d6006c00c80650e4e124c25f842916fe198c2f786650bea189c2938449007a011c024801d0a160c6448d84870b92119c29c8017045602bc01c8325087e1cf4339835508d2163201cc03d008e19d439f830708d20d544c24035897e2dfc33185ef0cca17d431386610a4e00f4023804906821cbc385866d0a160c6448d84870b920c1c233832b0a7202bc581401d8ede10fc3b140198f16018c008846b00360194249842900c21e043c48487003a1d9c21f8747010e002c36882a50031007600887890f0200d43ae800b003900d603c8746803b006c00887890a161e042438521097e132433c806308d601942498449007a011c02486d100320a4417082e50ae610b422e8a4302ce009c0dd830907d617aa00cc01905261bda00cc0470092073a008c70b00321c7c00d872f088a0134025801d090a04140ca848100721bdc378869f00221bd436a84bf006a096c35982fb0cf900e601c800d088a004408086fe8073111400880390e0d00762148449088a0134024801d087e13c41468b3f06da0df426380870a3e015c37a86e916221b8a043c0ad0f01015e02b805b8a1614343ad40578a4a1564331804b008e0c7413e82830c7a23e40ac88fe803b10a4026804b00ae120c14082f3096e1b74292805b003a003401987810d5e1d7400586d102461e2a02dc2d10881015e214851d0022016c37b86e70dea1bc436a84d70ab212fc33180570bde0afc31f86b300161b8a02dc51d00720072008c50100c2017c031806508822e8c0084039801a04043b3401d8e0e1c0437f870509ae15642858663055617bc149863f0d6e002c37e4019803600e404380190892007402680490ef61d9c1be84f0803b00742018441009a01241be84f10e3d00760268049003a10fc1be84f10ed1007600584cd08521d943b186c30ebe12fc28f826f00ae198c33082c3057e17342b6868d0dfe050400e401980720c8c00d8039010e112402d8429087e02b404e87770ed200643a8409d809a012c082828d090a12dc26e809c803309bc3308b5f0a3e018400c804700920d2c1b885691622103c1cb8779026204dc14681490e0a12dc21540ad8f161dcc121875c813b006c21f8429007a011c02480ad0ce21d643a6875b0d4e147c1a584bf0a16027416d82f109ce0aac4a8836504ed02b626680ad0a3e09bc33286630bea17bc06b86a90ee21ba408184bf07161a4419386c681af2c4439940ad8f0e1dbc20f8446810f112402680490ec21dd4464843f09e21e043b5837d0a3e1d54549877e80731c9c397801b0892016c01c83e90e1d016e0268047009228fc4af8355147500e600d828f001600e435f40118282004201cc01b088a016c39d806100be018c0328b550cc215b401c80118022053201cc14100721a04587870480b71cec5aa8b8b0a460ecc5aa86610ada00740a0805a803b0dfc00e805b8df600e6006805b0de900760258ba3160e140416482f316ae1bb200dc01b00721c2c1a5804d0096011c024801d01ae0d1c2b583e7089e021c20f875d0ce21d64218850b0a3e09bc12a821f0cc61984056811102a217bc5af853d0a72103c242837b020a056c3a883cb0aee12ec55c40d781ae1d9a00ec01b0e16007439d40398e161e2c01c875b06e2011c0268049086209541a58787043e09bc0a8861680731c2c3c5856b0eca0076218834b008e01245aa83770cc22d7c0dc840e8037006c3c58771003a109461081410e0a1e1c00686f4803b1e2c385875b009a011c024843d04aa00743b281010de900761d087870e0a00cc37a401b803600742b5875d0e9a1d641d086fd001a1b8a00ec70b003600742a0804d0096011c024842700721dcc33a875f16aa14a421b866304aa03f40808453043e0f9c05681590ede23ec4c689b70a1609a41de83d1030218f201cc4271842050437d870b0072198439d82d3054500e6385873b084e30840a086fb0c9a0d24098804d008e021c1b482d30072087c15680ad0d86113407b89ec80732d543318529008e0134024825509ae150437d821f05a6175c0ac854d0a9e23ec4db862b077a0aa200ec04d008e01243ae874b086e101412a401b8e161c6c39d8423003a0e3c21e801b00c20194200401d87421bec397800d0db9006e0268047010e0e3c00d8065003a0e5418180388aef012c023846d131a0d5455d456b87ee))) (q (q (ReplayFast.packedGroup 6 0x7843ef81f9007a0f84000822d10061f7429588011526157c3f98661001615b4587882a800307bc0718001001200bc172800700fa04ca003c1f900e2001c41581171676009c0bf805904c200da003c1f900e209740d98107002a0164003824503a2049401b8201028a03f2003c0a901920314040803f006e03f401680070006281453481bd00c9001e08e81c702f6064c2cf845f0b0215ec082808f0652001c17b403f84020704499892303ca24aa01bca5f142205644c3402f8012000407181f905ce00bc03e8083006e045c012882a806f0b9c0e9807d167600940d2400985c60022013c0d307ba052a004c2df00021304170800901a60ee4415825305860634434880111ee077c0b38b6b01160814332400985c20b7c000803714e227fc089804d0896112453b8a79065e00fc03e80270776014c080828307e6299c30781c900122972029c869058605141dc882a807f044c02080bf125200b41008a5d0392299c0c185d0806f013417082df0896112408a8037031228740ac8b1f132500de2248037143e05440ac8a55163e265201bc0bb02f616845c4800101c613041f983cd007e04042988a17006e1e0c3c288f701d6139a01bc17b0b42173c1618037038e0a840d4839a807f21a401a80d88003038c0fc810301b6112c22482e105c62b145638abd000229cc05d812102f616842e78b8907e60ecc0868a19020221a443587dd018e0a72017c21f0076039c53a8991089611240698b73007e2b3c568859113c60ecc029802e82072afc0388641150e267c1db815307ba296a071c40901c6200a06dc2e314e6116456585c301b605844c740c783be133c11684c1161e144c32b8203158216f42fa818f0322149c10b810309ca123c06381ae822f0b0c15e889081e32acc0af8a6281cf130c0aa8a45098605540b58974811b2124046887510da21f443d80e716fe198c33085ef0ada045c01584270a2e21e40a1832306e6204c0788b0f071606342b887a2828721e443680e7011a21d443e8b7f0cca189c187887681e321ec28585ef0b8e204c23780f105260ad41b6822904d5045e43680e7011a21d443e8b7f0cca189c331852b10f62cac439801706460c34143839e81cf21f42188873086e005c191408d90ee0234073887b0016204c289846f10fa21e4149852b0abe0b64331831b0b9a121423b828b034e04040a1832281cf21f443d886d0a5600ac5958873002e0c8c015887d06be21e2046c87910ee21b408b800b10da21dc43e87df05ae21ec1a286630bde142c5ed820f022e10742e3881308de0c7c1618293056a12143d183e700860e7428b8301031a09ac073808d177a0bd430d411790f621f4295802b165621cc00b835f064500be08b802f0acd00460b88010827f0c4445e413b862a13c2058c03f016103c62a0852e81c3096400c4063828a05a201bc03706be00f43fe82bb085e13da01bc51110060bac01b80630ff1036643582eb10c9035e41580d710560364253880a81b320ac06c880701c20d7c40b40e19056036440e851f1526005c1ab40d99056035c415800d1011035e40f8811006620d2065c56516a1029605480a5066d020e04180cb126e07ec49840cb840207fc5564083955e2afc0fe893e80db04f45a540658082044c1c14045808a01041e34059834628044bb816f14f9013e265858f09c101360ea8b1f00a101260ce808309fa0362010c2490a1e1514292810106ee16742e58b5f094a18ea00dc01b009a03d407885170032006c17f83a90c72019200ec5031191005e21f80590b32108c1d08375008e035c070845307f20fec19f84b5097212c409f8049004213cc00e801700fe01b402782e705be06c40c2820708c9005e10480cb0332005a00ec01d0c11012625884ed027e04ec02440e1887e016421184ed08a210fc1c283bf07be03841ae4059884610fc2d38b4300b20f72120c2ad0b96167211cc2fd04cd05560af815512d1087e274821f02ea058c4ba421f932e057c53d41a3834605642a3416d82da25ac52c8161148d05b60b6897702ae266a0b6c15302da2a0a0fbc2d905a621220fac475117900a60148bc083c7034c5de41cd80da07320e7c1e9041a12bc0f141b9883e00aa0c0c435075904ae09583a70745059e069814e8293179c17c894502ba0ec209bcbcd058904d608f8b36826703a40a64123820a0e5427a4105945e268c0ac8a8a81fb24744918159125503de07e80f705860afc3ce40fd8f42212c15e880e81ef0d4c40340ef8fb22014161878e81c70b6c16a886a81af0fdc19a40d1917a107c46740c78bc216d205ac00b005502ce11c80c7092d02be5b68bc301a60232056c435067502762d9849a813308b42b0408783ee04f45b840798a26142c415800b119101de19e8bc307a62efa032c3fd002d018620f829e805722b401587e3115201845e882ee80c322a4411850f0a3e00ac3f188a700c221bc16e81f317062c34451884f048e140421a829305b2180c18d8663090a121c2e688a501de0a22030c8231152147c45384cb09a622aa015c8a9114e01dc242802b05f61ea442782d716d619942de86a1112900ae03b88a71156142c245848d0a3e12fc24280650996208c16d806117561ea433286630bea171c2e6884f0b3a09241498289034e00ac06c892109f230c4240402b914e0634135802b112a) (ReplayFast.packedGroup 6 0xb6442c40278a82110c0138bb317022c1c59d808709fa091c28085070262006401780db01920c8c06585650cc622f41bb88f1021500be5ed827f10c9009e25f82dd004e07bc01e805b01b6216429584e7090a00ba02dc17717b60b2c327886502620602029c0df0092031c28d8bab0cc215b45f0841d006a006a024c8cf11a600f4021850f00ba014c242805d00b6234c01e80430092006c42d80ad005e00aa024c485007a110c433824905b213140178bab1146039c331835f00da173447384770a66069c24080490831017602e804280b7010c28788d300b60176149885a80b700f402984871189014e071831b05b2219a021c82d105600f400d882f021e209a017c51702fa014a00dc01b0a16143c416401b80ba00bc02d851f054e07e400d882d0d7a209c35c8809097e10d414a82d909b6158c273804f058a02f404e401b805e016c021829310b6214c21a801b01c1017602d802f00ba010e28f803300560a4c42d8a9310a500be02d844300ca1c6441388bf0e2a214c16c855f0492086418d8663005e12142e688b9098a010c23b81cb01ce069c191806d0092162a032c05b0a3e038c242848700f606e401588c506e213140738bb316960b2409880651139039e27e850108c101ee02d80e300bb1214021c4430a2e006c021817d00da017200dc05b04ae006c45f882d10b60a4c073401b84ae016c28f84cb083a0a9c0fc84bf00361af441386b91012014c24280e3052a024c28d87d307b6158c273804f058a08c404e401b897e095c262851f099601ec14986d710a61b6c06f843509de146c26d866500a600bc2fa848510aa138c248822b003616fa03dc507048e145c26284cb01d6214c16c855f063613ec331848507ce171c03d40eb84ae039e071848500a5038e26584350639016e20e81ed118220bc469856f037212fc42e85250526024c262805b0fda095c26781ab00a6231c242849108ba006c54440e1883a0384460805b037103865d982c9018e10745fb86630b8e17bc171805b037200ac42982b504920a4c26283970b8211e202dcbb305c62d2c0368443098a16fc23c8145033a016a06dc13f119d036611984fe813f0edc23d809e80c7034c03140d5823a044c08c8a0d01a6275a066c99b04c6253204fc903140501360e18213046d004e008816302ea2542002c0f5028a0354026892714be027c4fe80130cbe001204fc16f0cbe25ca026c04d0cbe00dc0af815b12a501361c7833d0766197c02680f11311013605d811f065e027a000c5f509ca0cc42de821b0b6e077c0db8613019a00040d4804c8163077c29284bf0a82133c32b86550b7a17d42f78613019a138c27281a909160136026890114e212ac14b8351016103261fb842701b1031e2858513105502de01587ad0f66107c13f87b48167196c15b80f88137095c0704079838a064a03bc15302ae265a032c4310369012e0eb81cc8067128c416401182e60042014c3870275007646680c91192012c01483f700ca045400e843510ae232c5f786610ada198c2f785cd0b8e0ecc16c80330a1601dc1248b0f056a0e2c2ce84a108ee0ccc1f880ff0c22046c2be80b704d501de1b9882880cb007421a885700522fbc33185cd06e60b6407d88c90b3a20a2025c4270096034c5bb814a8097007421a8857119600a45f786630bde14ac03c8291119214ec1b985cd07ee0df41d982d900ca13c4414804b11860924236847680cb00a41b98857119601e414888c907660c14025c52b003a10d45f786630bde14f429d85cd0cca17f416c80330e421c944148bcb1132092426b835b06c211dc24f809b037d00a642b82d9003a10d45f786630b9a181c1918179078a02341f380291052072c4644029884e00a40f5401d9176012c007801d10ae036c08080c70096019411188c9089201dc0068bef0cc617342ce83a5103501de42b80db0202012c46588c9111e09041d28842803b215c06d8101018e012c21080650446232c464850b081a01dc51b82e31442007444784eb05c20ac451384ad0165036e46480c710ae221c00688ea809700cc24e80330096228a06cc1e309790326453803390ae00cc06c88cc8067032446588cd0066239420f837906e2126446440338096215c46680c90066221c06cc35f119100ce42b80331191032606388cb10ae23d454988cc818f005c45d40bf817e035a062c07d029902fe07280ab8bda098c0a4404b806a05041a1804a81530b142ba8c28812b02540fb885c812b0b34046400980122852032c41300c9024e11d81e9098a06b4106819d0342006e21380950126006a047c4b917f5022e218826e80cb23ac21c88dc80a71314221842715f60bfc00c813d0c8501361398270807f045c1c0402f897e150429084870992143c5d583ef09ce013c18d8563005e198c0dd80bd0532097c1da8586805f1504243850f1756136418d85630cc60e4412f8a8c804f001c11585bf000e1fa4013841d006a233c468813f117a034422181ed012601f401780d3028a05a40ec8b610892006417f84a8805f216416a83450cc6181c118822f099e1cb4394814b026200bc19183f7086500be21a852b020202ac1e28377026a0f1a013c8cf004e20ac28987e910b20b545ed88d0804f08ac00384d10b7e05141dc82510335002610a8962800f1ec4000c001045a200c26588010fba)) (q (ReplayFast.packedGroup 6 0x16000802b0a2e002c00a84bf001a152c00982c70cc215b400c8323084e006c01c80110006001405782e3000e0534098801f101200241e0401f801a006c00a82c70cc215b458787ad0f6200843cf4019800200ac28b837d084e0fdc0f18b9f04f20f7a009c4350699000600a84cb000210a4105843d003e225a000c00d002a144416386610ada2f8420e83210b2600d400883130cc617bc33280030002209c161801b0f590006171800d10a614ac0088015097e132c2a1845b0f5a0d6400982e1000100360468023002a0064157800d1055008e00c808d1012005428982bf0046214c00e8017003e132c25f82b30645008e0ee80148033007400a808d00320cb416080228033002c0158015097e006442c850b0a3e1b5c36d825d0b4a07dc18d804f09ce08d42b14023802a006442c850b0a3e136c1e184290c9e007c58081f50116213200cc08d001a0b3c2958015003a132c5a884bf00160784330802b0f6215b414f80d1002e0c8c1b7843b07ce008c17d401590b60054467852d003600443d987eb003a2eac33285bd0d42227200ac045059e0232009c52b0131004616e80028013034c00182dd000e00240a082e30b7e0a9c008879b058a1e542f284350b0a017c048892f124a0444054401181a6000c16e8007001207fc58f8012801307bc0a6400780fa018a002c00305ba001403e800713ae0524008894c800f000c1708005002a0b7403e82e3000e014453d807704ca295c0a38b4315b2122456b4007800e07bc0a5400780060b8400282dd00fa005400c80d5008a0a9c0a08007004a02e405481fb0ab607240048159032e2632004c009142a1f5407787d70fa209ec14283890aa100965068983032e033c203813716821572003c007000900660b68a83044e051c5a180b915c2122456f401580060b7403e80ab004e0054131800702d9005600182dd00fa02ac4eb801182a6273c003c3dd00d601fa002c1ef029d000e00a8131008a07bc0088003010e050409c801d1676006400282e7089611245bb801b000e01f404280c10016009404180b6800f020401d84df00f200bc0ed809716162d1409180b500e9001600d8015000603a459d808702720064008804508fa011c0028007009a0b942248059006e0124014882b0c8e14dc03c4007800a000c00e8015008e11f407480110a96146412880570792191c02482e500f2001c29b8058800b00540a084410021000e008803f047a08ec5e88b09174e08fc0f78015008a0a9c5c1844b08920b94021811500960514029802d0d7a00140018a7d15ba24f405d82010151001655a8ab1000a00ca001c1c10062015400180a90402250c1978940806300c40208a8f08fe2502020c03101421254495402d822a2a1c5718ae5145624fc56d8aaf01760cbc020802d08c5014e3298037806e027c1308058809708ec11f83d68087012c01f401183de0054021801107ba034c035801b07ad010e00a8043163d00560f78053002a0ae4062405381a6052a026c55502fe0b9a023cb7707ba01c41734045808a146c3f682d510b901165c18053009a2c242838501089201141f18440808b014c2248bd103de011415c823b008e013411e8b09174e141c27e823f0592016c039813d01ea026c22080290c8e165202dc0b301da0ea2023c0470089014e026804505720b2432f8010809b0114025c0d3008f08ec0f7840a808b0b2401fcb3b05722f440f982e7053600fa021c2b917a2115201fc2e70096089201cc0c70aa5008e0f78023006a11ca011c02b0996007c0f78485087e10a4191836f0a52156433286630cc2199c2fa86070bde15b42cd80450c7e008c25f858900ce02f401e808d05a61914156889b0e5220ac1b280dd007208e40a682e109e604540268164807304c41c988588047121426585290ab2198c2f7863f119d007e00b8023008e007c02980a702d200440a082de8047108c01c8047003e028c061845316ba13cc0f880231706007422b800b0c9a103425a8131007e2e6c0c382210732010a01fc4230072011c00f80a30186114c22b840d026200740058b8316ba00fc103809304da010e19c82c90a5a023402180c70a0a180201fc4230072011c00f80a30186114c22b801d001613b4037831709e6008c2a480c1003a002c10e81950aae14d4095403980a6011c01184230a9205a400881410072016c17181b100ba2e6c0348411007e14d428b8508807f014c01f8169028200e4032406982d2050401f827500cb196c00882e1017d01760f8818b011e12ca02dc053007e00e40b48423071a0044171808f04ea016c023801f08460674044807f08ae114a02dc1690cb601a201cc42309da011c00f803900a60044170819e807f011c00f806b0146004401f805d00b6108c2768047003e00e40968b3280bb011c00f806b014600fc0b481410022016c1ff812d017d016e170812e807f05a40a0801101ea0514079812901ca17b417180d7039e00fc14980f680a7011c0118109024e01ac211807306d6114a021c08d04960932009c5dd05da05740b089188023010c00980108093093c27a40118022256c0b08a04808703641d7401b88b6006a017c0290881006e00d801c804f0b84066401b807a009c460802f02620124063802711a2006c1e7889e805f009c15c88d1003607bc1654027808601240638053004e) (ReplayFast.packedGroup 3 0x111a6000c0468001000a20bc1a7800b0039001600e808d0002025442e8005002e14fc000824111a1001600084bf0496144c15f83f51181000e0088003003a000401e88c105c6217439a8739008a001400d87b5045a234417080070056079c41782c30a29001e285822d097e02c403040058fda000600e800d008a0004015800d001e00540028429058e19842b686630bde173433285fd000200ac005800d0022000c171801b000e144c58787ad0d061e34342879f04921ec415a81cb0716122c246849f16061e9c0528210800f1e4c00680110fa619942de86a11041)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17044 : (runProg 6 (evenMask 217) (s17044,get4 s17044 0) p17044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s17044 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5310 u124 124) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z7191 u80 80),Z1093,Z1093⟩,(R Z2292 u124 124),Z3696⟩,⟨⟨(R u65 Z207 65),(R (R Z5540 u103 103) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1347,(R Z7439 u80 80),Z1347,Z1347⟩,(R Z2663 u113 113),Z4136⟩,⟨⟨(R u15 Z512 15),(R Z6301 u80 80),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u114 Z1752 114),(R u121 Z2938 121),(R Z4408 u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z6942 u80 80),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2117 121),Z3373,(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z7235,Z1177,Z1177⟩,(R u112 Z2375 112),Z3763⟩,⟨⟨(R Z328 u79 79),(R (R Z5663 u38 38) u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1420 u32 32),(R Z7476 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2728 53),Z4200⟩,⟨⟨(R u4 Z566 4),(R Z6749 u80 80),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1822 4),(R u57 Z3001 57),(R (R (R Z4497 u38 38) u102 102) u120 120)⟩,⟨⟨(R u114 Z903 114),(R Z6998 u94 94),(R u114 Z903 114),(R u114 Z903 114)⟩,Z2161,Z3471,(R (R Z5100 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5413 u120 120) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1219 96),Z7280,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3854⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5686 u38 38) u102 102) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,(R Z7644 u94 94),Z1509,Z1509⟩,(R u53 Z2757 53),Z4274⟩,⟨⟨(R u78 Z635 78),Z6850,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1860 68),(R u57 (R u53 Z3110 53) 57),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u4 Z984 4),Z7037,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2212,Z3548,(R Z5163 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5469 u91 91) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,(R Z7404 u80 80),Z1299,Z1299⟩,(R u114 (R Z2607 u113 113) 114),Z3882⟩,⟨⟨(R u65 Z430 65),(R (R Z5785 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7727,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R Z2880 u64 64),(R Z4330 u91 91)⟩,⟨⟨(R u15 Z714 15),Z6913,(R u15 Z714 15),(R u15 Z714 15)⟩,Z2003,Z3237,(R Z4608 u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7108 u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2238,Z3599,(R Z5233 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5315 u38 38) u91 91) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),(R Z7197 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2318,Z3722⟩,⟨⟨(R u65 Z219 65),(R Z5562 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1363,(R (R Z7450 u80 80) u94 94),Z1363,Z1363⟩,Z2674,Z4149⟩,⟨⟨(R Z543 u91 91),Z6497,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1773,(R u121 (R Z2945 u113 113) 121),(R (R (R Z4470 u38 38) u102 102) u103 103)⟩,⟨⟨(R u65 Z851 65),Z6954,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2125 121),Z3385,(R (R Z4728 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5359 u38 38) u102 102) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,Z7246,Z1181,Z1181⟩,Z2401,Z3800⟩,⟨⟨Z334,(R (R (R Z5669 u38 38) u102 102) u124 124),Z334,Z334⟩,⟨Z1452,Z7501,Z1452,Z1452⟩,(R u53 Z2735 53),Z4224⟩,⟨⟨(R u68 Z586 68),(R Z6781 u80 80),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1831 4),(R u57 Z3011 57),(R (R (R Z4501 u38 38) u102 102) u124 124)⟩,⟨⟨Z922,Z7005,Z922,Z922⟩,Z2183,Z3493,(R (R Z5128 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1239 57),(R Z7298 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u128 (R u112 Z2486 112) 128),Z3861⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z5702 u38 38) u102 102) u120 120) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1553,(R Z7648 u94 94),Z1553,Z1553⟩,(R u53 Z2807 53),(R Z4298 u120 120)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z6886 u80 80),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,Z1871,(R u121 (R u117 Z3148 117) 121),Z4554⟩,⟨⟨(R u68 Z999 68),Z7050,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2216,Z3572,(R Z5170 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1311,(R Z7414 u80 80),Z1311,Z1311⟩,(R u114 (R Z2611 u113 113) 114),Z3886⟩,⟨⟨(R Z461 u14 14),(R Z5795 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1659,Z7791,Z1659,Z1659⟩,(R u57 Z2917 57),(R Z4340 u91 91)⟩,⟨⟨(R u15 Z718 15),Z6920,(R u15 Z718 15),(R u15 Z718 15)⟩,(R (R Z2052 u38 38) u48 48),Z3323,Z4632⟩,⟨⟨(R u117 Z1053 117),Z7139,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2245,Z3613,(R (R (R Z5255 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5326 u91 91) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),Z7206,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2339,Z3730⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z5584 u124 124) u126 126),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1394,(R Z7456 u80 80),Z1394,Z1394⟩,(R u114 Z2696 114),Z4160⟩,⟨⟨(R u4 Z551 4),Z6581,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1789,(R u57 Z2952 57),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z875,Z6973,Z875,Z875⟩,Z2137,Z3417,(R Z5073 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5371 u103 103) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1192,Z7259,Z1192,Z1192⟩,Z2415,Z3826⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5676 u38 38) u102 102) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1471,Z7533,Z1471,Z1471⟩,(R u117 Z2740 117),(R Z4254 u91 91)⟩,⟨⟨Z599,Z6797,Z599,Z599⟩,(R u4 Z1837 4),(R u57 Z3015 57),(R (R (R Z4506 u38 38) u102 102) u126 126)⟩,⟨⟨Z956,Z7010,Z956,Z956⟩,Z2188,Z3501,(R (R (R Z5135 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u121 Z1268 121),Z7334,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u128 (R u112 Z2497 112) 128),Z3874⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z5706 u38 38) u102 102) u124 124) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1568,Z7655,Z1568,Z1568⟩,(R u53 Z2817 53),(R Z4312 u127 127)⟩,⟨⟨(R u15 Z706 15),(R Z6902 u80 80),(R u15 Z706 15),(R u15 Z706 15)⟩,Z1981,(R Z3179 u64 64),Z4572⟩,⟨⟨(R u68 Z1008 68),(R Z7070 u80 80),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2222,Z3585,(R Z5193 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5523 u38 38) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1335 u94 94),(R Z7423 u80 80),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2635,Z3934⟩,⟨⟨(R u78 Z473 78),(R (R Z5834 u120 120) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1694 65),Z7819,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2922 57),(R (R Z4356 u91 91) u120 120)⟩,⟨⟨(R u15 Z723 15),Z6929,(R u15 Z723 15),(R u15 Z723 15)⟩,(R u57 Z2089 57),Z3341,(R Z4644 u126 126)⟩,⟨⟨(R u117 Z1062 117),(R Z7173 u80 80),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2264 u48 48),Z3635,(R (R Z5266 u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5332,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R Z7228 u94 94),Z1153,Z1153⟩,Z2346,Z3737⟩,⟨⟨Z281,(R (R (R (R Z5659 u38 38) u102 102) u103 103) u120 120),Z281,Z281⟩,⟨Z1410,(R Z7468 u80 80),Z1410,Z1410⟩,(R u53 Z2724 53),(R Z4181 u126 126)⟩,⟨⟨(R u4 Z560 4),Z6714,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1814 u103 103),(R u121 (R u114 Z2981 114) 121),(R (R Z4483 u38 38) u102 102)⟩,⟨⟨Z891,Z6983,Z891,Z891⟩,Z2151,Z3427,(R Z5086 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5393 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1208 u32 32),Z7263,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u15 Z2419 15),Z3830⟩,⟨⟨(R u4 Z351 4),(R (R Z5682 u38 38) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1497 u94 94),Z7615,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u117 Z2751 117),(R (R Z4265 u38 38) u102 102)⟩,⟨⟨(R u78 Z631 78),Z6823,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1853 68),(R Z3073 u64 64),(R (R (R Z4511 u38 38) u102 102) u127 127)⟩,⟨⟨(R u4 Z973 4),Z7023,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2196,Z3534,(R (R Z5144 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5451 u38 38) u91 91) u102 102) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1280 121),Z7350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u114 Z2599 114),Z3878⟩,⟨⟨(R u65 Z422 65),(R (R Z5730 u103 103) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1572 15),Z7682,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2821 53),(R (R (R Z4322 u38 38) u91 91) u102 102)⟩,⟨⟨(R u15 Z710 15),(R Z6907 u94 94),(R u15 Z710 15),(R u15 Z710 15)⟩,Z1995,(R Z3232 u64 64),(R Z4580 u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z7080 u80 80),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2233,Z3593,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5529 u38 38) u102 102) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1340 u94 94),(R Z7429 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2649,(R Z3970 u127 127)⟩,⟨⟨Z490,Z6049,Z490,Z490⟩,⟨(R Z1736 u50 50),Z7837,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u121 Z2930 121),(R (R Z4374 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R (R Z6936 u80 80) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u57 Z2100 57),Z3355,(R Z4704 u126 126)⟩,⟨⟨Z1076,Z7184,Z1076,Z1076⟩,(R u112 Z2273 112),Z3644,(R Z5289 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5311 u124 124) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R (R Z7192 u80 80) u94 94),Z1098,Z1098⟩,Z2295,Z3710⟩,⟨⟨(R u65 Z208 65),(R (R Z5541 u103 103) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R Z7441 u80 80),Z1349,Z1349⟩,(R Z2665 u113 113),(R (R Z4141 u38 38) u102 102)⟩,⟨⟨Z517,(R Z6316 u80 80),Z517,Z517⟩,(R Z1760 u102 102),(R u121 Z2940 121),(R Z4410 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z6943 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),Z3375,(R (R Z4721 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5353 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z7239,Z1178,Z1178⟩,(R u112 (R u78 Z2378 78) 112),Z3784⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5664 u38 38) u102 102),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1431 96),(R Z7477 u80 80),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u53 Z2729 53),(R (R Z4206 u38 38) u102 102)⟩,⟨⟨(R u68 Z574 68),Z6755,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1825 4),(R u57 Z3002 57),(R (R (R Z4498 u38 38) u102 102) u120 120)⟩,⟨⟨(R u114 Z908 114),Z7001,(R u114 Z908 114),(R u114 Z908 114)⟩,Z2166,Z3472,(R (R Z5103 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5414 u120 120) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1222 96),Z7285,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u112 Z2481 112),Z3858⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5698 u38 38) u102 102) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1518,(R Z7645 u94 94),Z1518,Z1518⟩,(R u53 Z2762 53),Z4280⟩,⟨⟨(R Z651 u79 79),Z6851,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1862 68),(R u57 (R u53 Z3116 53) 57),(R (R Z4546 u103 103) u126 126)⟩,⟨⟨(R u4 Z987 4),(R Z7038 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2213,Z3550,(R Z5164 u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5478 u91 91) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R Z7406 u80 80),Z1300,Z1300⟩,(R u114 (R Z2608 u113 113) 114),Z3883⟩,⟨⟨(R u65 Z431 65),(R (R Z5787 u124 124) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7735 u94 94),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R Z2881 u64 64),(R Z4332 u91 91)⟩,⟨⟨(R u15 Z715 15),Z6914,(R u15 Z715 15),(R u15 Z715 15)⟩,Z2030,Z3317,(R Z4612 u124 124)⟩,⟨⟨(R u53 Z1038 53),Z7109,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2239,Z3601,(R (R Z5248 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5317 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,(R Z7198 u80 80),Z1125,Z1125⟩,Z2319,Z3726⟩,⟨⟨Z228,(R Z5565 u127 127),Z228,Z228⟩,⟨Z1364,(R Z7453 u80 80),Z1364,Z1364⟩,Z2683,Z4150⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6501,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,Z1777,(R u57 Z2947 57),(R (R (R Z4472 u38 38) u102 102) u103 103)⟩,⟨⟨(R Z859 u113 113),Z6956,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u121 Z2126 121),Z3412,(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5360 u38 38) u102 102) u124 124),Z35,Z35⟩,⟨Z1182,(R Z7248 u94 94),Z1182,Z1182⟩,Z2412,Z3803⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5670 u38 38) u102 102) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1455,(R Z7502 u94 94),Z1455,Z1455⟩,(R u53 Z2736 53),(R Z4240 u120 120)⟩,⟨⟨(R u68 Z587 68),(R Z6784 u80 80),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1833 4),(R u57 Z3012 57),(R (R (R Z4502 u38 38) u102 102) u124 124)⟩,⟨⟨Z935,Z7006,Z935,Z935⟩,Z2184,Z3495,(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5429 u91 91) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7303 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u128 (R u112 Z2488 112) 128),Z3866⟩,⟨⟨(R Z384 u80 80),(R (R (R (R Z5703 u38 38) u102 102) u120 120) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1564,(R Z7649 u94 94),Z1564,Z1564⟩,(R u53 Z2808 53),(R Z4302 u124 124)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z6889,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,(R u53 Z1885 53),(R u121 (R u117 Z3149 117) 121),Z4556⟩,⟨⟨(R u68 Z1002 68),Z7051,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2217,Z3574,(R Z5171 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1312,(R Z7417 u80 80),Z1312,Z1312⟩,Z2613,(R Z3915 u91 91)⟩,⟨⟨(R Z462 u14 14),(R (R Z5813 u120 120) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1663 1),Z7797,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2918 57),(R Z4350 u91 91)⟩,⟨⟨(R u15 Z719 15),Z6921,(R u15 Z719 15),(R u15 Z719 15)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3325,(R Z4636 u120 120)⟩,⟨⟨(R u117 Z1056 117),Z7143,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2252,Z3620,(R (R (R Z5256 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5328 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z7212,Z1129,Z1129⟩,Z2342,Z3732⟩,⟨⟨(R u78 Z262 78),(R (R Z5586 u126 126) u127 127),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1398,(R Z7457 u80 80),Z1398,Z1398⟩,(R (R Z2717 u120 120) u124 124),(R Z4173 u120 120)⟩,⟨⟨(R u4 Z554 4),Z6585,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1791,(R u57 Z2953 57),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z885,Z6976,Z885,Z885⟩,Z2140,Z3418,(R (R Z5076 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5374,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1195,Z7260,Z1195,Z1195⟩,(R u15 Z2416 15),Z3827⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5677 u38 38) u102 102) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1473,Z7534,Z1473,Z1473⟩,(R u117 Z2741 117),(R Z4256 u91 91)⟩,⟨⟨(R u15 Z612 15),Z6809,(R u15 Z612 15),(R u15 Z612 15)⟩,(R u4 Z1838 4),(R u121 Z3039 121),(R (R (R Z4508 u38 38) u102 102) u126 126)⟩,⟨⟨(R Z964 u91 91),Z7013,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2189,Z3505,(R (R (R Z5136 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1270 121),Z7337,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 (R Z2502 u80 80) 112),Z3875⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5707 u38 38) u102 102) u126 126) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1569 15),Z7656,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2818 53),(R Z4314 u91 91)⟩,⟨⟨(R u15 Z707 15),Z6903,(R u15 Z707 15),(R u15 Z707 15)⟩,Z1982,(R Z3180 u64 64),(R Z4574 u120 120)⟩,⟨⟨(R u68 Z1010 68),(R Z7073 u80 80),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2223,Z3586,(R (R Z5196 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5524 u38 38) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1336 u94 94),(R (R Z7424 u80 80) u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2639,Z3938⟩,⟨⟨(R u78 Z478 78),(R (R Z5837 u126 126) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1698 65),Z7824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2927 57),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u15 Z724 15),(R Z6932 u80 80),(R u15 Z724 15),(R u15 Z724 15)⟩,(R u57 Z2091 57),Z3351,(R Z4648 u127 127)⟩,⟨⟨(R u117 Z1064 117),Z7176,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2267 u48 48),Z3637,(R Z5274 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5336 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z7229,Z1154,Z1154⟩,Z2347,Z3739⟩,⟨⟨(R u15 Z290 15),(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1415 u32 32),(R Z7471 u80 80),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2725 53),(R Z4183 u126 126)⟩,⟨⟨(R u4 Z561 4),(R Z6716 u80 80),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1815,(R u121 Z2982 121),(R (R Z4484 u38 38) u102 102)⟩,⟨⟨Z895,Z6989,Z895,Z895⟩,Z2154,Z3465,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5394 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1210 96),Z7273,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u15 Z2420 15),Z3835⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5683 u38 38) u102 102) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1498 u94 94),Z7620,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 (R Z2752 u113 113) 117),(R (R Z4266 u38 38) u102 102)⟩,⟨⟨(R u78 Z632 78),Z6826,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u68 Z1854 68),(R Z3074 u64 64),(R (R (R Z4512 u38 38) u102 102) u127 127)⟩,⟨⟨(R u4 Z976 4),Z7024,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2198,Z3536,(R (R Z5146 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R (R Z5452 u38 38) u91 91) u102 102) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u91 91),(R Z7353 u94 94),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u114 Z2600 114),Z3879⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1573 15),(R Z7688 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2822 53),(R (R (R Z4323 u38 38) u91 91) u102 102)⟩,⟨⟨(R u15 Z711 15),Z6908,(R u15 Z711 15),(R u15 Z711 15)⟩,Z1998,(R Z3233 u64 64),(R Z4584 u126 126)⟩,⟨⟨(R u68 Z1016 68),Z7083,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2234,Z3595,(R (R (R Z5210 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5530 u38 38) u102 102) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1343,(R Z7431 u80 80),Z1343,Z1343⟩,(R Z2660 u113 113),(R Z4130 u91 91)⟩,⟨⟨Z493,Z6089,Z493,Z493⟩,(R (R Z1737 u38 38) u50 50),(R u121 Z2933 121),(R (R Z4376 u38 38) u102 102)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z6937 u80 80),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,(R u57 Z2102 57),Z3357,(R Z4708 u127 127)⟩,⟨⟨Z1087,Z7185,Z1087,Z1087⟩,(R u112 Z2275 112),Z3645,(R Z5290 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5312 u126 126) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1099,(R Z7193 u80 80),Z1099,Z1099⟩,Z2296,Z3718⟩,⟨⟨(R u65 Z212 65),(R Z5547 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1350,(R Z7442 u80 80),Z1350,Z1350⟩,Z2666,(R (R Z4143 u38 38) u102 102)⟩,⟨⟨Z523,(R Z6333 u80 80),Z523,Z523⟩,Z1765,(R u121 Z2941 121),(R Z4416 u126 126)⟩,⟨⟨(R u65 Z843 65),(R Z6944 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2121 121),Z3376,(R (R Z4723 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5354 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z7243,Z1179,Z1179⟩,(R u78 Z2381 78),Z3787⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5667 u38 38) u102 102),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7481 u80 80),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u53 Z2731 53),(R (R Z4208 u38 38) u102 102)⟩,⟨⟨(R u68 Z580 68),Z6761,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1827 4),(R u57 Z3003 57),(R (R (R Z4499 u38 38) u102 102) u120 120)⟩,⟨⟨Z911,Z7003,Z911,Z911⟩,Z2177,Z3488,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5416 u124 124) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1231 u120 120),(R Z7295 u80 80),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u128 (R u112 Z2483 112) 128),Z3859⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5700 u38 38) u102 102) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7646 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 (R u114 Z2786 114) 117),Z4282⟩,⟨⟨(R u78 Z683 78),Z6884,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u68 Z1863 68),(R u57 (R u53 Z3122 53) 57),(R (R Z4548 u103 103) u126 126)⟩,⟨⟨(R u4 Z989 4),Z7044,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2214,Z3559,(R Z5168 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5485 u91 91) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R Z7408 u80 80),Z1302,Z1302⟩,(R u114 (R Z2609 u113 113) 114),Z3884⟩,⟨⟨Z436,(R Z5792 u120 120),Z436,Z436⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7736 u94 94),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R Z2883 u64 64),(R Z4334 u91 91)⟩,⟨⟨(R u15 Z716 15),Z6915,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2036,Z3319,(R Z4616 u126 126)⟩,⟨⟨(R u53 Z1041 53),Z7122,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2240,Z3602,(R (R Z5250 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5319 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),(R Z7199 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2320,Z3727⟩,⟨⟨(R Z249 u14 14),(R (R Z5582 u120 120) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1365,(R Z7454 u80 80),Z1365,Z1365⟩,Z2684,Z4156⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6521,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z1782,(R u57 Z2949 57),(R (R Z4474 u38 38) u102 102)⟩,⟨⟨Z864,Z6968,Z864,Z864⟩,(R u121 Z2128 121),Z3413,(R (R Z5061 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5361 u38 38) u102 102) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,(R Z7254 u94 94),Z1186,Z1186⟩,Z2413,Z3806⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5671 u38 38) u102 102) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1469,Z7503,Z1469,Z1469⟩,(R u117 Z2737 117),(R Z4248 u126 126)⟩,⟨⟨(R u68 Z592 68),(R Z6787 u80 80),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1834 4),(R u57 Z3013 57),(R (R (R Z4503 u38 38) u102 102) u124 124)⟩,⟨⟨Z940,Z7007,Z940,Z940⟩,Z2185,Z3498,(R (R Z5130 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1248 57),(R Z7304 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u112 Z2491 112),Z3868⟩,⟨⟨Z387,(R (R (R (R Z5704 u38 38) u102 102) u120 120) u127 127),Z387,Z387⟩,⟨(R u15 Z1565 15),(R Z7650 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2809 53),(R Z4305 u126 126)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z6898,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,(R u117 Z1914 117),Z3177,Z4560⟩,⟨⟨(R u68 Z1004 68),(R Z7053 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2220,Z3575,(R (R Z5188 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1322,(R Z7420 u80 80),Z1322,Z1322⟩,Z2623,(R (R Z3926 u38 38) u102 102)⟩,⟨⟨(R Z466 u14 14),(R Z5830 u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u65 Z1689 65),Z7800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2920 57),(R Z4352 u91 91)⟩,⟨⟨(R u15 Z720 15),Z6923,(R u15 Z720 15),(R u15 Z720 15)⟩,Z2083,Z3331,(R Z4638 u124 124)⟩,⟨⟨(R u117 Z1058 117),Z7155,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2256,Z3632,(R (R (R Z5257 u38 38) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,Z7224,Z1135,Z1135⟩,Z2344,Z3733⟩,⟨⟨(R u78 Z268 78),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1403,(R Z7458 u80 80),Z1403,Z1403⟩,(R u53 Z2721 53),(R Z4175 u120 120)⟩,⟨⟨(R u4 Z555 4),Z6657,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1805,(R u57 Z2956 57),(R (R Z4481 u38 38) u102 102)⟩,⟨⟨(R Z887 u50 50),Z6977,(R Z887 u50 50),(R Z887 u50 50)⟩,Z2147,Z3420,Z5080⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5381 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1198,Z7261,Z1198,Z1198⟩,(R u15 Z2417 15),Z3828⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5678 u38 38) u102 102) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1495 u94 94),Z7535,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 Z2744 117),Z4258⟩,⟨⟨(R u15 Z614 15),(R Z6819 u94 94),(R u15 Z614 15),(R u15 Z614 15)⟩,(R u68 Z1848 68),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z4509 u38 38) u102 102) u127 127)⟩,⟨⟨(R Z967 u91 91),Z7018,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2191,Z3506,(R (R (R Z5137 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5449 u38 38) u91 91) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1271 121),Z7338,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3876⟩,⟨⟨(R u65 Z418 65),(R (R Z5721 u103 103) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1570 15),Z7657,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2819 53),(R Z4316 u91 91)⟩,⟨⟨(R u15 Z708 15),Z6905,(R u15 Z708 15),(R u15 Z708 15)⟩,Z1984,(R Z3181 u64 64),(R Z4576 u120 120)⟩,⟨⟨(R u68 Z1012 68),(R Z7076 u80 80),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2224,Z3589,Z5200⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5527 u38 38) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1337 u94 94),(R Z7425 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2647,Z3942⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1700 65),Z7827,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2928 57),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R u15 Z725 15),(R Z6934 u80 80),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u57 Z2093 57),Z3352,(R Z4696 u120 120)⟩,⟨⟨(R u117 Z1067 117),Z7177,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2268 u48 48),Z3641,(R Z5284 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5338 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z7232,Z1172,Z1172⟩,Z2348,Z3741⟩,⟨⟨(R u15 Z301 15),(R (R (R (R Z5661 u38 38) u102 102) u103 103) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1417 u32 32),(R Z7472 u80 80),(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R u53 Z2726 53),(R Z4188 u127 127)⟩,⟨⟨(R u4 Z563 4),Z6722,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1816 u103 103),Z2999,(R (R Z4493 u38 38) u102 102)⟩,⟨⟨(R u114 Z897 114),Z6990,(R u114 Z897 114),(R u114 Z897 114)⟩,Z2157,Z3467,(R Z5088 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5395 u126 126),Z88,Z88⟩,⟨(R u96 Z1213 96),Z7275,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u15 Z2421 15),Z3837⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5684 u38 38) u102 102) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1505,(R Z7633 u94 94),Z1505,Z1505⟩,Z2753,(R (R Z4267 u38 38) u102 102)⟩,⟨⟨(R u78 Z633 78),Z6830,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1857 68),(R Z3075 u64 64),(R Z4520 u103 103)⟩,⟨⟨(R u4 Z978 4),Z7028,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2204,Z3540,(R Z5155 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z5453 u38 38) u91 91) u102 102) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,(R Z7399 u80 80),Z1288,Z1288⟩,(R u114 Z2601 114),Z3880⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5749 u103 103) u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1581 96),Z7699,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u117 Z2845 117),(R (R (R Z4324 u38 38) u91 91) u102 102)⟩,⟨⟨(R u15 Z712 15),Z6911,(R u15 Z712 15),(R u15 Z712 15)⟩,Z2001,(R Z3234 u64 64),(R Z4588 u127 127)⟩,⟨⟨Z1023,Z7105,Z1023,Z1023⟩,Z2236,Z3596,(R (R Z5219 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5531 u38 38) u102 102) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1344,(R Z7435 u80 80),Z1344,Z1344⟩,(R Z2661 u113 113),(R Z4132 u91 91)⟩,⟨⟨(R u15 Z500 15),Z6197,(R u15 Z500 15),(R u15 Z500 15)⟩,(R (R Z1738 u38 38) u50 50),(R u121 Z2934 121),Z4384⟩,⟨⟨Z811,(R Z6940 u80 80),Z811,Z811⟩,(R u121 Z2112 121),Z3359,(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z1088,(R Z7188 u80 80),Z1088,Z1088⟩,(R u112 Z2279 112),Z3684,(R Z5291 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5313 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),(R Z7196 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2316,Z3719⟩,⟨⟨(R u65 Z218 65),(R Z5555 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1355,(R (R Z7444 u80 80) u94 94),Z1355,Z1355⟩,Z2671,(R (R Z4144 u38 38) u102 102)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6456 u94 94),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,Z1771,(R u121 Z2944 121),(R Z4420 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6950,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2123 121),Z3378,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5355 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z7245,Z1180,Z1180⟩,(R u112 (R u78 Z2387 78) 112),Z3789⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z5668 u38 38) u102 102) u120 120),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1447,(R Z7486 u80 80),Z1447,Z1447⟩,(R u53 Z2732 53),Z4216⟩,⟨⟨(R u68 Z581 68),(R Z6779 u80 80),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1828 4),(R u57 Z3010 57),(R (R (R Z4500 u38 38) u102 102) u120 120)⟩,⟨⟨Z917,Z7004,Z917,Z917⟩,Z2178,Z3491,(R (R (R Z5127 u38 38) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5417 u126 126) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R Z7296 u80 80),Z1235,Z1235⟩,(R u112 Z2485 112),Z3860⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5701 u38 38) u102 102) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z7647 u94 94),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,Z2806,Z4284⟩,⟨⟨(R u78 Z687 78),Z6885,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u68 Z1864 68),(R u57 (R u53 Z3123 53) 57),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R u4 Z990 4),Z7047,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2215,Z3566,(R Z5169 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5486 u91 91) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1305,(R Z7411 u80 80),Z1305,Z1305⟩,(R u114 (R Z2610 u113 113) 114),Z3885⟩,⟨⟨Z440,(R Z5794 u126 126),Z440,Z440⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z7789,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,(R u57 Z2914 57),(R Z4336 u91 91)⟩,⟨⟨(R u15 Z717 15),(R Z6917 u80 80),(R u15 Z717 15),(R u15 Z717 15)⟩,Z2040,Z3321,(R Z4620 u127 127)⟩,⟨⟨(R u53 Z1043 53),Z7126,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2242,Z3603,(R (R (R Z5254 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5325 u91 91) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1127 u94 94),(R Z7200 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2321,Z3729⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5583 u120 120) u127 127),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1367,(R Z7455 u80 80),Z1367,Z1367⟩,(R Z2690 u50 50),Z4158⟩,⟨⟨(R u4 Z548 4),(R Z6549 u94 94),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1787,(R u57 Z2950 57),(R (R Z4476 u38 38) u102 102)⟩,⟨⟨Z869,(R Z6972 u94 94),Z869,Z869⟩,Z2136,Z3415,(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5362 u38 38) u102 102) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1189,Z7257,Z1189,Z1189⟩,(R u15 Z2414 15),Z3823⟩,⟨⟨(R u4 Z340 4),(R (R Z5672 u38 38) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1470,(R Z7522 u94 94),Z1470,Z1470⟩,(R u117 Z2739 117),(R Z4252 u127 127)⟩,⟨⟨(R Z595 u80 80),(R Z6790 u80 80),(R Z595 u80 80),(R Z595 u80 80)⟩,(R u4 Z1836 4),(R u57 Z3014 57),(R (R (R Z4504 u38 38) u102 102) u124 124)⟩,⟨⟨Z941,Z7009,Z941,Z941⟩,Z2187,Z3500,(R (R (R Z5134 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5444 u38 38) u91 91) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1256,(R Z7333 u94 94),Z1256,Z1256⟩,(R u128 (R u112 Z2492 112) 128),Z3873⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5705 u38 38) u102 102) u124 124) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,Z7654,Z1566,Z1566⟩,(R u53 Z2810 53),(R Z4308 u126 126)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z6901,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,(R u117 Z1917 117),Z3178,Z4570⟩,⟨⟨(R u68 Z1006 68),Z7065,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2221,Z3583,(R (R Z5190 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5522 u38 38) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1328,(R Z7421 u80 80),Z1328,Z1328⟩,Z2634,(R Z3930 u103 103)⟩,⟨⟨(R u78 Z472 78),(R (R Z5833 u120 120) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1692 65),Z7805,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2921 57),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u15 Z722 15),Z6928,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u57 Z2086 57),Z3337,(R Z4640 u124 124)⟩,⟨⟨(R u117 Z1059 117),Z7160,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2258,Z3633,(R (R Z5264 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5331,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,Z7227,Z1151,Z1151⟩,Z2345,Z3735⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5655 u38 38) u102 102) u103 103),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1404,(R Z7459 u80 80),Z1404,Z1404⟩,(R u53 Z2722 53),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z557 4),Z6673,(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1813 u103 103),(R u121 (R u114 Z2980 114) 121),(R (R Z4482 u38 38) u102 102)⟩,⟨⟨(R Z888 u50 50),Z6979,(R Z888 u50 50),(R Z888 u50 50)⟩,Z2149,Z3422,(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5389 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1203 u32 32),Z7262,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2418,Z3829⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5679 u38 38) u102 102) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1496 u94 94),(R Z7568 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u117 Z2745 117),Z4260⟩,⟨⟨(R u15 Z615 15),Z6820,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u68 Z1851 68),Z3072,(R (R (R Z4510 u38 38) u102 102) u127 127)⟩,⟨⟨Z970,Z7019,Z970,Z970⟩,Z2193,Z3531,(R Z5138 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R (R Z5450 u38 38) u91 91) u102 102) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),Z7340,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u114 Z2598 114),Z3877⟩,⟨⟨(R u65 Z421 65),(R (R Z5728 u103 103) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1571,Z7679,Z1571,Z1571⟩,(R u53 Z2820 53),(R (R (R Z4321 u38 38) u91 91) u102 102)⟩,⟨⟨(R u15 Z709 15),Z6906,(R u15 Z709 15),(R u15 Z709 15)⟩,Z1986,Z3183,(R Z4578 u124 124)⟩,⟨⟨(R u68 Z1013 68),(R Z7079 u80 80),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2225,Z3591,(R Z5206 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5528 u38 38) u102 102) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1339 u94 94),(R Z7428 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2648,(R Z3966 u126 126)⟩,⟨⟨(R u78 Z485 78),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7834,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u57 Z2929 57),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u15 Z728 15),(R Z6935 u80 80),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u57 Z2095 57),Z3353,(R Z4700 u124 124)⟩,⟨⟨(R u117 Z1069 117),Z7179,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 Z2269 112),Z3642,(R Z5288 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5339 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z7233,Z1176,Z1176⟩,Z2354,Z3756⟩,⟨⟨Z304,(R (R (R (R Z5662 u38 38) u102 102) u103 103) u127 127),Z304,Z304⟩,⟨(R Z1419 u32 32),(R Z7474 u80 80),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2727 53),(R Z4196 u91 91)⟩,⟨⟨(R u4 Z564 4),Z6728,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1818,(R u57 Z3000 57),(R (R Z4496 u38 38) u102 102)⟩,⟨⟨(R u114 Z899 114),(R Z6992 u94 94),(R u114 Z899 114),(R u114 Z899 114)⟩,Z2159,Z3470,(R (R (R Z5090 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5396 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1216 96),Z7278,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u112 Z2428 112),Z3840⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5685 u38 38) u102 102) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,(R Z7643 u94 94),Z1507,Z1507⟩,(R u53 Z2755 53),(R (R Z4268 u38 38) u102 102)⟩,⟨⟨(R u78 Z634 78),(R Z6839 u94 94),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u68 Z1859 68),(R Z3078 u64 64),(R Z4524 u103 103)⟩,⟨⟨(R u4 Z980 4),Z7031,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2207,Z3547,(R Z5161 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5456 u91 91) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1289,(R Z7402 u80 80),Z1289,Z1289⟩,(R u114 Z2602 114),Z3881⟩,⟨⟨(R u65 Z428 65),(R Z5765 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7724,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,Z2878,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u15 Z713 15),Z6912,(R u15 Z713 15),(R u15 Z713 15)⟩,Z2002,(R Z3235 u64 64),Z4592⟩,⟨⟨(R u53 Z1027 53),Z7107,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2237,Z3598,(R (R Z5223 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5538 u103 103) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1346,(R Z7438 u80 80),Z1346,Z1346⟩,(R Z2662 u113 113),Z4134⟩,⟨⟨(R u15 Z505 15),(R Z6297 u80 80),(R u15 Z505 15),(R u15 Z505 15)⟩,(R u114 Z1746 114),(R u121 Z2937 121),Z4388⟩,⟨⟨(R u1 Z814 1),(R Z6941 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2115 121),Z3372,(R (R Z4716 u120 120) u126 126)⟩,⟨⟨Z1090,(R Z7190 u80 80),Z1090,Z1090⟩,(R u112 Z2281 112),Z3690,(R (R Z5308 u120 120) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17044 ok17044)
