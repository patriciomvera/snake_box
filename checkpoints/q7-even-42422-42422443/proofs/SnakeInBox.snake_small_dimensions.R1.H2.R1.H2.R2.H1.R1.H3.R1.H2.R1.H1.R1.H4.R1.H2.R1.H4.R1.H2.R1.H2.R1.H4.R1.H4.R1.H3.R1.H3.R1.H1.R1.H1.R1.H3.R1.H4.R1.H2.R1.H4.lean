import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s24116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1080981565829988380) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1022407285701640218) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501005) (lf 120957285662756) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 1144001175697211422) (lf 1812045835) (lf 1812045835)) (node (lf 3959775243) (lf 6862972516317008347180) (lf 3959775243) (lf 3959775243)) (node (lf 8117504253868195217548) (lf 16846028880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987)) (node (node (lf 1204243) (lf 963882476215304197) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 963872580610506806) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 6493974567954688507918) (lf 48934106488855) (lf 48934106488855)) (lf 3383707)) (node (node (lf 18143888236565) (lf 1035922479140667420) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389091357) (lf 9298185947122674466894) (lf 8389091357) (lf 8389091357)) (node (lf 1044961022799544484) (lf 91269531746326) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440973))) (node (node (node (lf 1335431) (lf 98959536390149) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 6862963501421172195358) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1022418281220735008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 101166881374256) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 1135001673158066220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 8486421102795223040044) (lf 3020201997) (lf 3020201997)) (node (lf 14027448463) (lf 7010429357724455305228) (lf 14027448463) (lf 14027448463)) (lf 2023543)) (node (node (lf 10182836929063844724740) (lf 1135024762163740677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 1080989262411497526) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374922) (lf 8117450176030667472910) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326223)) (node (node (lf 1946329101) (lf 98959670804508) (lf 1946329101) (lf 1946329101)) (node (lf 8523341883) (lf 9298240002412830916708) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 7231844337501482516506) (lf 62129454243881) (lf 62129454243881)) (lf 3539287))) (node (node (node (lf 122887) (lf 8926216220) (lf 122887) (lf 122887)) (node (lf 127005338443943) (lf 810734800385507358) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 1022431475763118118) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 8117459209618201296958) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 963869285229969460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 837765194242801710) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 87970325725196) (lf 132505178595533) (lf 132505178595533)) (lf 16510681272)) (node (node (lf 963857191877664902) (lf 1135033558256893957) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 8855401027962940342330) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761439) (lf 7010483405318030360596) (lf 1761439) (lf 1761439)) (lf 3522847)) (node (node (lf 10551816850933027127310) (lf 125351036895260) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 105015911243935) (lf 1022431474018287628) (lf 105015911243935) (lf 105015911243935)) (node (lf 8855486620552901755048) (lf 8560027928508030550048) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457381))) (node (node (node (lf 1253511) (lf 783713205641134110) (lf 1253511) (lf 1253511)) (node (lf 7046832169) (lf 7896125284738862252062) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1130524465500487742) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 990906273405534288) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 131948911968261) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 9298185929530488422446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 120955675049996) (lf 6107586627) (lf 6107586627)) (lf 139105000063196)) (node (node (lf 12416458905) (lf 963857187447488540) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 9298086866831360507980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892579) (lf 6493947550754970746902) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 12819095707) (lf 112156226453532) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 16845488142) (lf 4765294659) (lf 4765294659)) (node (lf 1958091) (lf 891800693055733792) (lf 1958091) (lf 1958091)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 126450683035676) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1022425977399590938) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 8560081975002093977638) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885902347) (lf 810742499852582956) (lf 2885902347) (lf 2885902347)) (node (lf 11611234443) (lf 6862999537914772619308) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 2056280) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023635)) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1144016568389681206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134471) (lf 8117288046444081840142) (lf 14430134471) (lf 14430134471)) (lf 3260681)) (node (node (lf 15944730714125) (lf 810743593928343580) (lf 15944730714125) (lf 15944730714125)) (node (lf 368669) (lf 1135024762163773526) (lf 368669) (lf 368669)) (node (lf 108203214782563847118798918) (lf 7674701301061115166742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440975))) (node (node (node (lf 1335443) (lf 102258473926661) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 6862972508620426952734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1022438072430329888) (lf 7047028807) (lf 7047028807)) (node (lf 8523735119) (lf 7674728336952530599984) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552835723) (lf 927837185984806917) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 1135001672419590188) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714383) (lf 5903633720499123699724) (lf 16040714383) (lf 16040714383)) (lf 7986798679)) (node (node (lf 12147957909) (lf 125351037190149) (lf 12147957909) (lf 12147957909)) (node (lf 3825639461) (lf 1144046255204073526) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388194831515674) (lf 9530179598) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277077)) (node (node (lf 1302559) (lf 963869282075574300) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404901) (lf 8117360110635189665818) (lf 132506789404901) (lf 132506789404901)) (lf 3277145))) (node (node (node (lf 1171591) (lf 126450682527749) (lf 1171591) (lf 1171591)) (node (lf 1035920284480454790) (lf 918821190502891550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 16845684774) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 12751405118) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198828687) (lf 1135006070465789957) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 7600977388355065577518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 8117360102938608271372) (lf 14027448465) (lf 14027448465)) (lf 1040507)) (node (node (lf 2214797335) (lf 1135039056419192944) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 1135009369000984634) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430101663) (lf 87970862596116) (lf 14430101663) (lf 14430101663)) (lf 3277089)) (node (node (lf 88521357615247) (lf 139646432886812) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844126878) (lf 15234859020) (lf 105015844126878) (lf 105015844126878)) (node (lf 909355) (lf 7674638256163890004000) (lf 909355) (lf 909355)) (lf 3457383))) (node (node (node (lf 1253509) (lf 837756401035460638) (lf 1253509) (lf 1253509)) (node (lf 12416524455) (lf 8855364983772758523934) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 15235317828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1085498367919390896) (lf 14764703832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 138546787041285) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1135006070465806388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728659) (lf 6493929531958414721038) (lf 1728659) (lf 1728659)) (lf 1720444884832141374)) (node (node (lf 50031738724379) (lf 1080950779503951900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 9298122895628379537484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 8117261029244364079126) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 12819095695) (lf 1135019264605519900) (lf 12819095695) (lf 12819095695)) (node (lf 14161600707) (lf 16845537300) (lf 14161600707) (lf 14161600707)) (node (lf 2056395) (lf 114359947362336) (lf 2056395) (lf 2056395)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 138547525812229) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1135032458745249820) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1022438072027676698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 104464745218086) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 918828890909671468) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 1080958476085542956) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 5534662810227242549260) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056371)) (node (node (lf 10403111059) (lf 1026933973798649934) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1135019264605519926) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 8117315068041846112270) (lf 14430036119) (lf 14430036119)) (lf 3195149)) (node (node (lf 51129237069837) (lf 927837185984806940) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389042221) (lf 9298239994716249522262) (lf 8389042221) (lf 8389042221)) (node (lf 135805189808295) (lf 108861718052886) (lf 135805189808295) (lf 135805189808295)) (lf 3211601))) (node (node (node (lf 106501) (lf 112155286536197) (lf 106501) (lf 106501)) (node (lf 8412526040113757855876) (lf 783713202621235230) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 1022408385884373028) (lf 5973352521) (lf 5973352521)) (node (lf 17114734831) (lf 8117504237917893689392) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046280383705464964) (lf 1026916381478387758) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 9297969756748374245422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523155985) (lf 7010456379322219577356) (lf 44535523155985) (lf 44535523155985)) (lf 2023655)) (node (node (lf 47830836387863) (lf 138547391594586) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740197) (lf 7896134307331279798330) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605853) (lf 6493929535256949604372) (lf 68725718605853) (lf 68725718605853)) (lf 3227927)) (node (node (lf 18144022421519) (lf 1080962874132037660) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576148511) (lf 1022401787203895308) (lf 34638576148511) (lf 34638576148511)) (node (lf 132506789404873) (lf 107762474844186) (lf 132506789404873) (lf 132506789404873)) (lf 3440987))) (node (node (node (lf 335877) (lf 131950455947292) (lf 335877) (lf 335877)) (node (lf 2751782949) (lf 7600896314765679738910) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 11811971120) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488242360368) (lf 8117504248913009967172) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7600842271574581174406) (lf 102263507337270) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 9298077843139431333934) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 104463000387596) (lf 16174948557) (lf 16174948557)) (lf 2089211)) (node (node (lf 5972893717) (lf 1144052852877934716) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 8855473085556978401338) (lf 3825655849) (lf 3825655849)) (node (lf 1810641) (lf 107762072190996) (lf 1810641) (lf 1810641)) (lf 3260709)) (node (node (lf 10805829783) (lf 102260621656092) (lf 10805829783) (lf 10805829783)) (node (lf 139650795946142) (lf 1022405085873045518) (lf 139650795946142) (lf 139650795946142)) (node (lf 109412288176133264657432618) (lf 7674701306558673305632) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391851))) (node (node (node (lf 1384593) (lf 963857190736281630) (lf 1384593) (lf 1384593)) (node (lf 15637749925) (lf 1080950779504443422) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1022438074980466758) (lf 121509793849485) (lf 121509793849485)) (lf 1007733)) (node (node (lf 14026940559) (lf 963872580610506759) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 9298086853637220974644) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787605) (lf 8117243010447808053262) (lf 14832787605) (lf 14832787605)) (lf 17114718399)) (node (node (lf 85231410240267290920763402) (lf 810742494416699420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483381) (lf 9298239989218691383372) (lf 483381) (lf 483381)) (node (lf 107598678058756990325784612) (lf 7231844335302459260950) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522881)) (node (node (lf 2214846489) (lf 1026933971449659420) (lf 2214846489) (lf 2214846489)) (node (lf 11953832472922519257092) (lf 1022425977131155478) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 94560953008135) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1135039055815114780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 16845586458) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007367613317292) (lf 108862791794726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476885643) (lf 1035922479140667397) (lf 11476885643) (lf 11476885643)) (node (lf 3020251149) (lf 9297996777246626889772) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 78074720927756) (lf 14027448523) (lf 14027448523)) (lf 1126035161941164210)) (node (node (lf 14161240211) (lf 1144027563506122757) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 1080981565829988406) (lf 3691405331) (lf 3691405331)) (node (lf 1549287205854838808) (lf 96766553096206) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3162383)) (node (node (lf 51129505521685) (lf 1035923578652311580) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 1135033558256894042) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 120956346138646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215))) (node (node (node (lf 1155205) (lf 113258757996572) (lf 1155205) (lf 1155205)) (node (lf 56628540137507) (lf 9371729702649489375262) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 1022413883576811558) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 120958090969136) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789811215) (lf 1135002772669693998) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349415) (lf 1135002771930923054) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396576851988690042896) (lf 7010483400919983849484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577798329)) (node (node (lf 84023517546408279848181766) (lf 1135032458745249797) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101167217918100) (lf 9298086856935755857978) (lf 101167217918100) (lf 101167217918100)) (node (lf 16980353229) (lf 7010456383720266088468) (lf 16980353229) (lf 16980353229)) (lf 3277083)) (node (node (lf 34636696870935) (lf 112155286749212) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638307647519) (lf 1022413881831981068) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241481) (lf 10335485978) (lf 15638241481) (lf 15638241481)) (lf 3318163))) (node (node (node (lf 598033) (lf 139646903238684) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 8486340030305348829214) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 1022425979412856888) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507191877809) (lf 114362497499206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 8926216246) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 8855401021365870575662) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948497) (lf 108861046964236) (lf 16174948497) (lf 16174948497)) (lf 139105000063196)) (node (node (lf 10805780631) (lf 86865042718748) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 14765654176) (lf 9932832788) (lf 14765654176) (lf 14765654176)) (lf 3440943)) (node (node (lf 105014032031895) (lf 1135009369000722460) (lf 105014032031895) (lf 105014032031895)) (node (lf 401441) (lf 1022431474152505358) (lf 401441) (lf 401441)) (node (lf 1941707) (lf 7674728328156437577760) (lf 1941707) (lf 1941707)) (lf 3285391))) (node (node (node (lf 1646761) (lf 1035914784774340638) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 8855473070163815612446) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 124808529117264) (lf 130306155323533) (lf 130306155323533)) (lf 974947)) (node (node (lf 11879587985) (lf 1080966174076698682) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 9298194940028278063156) (lf 97318524526761) (lf 97318524526761)) (node (lf 14765670548) (lf 7010456380421731205134) (lf 14765670548) (lf 14765670548)) (lf 3260675)) (node (node (lf 86871821664394) (lf 927836086473162780) (lf 86871821664394) (lf 86871821664394)) (node (lf 3959857181) (lf 9298122896727891165262) (lf 3959857181) (lf 3959857181)) (node (lf 128108474179749) (lf 8117288050842128351254) (lf 128108474179749) (lf 128108474179749)) (lf 3260741)) (node (node (lf 10805829777) (lf 1144027563506122780) (lf 10805829777) (lf 10805829777)) (node (lf 13758931139) (lf 1044959918186889238) (lf 13758931139) (lf 13758931139)) (node (lf 7584194605) (lf 96768029491236) (lf 7584194605) (lf 7584194605)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1135024762163740700) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 1022408385213284378) (lf 15369576645) (lf 15369576645)) (node (lf 7315497005) (lf 7305703377987562766374) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033271307) (lf 1144001175831429150) (lf 5033271307) (lf 5033271307)) (node (lf 11745468587) (lf 7527055302971760164908) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 124809334456408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 1026932871938015237) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 102260621656118) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419557713788998) (lf 7010483402019495477262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178761)) (node (node (lf 18143888236557) (lf 1080958476085461020) (lf 18143888236557) (lf 18143888236557)) (node (lf 434221) (lf 9298194954321929224270) (lf 434221) (lf 434221)) (node (lf 1062975421309026468) (lf 7010555464011580047382) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457357))) (node (node (node (lf 1204363) (lf 98964972404764) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 7527046288075924013086) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7231979457584931782704) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 810743599364210734) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 9298086849239174463532) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (lf 8523800679)) (node (node (lf 10182836931263069331460) (lf 1135024762768031830) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550824083) (lf 1135032458745249846) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 108861181181966) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178773)) (node (node (lf 51129237020685) (lf 837768490630152220) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 9372081021903331885156) (lf 4228309039) (lf 4228309039)) (node (lf 62129454227529) (lf 7674566195271317061658) (lf 62129454227529) (lf 62129454227529)) (lf 3178841))) (node (node (node (lf 188423) (lf 9060433948) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 8855247890182446678046) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 1022438072832983078) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 108864402407486) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81605370723245044590043142) (lf 1026919680013271092) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 8855274920576303972398) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448521) (lf 90169349013516) (lf 14027448521) (lf 14027448521)) (lf 1900728)) (node (node (lf 963857191810515078) (lf 1135033558861054054) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 9298122885732774887482) (lf 34638307581975) (lf 34638307581975)) (node (lf 2089167) (lf 7305631310497920057364) (lf 2089167) (lf 2089167)) (lf 3178785)) (node (node (lf 10551816850933027094542) (lf 126450682740764) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 140200551866543) (lf 124803965714444) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 8560036935707285307424) (lf 909421) (lf 909421)) (lf 3359079))) (node (node (node (lf 1384583) (lf 810734803271188510) (lf 1384583) (lf 1384583)) (node (lf 7046897705) (lf 918821191442595870) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 15235268670) (lf 51132727140365) (lf 51132727140365)) (node (lf 1085498367919587536) (lf 13959364688) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 131950321729590) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 9298194936729743179822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 81373390077966) (lf 6107586579) (lf 6107586579)) (lf 2089087)) (node (node (lf 1269787) (lf 86867458637852) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9371873843126332932172) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 7010456384819777716246) (lf 1859779) (lf 1859779)) (lf 3522871)) (node (node (lf 105014031999119) (lf 1026932871938015260) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 8117459193125526880288) (lf 1958059) (lf 1958059)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 131948912263196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1022431474957811738) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 96768163708966) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 94566925910060) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 8855247897879028072492) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1044959922884509788) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 10403094675) (lf 1144026463994478597) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 112156226453558) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 87970459942926) (lf 14430134423) (lf 14430134423)) (lf 3293449)) (node (node (lf 1946378261) (lf 95661135872028) (lf 1946378261) (lf 1946378261)) (node (lf 1024045) (lf 9298185951520720978006) (lf 1024045) (lf 1024045)) (node (lf 108203214782563847118798886) (lf 8117423158830949711894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457359))) (node (node (node (lf 1597587) (lf 102263507337244) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 7527055295275178770462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1044959918857977888) (lf 5436416069) (lf 5436416069)) (node (lf 8523735087) (lf 8117450194722365145136) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 963865986695086126) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 9298185928430976794668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781587041621250719886) (lf 8117243009348296425484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798647)) (node (node (lf 810731505810817156) (lf 125353251864666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639445) (lf 1144052852273938486) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 120955809267726) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 18144022454295) (lf 98962086723612) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 1022395190134030348) (lf 8523341871) (lf 8523341871)) (node (lf 15638257893) (lf 96767358402586) (lf 15638257893) (lf 15638257893)) (lf 3342681))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 927828389891850270) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107521091) (lf 1022425978875985968) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992464) (lf 120959030493246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6420178585566483398790) (lf 1135006071070359604) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 7896125293534955274286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 96766418878476) (lf 132505178595473) (lf 132505178595473)) (lf 1007707)) (node (node (lf 3825410071) (lf 1135039056553410672) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 1144016568389943354) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114521759) (lf 96766955749396) (lf 17114521759) (lf 17114521759)) (lf 3178789)) (node (node (lf 105014166282395) (lf 918836583665713180) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044462) (lf 16845471756) (lf 139650796044462) (lf 139650796044462)) (node (lf 811083) (lf 8117360113933724549152) (lf 811083) (lf 811083)) (lf 3506535))) (node (node (node (lf 1384581) (lf 837756401169678366) (lf 1384581) (lf 1384581)) (node (lf 15637749927) (lf 9298086841542593069086) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 16845930564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1085498367650955440) (lf 127558113624156) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9731956877) (lf 138547391594550) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 8412553066105004310580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 7010438366023221690382) (lf 14430134467) (lf 14430134467)) (lf 1720444884832075838)) (node (node (lf 50029859659795) (lf 1134993975837704220) (lf 50029859659795) (lf 50029859659795)) (node (lf 1126004372998013082) (lf 9371909871923351961676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076773038304280644) (lf 84672461881366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 1144026463994478620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 1022401787874983958) (lf 14161633475) (lf 14161633475)) (node (lf 2056363) (lf 990879885126467616) (lf 2056363) (lf 2056363)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870478536732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1144039658134208540) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1130524463084568602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 8117450189224807006246) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 963864887183458348) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 1135001672419295276) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 5682236762817187397644) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1859795)) (node (node (lf 12013723795) (lf 1135020364117164037) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1080977167783411766) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 91268994875406) (lf 16577650839) (lf 16577650839)) (lf 3244301)) (node (node (lf 6241361947) (lf 963865983540641820) (lf 6241361947) (lf 6241361947)) (node (lf 8389042205) (lf 9372081014206750490710) (lf 8389042205) (lf 8389042205)) (node (lf 9076870068535266394310) (lf 8117504223624242528278) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369))) (node (node (node (lf 172037) (lf 112159112134684) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 8486285987109820284958) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022431475628900388) (lf 7047094345) (lf 7047094345)) (node (lf 16175194319) (lf 114361021104176) (lf 16175194319) (lf 16175194319))) (node (node (lf 918828891447050372) (lf 1080959577006932014) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 837765192095285294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 8117261023746805940236) (lf 62127843434569) (lf 62127843434569)) (lf 2023639)) (node (node (lf 47832447049751) (lf 138547525812314) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 927843783860142138) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718491165) (lf 675621313871790100) (lf 68725718491165) (lf 68725718491165)) (lf 3277079)) (node (node (lf 34636831121431) (lf 1135006070465789980) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705591) (lf 1022405085738827788) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257865) (lf 8117459189826991996954) (lf 15638257865) (lf 15638257865)) (lf 3473755))) (node (node (node (lf 598021) (lf 138546786828293) (lf 598021) (lf 598021)) (node (lf 3288670247) (lf 7896044219945569435678) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 15235153968) (lf 13758980235) (lf 13758980235)) (node (lf 13577312604388730732592) (lf 114362363281476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600842271574514024582) (lf 112155286749189) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 927837186790375470) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 8117450174931155845132) (lf 14027432081) (lf 14027432081)) (lf 2056379)) (node (node (lf 5972959257) (lf 774706000279355420) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 9298194943326812946490) (lf 12416622761) (lf 12416622761)) (node (lf 1810593) (lf 8117459186528457113620) (lf 1810593) (lf 1810593)) (lf 3326245)) (node (node (lf 10805829775) (lf 1026922976333217820) (lf 10805829775) (lf 10805829775)) (node (lf 516129) (lf 1022407284896333838) (lf 516129) (lf 516129)) (node (lf 1958125) (lf 855771896036704288) (lf 1958125) (lf 1958125)) (lf 3457387))) (node (node (node (lf 1646737) (lf 86870479028254) (lf 1646737) (lf 1646737)) (node (lf 12416589993) (lf 1134993975838195742) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 1044959921408114758) (lf 121510062301381) (lf 121510062301381)) (lf 958563)) (node (node (lf 10805715085) (lf 1026922978548154426) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 9298122882434240004148) (lf 7583703087) (lf 7583703087)) (node (lf 14161584277) (lf 82472901722126) (lf 14161584277) (lf 14161584277)) (lf 1148555360443678910)) (node (node (lf 102815008776339) (lf 94561624227868) (lf 102815008776339) (lf 102815008776339)) (node (lf 483373) (lf 9372026965513663807564) (lf 483373) (lf 483373)) (node (lf 107598678076771388835266596) (lf 7305631311597431685142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 2214846481) (lf 1035941170838618140) (lf 2214846481) (lf 2214846481)) (node (lf 11953940559313576148996) (lf 1022431474689376278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194661) (lf 8117315080136474017828) (lf 7584194661) (lf 7584194661)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 94567060045852) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 1144046255204073500) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 1022407286104293408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 990883183661350950) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 1080958477495304236) (lf 13624369291) (lf 13624369291)) (node (lf 3288703013) (lf 7600977387255553949740) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 5682263784414951669772) (lf 14027448519) (lf 14027448519)) (lf 8389566565)) (node (node (lf 1220629) (lf 117656670388310) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1135024762163740726) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 101164599672846) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211535)) (node (node (lf 2214830093) (lf 1080959575597105180) (lf 2214830093) (lf 2214830093)) (node (lf 4228341815) (lf 1135039055815114842) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 1220741) (lf 117653515763717) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 7527082316872943042590) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1022418281623388198) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 127555160834096) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 98964972421172) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349391) (lf 1144009971319881774) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716465226540187664) (lf 7305631306099873546252) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2015464)) (node (node (lf 711652314142883974) (lf 1135032459349426276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517749035156) (lf 963872580879171642) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980353229) (lf 8117261028144852451348) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 34636696870927) (lf 113254932594716) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672815) (lf 1022418279878557708) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241449) (lf 120956614574106) (lf 15638241449) (lf 15638241449)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456412) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 8855274911780210950174) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 16845832248) (lf 1679437) (lf 1679437)) (node (lf 132507057856721) (lf 13288276038) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 125351036895237) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 9298122879135705120814) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 114358605185036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980590828)) (node (node (lf 12416393367) (lf 837756396002066460) (lf 12416393367) (lf 12416393367)) (node (lf 4228341787) (lf 9372080998813587701818) (lf 4228341787) (lf 4228341787)) (node (lf 827491) (lf 120956211920916) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 10671579287) (lf 1144016568389681180) (lf 10671579287) (lf 10671579287)) (node (lf 3825606689) (lf 124804099932174) (lf 3825606689) (lf 3825606689)) (node (lf 1941675) (lf 882793493800976416) (lf 1941675) (lf 1941675)) (lf 3375473))) (node (node (node (lf 7379454317793767374980) (lf 1080950781048127518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 9298194927933650157598) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1044959922079203408) (lf 121509793800333) (lf 121509793800333)) (lf 974931)) (node (node (lf 14027071633) (lf 1135009369605242938) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526737) (lf 9298239976024551850036) (lf 97318524526737) (lf 97318524526737)) (node (lf 14094467220) (lf 7231817309306648477710) (lf 14094467220) (lf 14094467220)) (lf 3416479)) (node (node (lf 102265185853586) (lf 963864884028997660) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389091381) (lf 1035941170838716494) (lf 8389091381) (lf 8389091381)) (node (lf 130307497435301) (lf 87970996813846) (lf 130307497435301) (lf 130307497435301)) (lf 3342661)) (node (node (lf 88521290481808) (lf 117653784674332) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311491) (lf 15234940950) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501029) (lf 104464611000356) (lf 8389501029) (lf 8389501029)) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1144031961552699420) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 1022413882771505178) (lf 15369609413) (lf 15369609413)) (node (lf 16175177957) (lf 792724799788285990) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812062219) (lf 783720902088310828) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 7600842279266732589100) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 127558583386200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056439)) (node (node (lf 1812111379) (lf 1026932874152804428) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1080966172666970166) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788950) (lf 7231844330904412749838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211529)) (node (node (lf 2214830107) (lf 1135001672419213340) (lf 2214830107) (lf 2214830107)) (node (lf 434205) (lf 9298239990318203011150) (lf 434205) (lf 434205)) (node (lf 1892455) (lf 96767089967126) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 1335435) (lf 98965106622492) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 9297933719155262193694) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 1022431475360464928) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 8117423173124600873008) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 95666437537838) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9298122878036193493036) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197967) (lf 8117234002149041668108) (lf 13893197967) (lf 13893197967)) (lf 8523800663)) (node (node (lf 99516071190675) (lf 1135024762902249558) (lf 99516071190675) (lf 99516071190675)) (node (lf 837768498751226002) (lf 1080990361923141686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696388745191309338) (lf 114358739402766) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195157)) (node (node (lf 6241361941) (lf 918833285130780700) (lf 6241361941) (lf 6241361941)) (node (lf 4228309023) (lf 9298240003512342544486) (lf 4228309023) (lf 4228309023)) (node (lf 62129454227497) (lf 8117288053041151606810) (lf 62129454227497) (lf 62129454227497)) (lf 3211609))) (node (node (node (lf 319495) (lf 125351036682245) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 9297969747952281223198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302231115) (lf 1044959919260631078) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 8117504245614475083838) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 1035926879268028468) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 9297996778346138517550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595529) (lf 7231916387398939181068) (lf 132505178595529) (lf 132505178595529)) (lf 2056315)) (node (node (lf 1253401) (lf 1135033558995271782) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371909862027747311674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1695903) (lf 720657310145576980) (lf 1695903) (lf 1695903)) (lf 3211553)) (node (node (lf 10551816850382935736334) (lf 131948911968284) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140200551866527) (lf 1022438071088152588) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 91270202834976) (lf 893003) (lf 893003)) (lf 3408231))) (node (node (node (lf 1646727) (lf 810734803405406238) (lf 1646727) (lf 1646727)) (node (lf 11342766245) (lf 8486421095098641645598) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 16845881406) (lf 51132458639373) (lf 51132458639373)) (node (lf 1085498367919587504) (lf 120960238452816) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 131948911968263) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 9298239972726016966702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 5682272792713718054926) (lf 1761491) (lf 1761491)) (lf 1720444884832141422)) (node (node (lf 32437673631771) (lf 1026907583170199580) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 8486466156383682871372) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 7231817313704694988822) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 10671546511) (lf 1035940071326973980) (lf 10671546511) (lf 10671546511)) (node (lf 13624713411) (lf 1022405086275698708) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 108862389141536) (lf 1859787) (lf 1859787)) (lf 3506545)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 138546787336220) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 1130517866014703642) (lf 47834057990211) (lf 47834057990211)) (node (lf 16980484325) (lf 101166210285606) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 9297969755648862617644) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139599) (lf 15235514460) (lf 44535523139599) (lf 44535523139599)) (lf 2056419)) (node (node (lf 12013707411) (lf 963883579015348302) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1035940071326974006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 51129237069845) (lf 837765192095219740) (lf 51129237069845) (lf 51129237069845)) (node (lf 1024029) (lf 8855473100950141190230) (lf 1024029) (lf 1024029)) (node (lf 108203214782563297027211302) (lf 104463671476246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490127))) (node (node (node (lf 1597603) (lf 102258473926663) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 7600842271570151194654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 15235022880) (lf 5973286981) (lf 5973286981)) (node (lf 7449731119) (lf 107763951239216) (lf 7449731119) (lf 7449731119))) (node (node (lf 774698310208405636) (lf 963865986829303854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693907620) (lf 9298239971626505338924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 82472767504396) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 1237015) (lf 131950321729626) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 8486421110491804434490) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605901) (lf 127552879132686) (lf 68725718605901) (lf 68725718605901)) (lf 3162391)) (node (node (lf 18144022454287) (lf 1026919677798285340) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 1022398488668962828) (lf 8523341855) (lf 8523341855)) (node (lf 128108608659625) (lf 7674701303260138422298) (lf 128108608659625) (lf 128108608659625)) (lf 3359067))) (node (node (node (lf 1368199) (lf 131948911755269) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1080950779504148510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107521035) (lf 1022431476434206768) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992432) (lf 127556100358206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600770206283894702214) (lf 1135006071204577332) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510375) (lf 918829987535618094) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 101164465455116) (lf 14027432137) (lf 14027432137)) (lf 1007675)) (node (node (lf 5972893719) (lf 1144052852273938437) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 8486529196882861523002) (lf 1515577) (lf 1515577)) (node (lf 17114456223) (lf 855765298966937620) (lf 17114456223) (lf 17114456223)) (lf 3195173)) (node (node (lf 10805829787) (lf 927843783054671900) (lf 10805829787) (lf 10805829787)) (node (lf 139650796044446) (lf 1022399588314824718) (lf 139650796044446) (lf 139650796044446)) (node (lf 811051) (lf 96767761055776) (lf 811051) (lf 811051)) (lf 3309929))) (node (node (node (lf 1646725) (lf 918821194462494750) (lf 1646725) (lf 1646725)) (node (lf 11879653541) (lf 8855401012569777553438) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1022431477910601798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1085497268139327664)) (node (node (lf 10805715087) (lf 138547525812278) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 8486340042399976734772) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 7231799294908138962958) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086)) (node (node (lf 50029859659787) (lf 1144001175226662940) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126002723126591642) (lf 1135019264605634636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076773038304280612) (lf 6493974572352735019030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244349)) (node (node (lf 1318945) (lf 963883575726948380) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1022405086409916438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 10738139168) (lf 1663147) (lf 1663147)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 94560953008133) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1080990361923141660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1044959918455324698) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 107763280150566) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 94566926204972) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758518798) (lf 5903597691702104670220) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1859763)) (node (node (lf 14161207443) (lf 1135020364721520718) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1135020364117164086) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 7010555459613533536270) (lf 135804116066455) (lf 135804116066455)) (lf 3260685)) (node (node (lf 18143888187405) (lf 95663551791132) (lf 18143888187405) (lf 18143888187405)) (node (lf 8388976669) (lf 1135032458745249882) (lf 8388976669) (lf 8388976669)) (node (lf 9076870068535266394278) (lf 114359276273686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260753))) (node (node (node (lf 303109) (lf 112159246352412) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 8855220868584682405918) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 124805576327204) (lf 7047159881) (lf 7047159881)) (node (lf 16175194287) (lf 1044931877553242160) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891648401540) (lf 1135002771930857477) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 95663551856686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434513) (lf 84671790792716) (lf 62127843434513) (lf 62127843434513)) (lf 17114783975)) (node (node (lf 84022336846697872777953286) (lf 1035953267547095140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 8486430117691059191866) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810637) (lf 8117243013746342936596) (lf 1810637) (lf 1810637)) (lf 3326231)) (node (node (lf 34636831121423) (lf 1144013269854748700) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576082975) (lf 1022407284762116108) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257833) (lf 114359544709146) (lf 15638257833) (lf 15638257833)) (lf 3490139))) (node (node (node (lf 204817) (lf 138547525812252) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 837756398149779486) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 11812167728) (lf 13893198019) (lf 13893198019)) (node (lf 132507192074449) (lf 13154058308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 112159112134710) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 8486430111093989425198) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 107761535320076) (lf 132505178579089) (lf 132505178579089)) (lf 2072701)) (node (node (lf 5973155865) (lf 783713199668314140) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 9371981919621785370682) (lf 12416622745) (lf 12416622745)) (node (lf 1712289) (lf 114359142055956) (lf 1712289) (lf 1712289)) (lf 3162407)) (node (node (lf 12819112095) (lf 1035930175722176540) (lf 12819112095) (lf 12819112095)) (node (lf 466993) (lf 1022408384407977998) (lf 466993) (lf 466993)) (node (lf 1941731) (lf 8117423164328507850784) (lf 1941731) (lf 1941731)) (lf 3506539))) (node (node (node (lf 1384601) (lf 1026907583170199557) (lf 1384601) (lf 1384601)) (node (lf 15637815465) (lf 1144001175227154462) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 15235334214) (lf 114912724033677) (lf 114912724033677)) (lf 958547)) (node (node (lf 11879456909) (lf 1026922978682372154) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 1135006070466101300) (lf 7583703085) (lf 7583703085)) (node (lf 14832672917) (lf 5903651735997144842254) (lf 14832672917) (lf 14832672917)) (lf 3162371)) (node (node (lf 102815008776331) (lf 837764092583575580) (lf 102815008776331) (lf 102815008776331)) (node (lf 483357) (lf 9372081008709192351820) (lf 483357) (lf 483357)) (node (lf 130307766132933) (lf 7674566193072293806102) (lf 130307766132933) (lf 130307766132933)) (lf 3195205)) (node (node (lf 10625473221738958618640) (lf 1080977167783411740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953940561512800755716) (lf 124804636803094) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389533805) (lf 91270471270436) (lf 8389533805) (lf 8389533805)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 95666437472284) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 1144052852273938460) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 1022408385615937568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751535) (lf 1044926379995103270) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 1135001672419213317) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 7896125292435443646508) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 5903624713299868942348) (lf 114912858267791) (lf 114912858267791)) (lf 8389566517)) (node (node (lf 83417800140907063963435012) (lf 1026938369496236037) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 131948912263222) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205854838808) (lf 8117423154432903200782) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3244303)) (node (node (lf 51129505521677) (lf 1135002771930857500) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 1144052852273938522) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 6493974574551758274586) (lf 62129454243941) (lf 62129454243941)) (lf 3473751))) (node (node (node (lf 1351813) (lf 117656804573212) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 7600869293167915466782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1130507971215212582) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 104465953177656) (lf 17114718415) (lf 17114718415))) (node (node (lf 81604190059559036492267526) (lf 837768495797583924) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 7600896323561772761134) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226405969936) (lf 7674566187574735667212) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16510681272)) (node (node (lf 7895918115861830975622) (lf 1135032459483644004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 8412679170193105797178) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761487) (lf 84672327663636) (lf 1761487) (lf 1761487)) (lf 3408159)) (node (node (lf 34636696838159) (lf 117653515976732) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672799) (lf 1022421578413490188) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175145161) (lf 127553684439066) (lf 16175145161) (lf 16175145161)) (lf 3375461))) (node (node (node (lf 1106053) (lf 774706006386376734) (lf 1106053) (lf 1106053)) (node (lf 7046766629) (lf 9297996769550045495326) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 1022425979815510078) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057856689) (lf 120959567364166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957263) (lf 125353251864630) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 1080959575597465646) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 990868890010189836) (lf 1728595) (lf 1728595)) (lf 16980590812)) (node (node (lf 10805780629) (lf 918821190502694940) (lf 10805780629) (lf 10805780629)) (node (lf 3959840795) (lf 927853679464792140) (lf 3959840795) (lf 3959840795)) (node (lf 843875) (lf 127553281785876) (lf 843875) (lf 843875)) (lf 3522863)) (node (node (lf 105014032031887) (lf 927853678659469340) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969377509408) (lf 1044959917650018318) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1958115) (lf 107762877497376) (lf 1958115) (lf 1958115)) (lf 3408241))) (node (node (node (lf 1138699) (lf 1134993975837704197) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 9298239963929923944478) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 13959454800) (lf 130306960629901) (lf 130306960629901)) (lf 974899)) (node (node (lf 14027202705) (lf 1135009369739460666) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 9372080995515052818484) (lf 132503030849709) (lf 132503030849709)) (node (lf 14765555860) (lf 7674539167076483022862) (lf 14765555860) (lf 14765555860)) (lf 3514795)) (node (node (lf 102265185853578) (lf 94564040146972) (lf 102265185853578) (lf 102265185853578)) (node (lf 3959791645) (lf 1080977167783510094) (lf 3959791645) (lf 3959791645)) (node (lf 1062977070778040516) (lf 7010510428015306260502) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342663)) (node (node (lf 2617548835) (lf 1026938369496236060) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 16845553686) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 107763145932836) (lf 7315693645) (lf 7315693645)) (lf 3473789))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 125351037190172) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1022418280818081818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980517101) (lf 8117360117232259432486) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885804043) (lf 783720902222528556) (lf 2885804043) (lf 2885804043)) (node (lf 12550774955) (lf 9297942734051098345516) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 1859672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023651)) (node (node (lf 1812127763) (lf 1135019264605519877) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1135009369000722486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419007622332438) (lf 7674566188674247294990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227913)) (node (node (lf 51129505521691) (lf 1144008871808172060) (lf 51129505521691) (lf 51129505521691)) (node (lf 1024053) (lf 1080981565830021206) (lf 1024053) (lf 1024053)) (node (lf 57731273252903) (lf 101165136543766) (lf 57731273252903) (lf 57731273252903)) (lf 3408207))) (node (node (node (lf 1597579) (lf 9060139036) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 783713200205316126) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 124805307891744) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 104465416306736) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098436) (lf 837765197128482862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 1080958476085837868) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 81373255860236) (lf 13893165199) (lf 13893165199)) (lf 8523800631)) (node (node (lf 12147925139) (lf 1144031961552699397) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1135039055815114806) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 990869989521817614) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227925)) (node (node (lf 6241361933) (lf 927840484519739420) (lf 6241361933) (lf 6241361933)) (node (lf 8523341879) (lf 9372081023002843512934) (lf 8523341879) (lf 8523341879)) (node (lf 13282128667113555558440) (lf 87971265249306) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227993))) (node (node (node (lf 581639) (lf 125353386082332) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 837756396002263070) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 15235072038) (lf 6107537483) (lf 6107537483)) (node (lf 62129722695761) (lf 114361960628286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113811198697611) (lf 1080962875541815348) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169870) (lf 9371783754641110941742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948559) (lf 7674638245168773726220) (lf 16174948559) (lf 16174948559)) (lf 1024123)) (node (node (lf 1677910037) (lf 1135039055815114757) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1035930175722438714) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089119) (lf 8117288049742616723476) (lf 2089119) (lf 2089119)) (lf 3244321)) (node (node (lf 88521357615255) (lf 138546787041308) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 1044959917515800588) (lf 140200551768223) (lf 140200551768223)) (node (lf 909387) (lf 7010555469509138186272) (lf 909387) (lf 909387)) (lf 3424615))) (node (node (node (lf 1187973) (lf 86870478733342) (lf 1187973) (lf 1187973)) (node (lf 11879653543) (lf 9298077834343338311710) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 1022425980218163268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8892402629997261095088) (lf 127557308317776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436088337) (lf 131950455947318) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728707) (lf 5903633721598635327502) (lf 1728707) (lf 1728707)) (lf 14093884496544902529086)) (node (node (lf 50029859676187) (lf 1035914782559158300) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078634) (lf 8855401037858544992332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 7674539171474529533974) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 12819095703) (lf 1080976068271767580) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1022431474555158548) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 936836689329520672) (lf 1859755) (lf 1859755)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 86870478536709) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 139646433181724) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 124804905238554) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 8117423167627042734118) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 837764097751072812) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 918828887084285996) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 16846127196) (lf 44535523106831) (lf 44535523106831)) (lf 2056403)) (node (node (lf 14161191059) (lf 1026933971449659397) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 1080976068271767606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577650887) (lf 6494001589552452780046) (lf 16577650887) (lf 16577650887)) (lf 3178765)) (node (node (lf 1946378253) (lf 918829986595848220) (lf 1946378253) (lf 1946378253)) (node (lf 3557138461) (lf 9298194958719975735382) (lf 3557138461) (lf 3557138461)) (node (lf 128108608413863) (lf 107762206408726) (lf 128108608413863) (lf 128108608413863)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 102263641554972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7895990176750040891422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 16845635616) (lf 7047028805) (lf 7047028805)) (node (lf 16175194343) (lf 108863462883376) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 95666437832750) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 6493947545257412608012) (lf 62127843434573) (lf 62127843434573)) (lf 2089207)) (node (node (lf 30238650343447) (lf 138546787336197) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 9298077849736501100602) (lf 3557072917) (lf 3557072917)) (node (lf 51133398229021) (lf 5903633724897170210836) (lf 51133398229021) (lf 51133398229021)) (lf 3211543)) (node (node (lf 34636831121435) (lf 1035926877187244060) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 1022399588180606988) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145191) (lf 104463939911706) (lf 16175145191) (lf 16175145191)) (lf 3391835))) (node (node (node (lf 1630343) (lf 131948911755271) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 1144001175226859550) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 1044959919931719728) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 8117459212916736180292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 1144013270325116980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 8486421103894734667822) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579145) (lf 855760900920426508) (lf 132505178579145) (lf 132505178579145)) (lf 2072827)) (node (node (lf 2214797333) (lf 1144052852743716988) (lf 2214797333) (lf 2214797333)) (node (lf 3825655861) (lf 9298185936127558189114) (lf 3825655861) (lf 3825655861)) (node (lf 139652339712158) (lf 104463537258516) (lf 139652339712158) (lf 139652339712158)) (lf 3227941)) (node (node (lf 88521357582479) (lf 963872580610506780) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 1022401787338113038) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 101165807632416) (lf 614443) (lf 614443)) (lf 3359083))) (node (node (node (lf 1253521) (lf 927828393717252126) (lf 1253521) (lf 1253521)) (node (lf 12416524453) (lf 9298122870339612098590) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 124807858028614) (lf 114912724082829) (lf 114912724082829)) (lf 974965)) (node (node (lf 11879456911) (lf 927843783054671877) (lf 11879456911) (lf 11879456911)) (node (lf 3288719405) (lf 9297996781644673400884) (lf 3288719405) (lf 3288719405)) (node (lf 14832787653) (lf 7674521152677973508110) (lf 14832787653) (lf 14832787653)) (lf 17114783935)) (node (node (lf 50031738740763) (lf 783720896249823260) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 9298194953222417596492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598382910851810972958756) (lf 7010483406417541988374) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3350935)) (node (node (lf 2214846493) (lf 113255738097692) (lf 2214846493) (lf 2214846493)) (node (lf 1613893) (lf 1022408384944848918) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 120957017227296) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 94566925828124) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1135033558256893980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 15234973722) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 7674737338654227218470) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 1026915281966759980) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 8486340038001930223660) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920480632667160590) (lf 7674485122781442850828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1728691)) (node (node (lf 12013756563) (lf 1135020364855738446) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1035945568885194806) (lf 3691405347) (lf 3691405347)) (node (lf 1108003719927611542) (lf 8117360104038119899150) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326221)) (node (node (lf 2214830101) (lf 1026916379263352860) (lf 2214830101) (lf 2214830101)) (node (lf 11658900732827557789724) (lf 1080990361923141722) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 9076843046387410583718) (lf 10067050518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342673))) (node (node (node (lf 565253) (lf 113254932381701) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 9297942726354516951070) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 15235055652) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 11811881008) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1080959575597170734) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 6493974566855176880140) (lf 62127843418185) (lf 62127843418185)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 1080989263820882020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101167217918116) (lf 8855364999165921312826) (lf 101167217918116) (lf 101167217918116)) (node (lf 2072797) (lf 82473304375316) (lf 2072797) (lf 2072797)) (lf 3244315)) (node (node (lf 17044242358287) (lf 102258474139676) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 1022408384273760268) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175145189) (lf 990876586591584282) (lf 16175145189) (lf 16175145189)) (lf 3539291))) (node (node (node (lf 335889) (lf 139646432673797) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 8412553054010376405022) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 16845766704) (lf 13893197963) (lf 13893197963)) (node (lf 132507192074417) (lf 120959433146436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140973581) (lf 117656670355510) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 9298086850338686091310) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 8117459182130410602508) (lf 16174948553) (lf 16174948553)) (lf 14020088513050675347548)) (node (node (lf 10268893333) (lf 810734797835190300) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 9298239979323086733370) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832771233) (lf 990873288056700948) (lf 14832771233) (lf 14832771233)) (lf 3326247)) (node (node (lf 87421577519247) (lf 1080966172666970140) (lf 87421577519247) (lf 87421577519247)) (node (lf 466977) (lf 1022425976594284558) (lf 466977) (lf 466977)) (node (lf 2056429) (lf 104464342564896) (lf 2056429) (lf 2056429)) (lf 3539307))) (node (node (node (lf 1646745) (lf 1026907585519583262) (lf 1646745) (lf 1646745)) (node (lf 15637881001) (lf 9298185920734395400222) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 16845946950) (lf 121510062301325) (lf 121510062301325)) (lf 958515)) (node (node (lf 14026940557) (lf 1035930177802911802) (lf 14026940557) (lf 14026940557)) (node (lf 7583703081) (lf 9298185932829023305780) (lf 7583703081) (lf 7583703081)) (node (lf 14765670596) (lf 6493947546356924235790) (lf 14765670596) (lf 14765670596)) (lf 3195139)) (node (node (lf 837756402512576650) (lf 918828887084204060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1024059) (lf 8855401038958056620110) (lf 1024059) (lf 1024059)) (node (lf 130307766132901) (lf 720658409657204758) (lf 130307766132901) (lf 130307766132901)) (lf 3227973)) (node (node (lf 10805829785) (lf 1135020364117164060) (lf 10805829785) (lf 10805829785)) (node (lf 13490495683) (lf 1022438071759241238) (lf 13490495683) (lf 13490495683)) (node (lf 7584194637) (lf 7010555471708161441828) (lf 7584194637) (lf 7584194637)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 95666571690012) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 6420241643651337650206) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 1022413883174158368) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211023) (lf 11140792358) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 1135001673023848492) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702989) (lf 918828888023990316) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 6493920523659648335884) (lf 16040730831) (lf 16040730831)) (lf 7852564533)) (node (node (lf 10182728842672787832836) (lf 1080981567239487574) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 138546787336246) (lf 12148170899) (lf 12148170899)) (node (lf 189121973256216) (lf 104463134605326) (lf 189121973256216) (lf 189121973256216)) (lf 3260687)) (node (node (lf 6241394717) (lf 1144009971319816220) (lf 6241394717) (lf 6241394717)) (node (lf 4228341791) (lf 9298194966416557129828) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 7010483408616565243930) (lf 57731273498665) (lf 57731273498665)) (lf 3490135))) (node (node (node (lf 1613957) (lf 6040027141) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 7896017198347805163550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (node (lf 17114718383) (lf 120958627840056) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370651179753903570950) (lf 927840488210939956) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 7896044228741662457902) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 8117288045344570212364) (lf 14027448525) (lf 14027448525)) (lf 2015416)) (node (node (lf 963853893275631750) (lf 1144039658134208517) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 8486466146488078221370) (lf 34638441930775) (lf 34638441930775)) (node (lf 2089175) (lf 6493974571253223391252) (lf 2089175) (lf 2089175)) (lf 3490079)) (node (node (lf 10551816850933027127318) (lf 6040240156) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 69823216607263) (lf 1022425976460066828) (lf 69823216607263) (lf 69823216607263)) (node (lf 16175145129) (lf 6125057710773940551712) (lf 16175145129) (lf 16175145129)) (lf 3424613))) (node (node (node (lf 1187975) (lf 783713199668314117) (lf 1187975) (lf 1187975)) (node (lf 3825606697) (lf 9371783745845017919518) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 1022431477373730878) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057660081) (lf 127556637229126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 126452763508790) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 1135002771931217966) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 9395961868) (lf 6107619411) (lf 6107619411)) (lf 139105000063196)) (node (node (lf 12416393365) (lf 927828389891653660) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 8855365009061525962828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 5903651740395191353366) (lf 1876195) (lf 1876195)) (lf 3424567)) (node (node (lf 10671579279) (lf 963882476215304220) (lf 10671579279) (lf 10671579279)) (node (lf 1597507) (lf 15234875406) (lf 1597507) (lf 1597507)) (node (lf 2056431) (lf 7674737335355692335136) (lf 2056431) (lf 2056431)) (lf 3441009))) (node (node (node (lf 1006739467) (lf 1134993976576671774) (lf 1006739467) (lf 1006739467)) (node (lf 3959808043) (lf 9372080983420424912926) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 15235416144) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 1144016568860000314) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849705) (lf 927843783054671926) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 84671925010446) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 102264984453258) (lf 1026915279751708700) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389091373) (lf 1135020364117262414) (lf 8389091373) (lf 8389091373)) (node (lf 1062977070778040484) (lf 7305658333195195957270) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375437)) (node (node (lf 3422904355) (lf 1035945568885194780) (lf 3422904355) (lf 3422904355)) (node (lf 13758963909) (lf 1022405086678351898) (lf 13758963909) (lf 13758963909)) (node (lf 7315693613) (lf 108862657576996) (lf 7315693613) (lf 7315693613)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p24116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c5a9837115f122862ad86c50d1e1a142f485df0da6249449e88a111d924963518623124a145a49ec6a30c4612ac492c4090dda3bdc2c448ed8da62d0c1b88af291431a8c31186ed10121f8c3e48f3716720dcc551417d8b7e16bc34286bf11ea19842cd855b0d8a1a3c2f485df11420c047a6807b1d4e0e6416b804b128a145c25586230d4605f449248a18b7e16bc47a86d31d2e1a344508b53158a2c1c1d58f5891431b4436983cb11411a3636886d30796251445c88ed07561a3247ac8f50da21b4c5ad8ae7073a2e9c4a88f59165523d636886d316b60bf41b98aae82fb1bb40be8916919b1e4445ec7f30e2122861d08c64911f03e403d468d847630f2241c9050d1a1a142ef8aeb090616dc33286630afa1af42bf827301fa00fc03d88a10da60e2c1c38377111e089c45e48a18da623f41b983711142089c4664483920a177c24188f504e616fc33249058d0a16f435d48f595d617ac2ef86d3120a19a447a8b4f127624f403d80f705622bda47ac6d318ae0ddc1ec88f511e630bc54ac0fb00f5241657586d318b60e2c1bb8a9511ea23cc4824c5b95d61b4c5a7893b127a01ec1828af786e62aaa241caeb0d0a1af42df85bd18b60f5c1ea8c2f18ae19842414aeb8d0a1b4c48886bf0b6e0d545758b4f06e22bda575c3550b6e0e1c1bb8aea92231a1435d44838bd2177c3348c81090603e403d8ea7009231dc2558be1091e24427acc23b0da21b4c1e58f588e9b1d343824f59849630f27abc4270e113d467a887069eab10c40a9851f097a3d4e3d38f518fda1e4a482c30500f51c2602d87090fb21ea428f4483990217a401f8039090631ac5e5846112093d3e19383569e9b17ac2ef8eb100f63d2e02482ea8e9f1fb43a7417d90123cfc79b417b82fa008c0bd4f4985fa18d41734f47829605542824f098da218fc7844f458da21ad431b86f29e731ab479c46e18d9e1b823cdc7ef0f353d0e3dd878c8f9f187435287ce8ed71dcc3b54f418ec23cfe3f187c89e7b0bbc1634ee58bf23b923c2c8030f093b5e2ae8ed69e771a8c31186e49e7304cc1a54f37881e162277acf171de93cd62ce864c9e6713042554f31889e11fa797c43f00f53b16762805a9e5b137c2824f2b8c12198a794c61d0e013c9e30e86e49e4b1f4c2e847f78d8e1a9437446fb8df61fda791c4af0c9d3bae36584470c023baa790c28d0bdd3c7e202847e8e031b2c78b87011de91eb634b84f88e031eb437287010cde1fd436b4f1d90061eb277ac6cb0a4a148c2e38ef48dd71b243754f1b8c521baa78cc6a70dd13c5e3638801100a1c0437d87f50f5e149429185c50cea1b5a78ac11102850c2e27384e9005d0c26185807106111b9e31586c90d4e0eec3734f138c6617ba22ac45708aa00ba788c6c90dae1d74787c6c90d46188c3734f0d8aba1632785c44f1ddd3c261e186f29e0f09ac132857e9e0b15842b282468f9f39cc37247b58e021f3c2e846fd8dfa1ed2781c5311dfd3c06300852d1dff1b2477f86d70fea1c043d688011d0d3bfe22486290d9219bc33a86e51d1a1482229c7f90f5d11462298451005d3a3674687ae9dfb00ac0bc43eb81360fac08c802e9df718541564ef985ea193277bcedb100d3bd633d86e49de7158c2b2802e8f071a9437246df8fc61e0a29cc5390c261b7a768ced108d93bc673887da9ddf185c7594eed888e1b24775c8050df61ebc40087010fea14b436b86750a413ba630e8ee78d921b9a772c2f50c9d3b8e2af860d0afd3b86064828d07820b9a765c55f0c223aca3aececb10011bfe37f875c9d931b2413d8ec89dbf0f541a24edd8b161d6476dc7ef0f8d3b6613f82c48fa31f442e84ed7881e163276ac0f506193b261d582ef0dda3b2416246e58d921b92370c5370dc13b4676887ac9da72004768c8030efd3b3e13f82f305893b363d68ecb90061fd23adc7e30eb53b263ad87e310113b1e01c810f02553b163ec87089d870f8c20d4ec1807a0994100822c9d7f013413382d304893af63928ebb8fe61d12087c10f021a1a6275cc31b06cd37862aa86689bbf377c6f084251bcd377e21384311bbd3ade01d815f00f53ad6100822a87cf013c1f3844f0831128e25183e7083139b67368eb5083e107424d83e308fd3ad621b843908fd39b62518e6c9d671b4c14385ee9b8718e422785ee8003003c00083f09b7f094c12c8dbe9b833acc6e182511b813ace12b825d1b7d3aae0268eaa9d630134134807a9d5f042c0954ead8216057c0954eab849200b420e450f8a1e142434c4ea982c207ea753c04f087601ea752c6d307993a8e2b086d10d6a1a62750c33b06ad3a7e085833502553a7630b82ac9d3703cc0fd40ad807202b23a6c7f30e993a66132804d0402092274bc04d04ce092a74ac4cd00f53a4e07a80ae8db71b3c30686da9d231b2435383bd0dd93a3e220807a8ecf1fa43f787669cfb1b2418a86a706be39f43734e8d8df6201273dc55b0d3e17fc73d4e8b86360cea744c55f0af93a1e364862908921b9433d85208ee31bfc3b84e8582de0d7a741c133037d0fee1fd802e9d03089c73fc55f080a160a73ec8050ecb1fe43b24e7b842615ca73cc6c90f5a1ebc38086fb0fea201436b85c30dc939de38c87f10f1d39d6364862b04f61b9c739c5d1100a1f463fc87d09ce3200c4004e6f8dfa202a736c3e70841) (q (ReplayFast.packedGroup 6 0x3c442e883ef0a561174221847f161d31d61e88e4c812f1b442a18ab716322c94526841f162602ec2078d2318ea025c0694f7b96322c942a1841f1626103c72f4f79877e3d8a7bbcab716322c94526841f1626034405d840f1a451bd637a80129eeb0f447134f738b361b0a7b8c79309791476212851c95b32b640998a349edf032c04bc095012e17ba7b6cf6d05e60bd45434f6d95ca0bbc5564f6b883a158c1f4869889db179c14982910d3213ae27584ed005d39be2f38e6e987b054401b8c3c9cdf179404e8ef28f1b188c2c546ed8d9218a424986ed1cde1e327b4c6870d753d9e2db86ba9ecb1b2c3648b9c9ec7189c35186ec973f156c2ae8b9e89970c142654f618d461a945c74f5f9a3e0afc7084f5d8d661afa7adc4e509f53d660c0819519653d4634586ba9d6713bc34c4da1839a1562682cd051ae206dc6d04c89803a007c0bc4c6b8c66130433444cb8c66132c33444c58c6616f4262866298c739c43de4be98aba189c355823b0b1523de01d803f09f922962b08c6a8b1b1abc63b405d80ba1d642c688a5118b0e2c1bb888c914b3d6c02e858d051a229245dc6af1e1101762c6817d00ba22ec34388c518ee22b46448c62918b3d441e548bb80ba179c2c68f5b114b00e401e838b12220acc444405d8b1a05f47ad8eb3114a1b8c02e801900d6322412283cb18d6384445d8377114d22ee1bb88f704762342452ceb3007e15f402e801900d6091463588bb074e0eac45248bb80ba01ac00c82451176244445148bb9176244446248bb8c561a8c78788090fc61f2448888c3117608ec5f44eb39d663d644564eb380d6019c01c8015003600fc7af8f5d0c6237842a985550a860c1c24484591d653d7e7ae86af18ee00ec01e8f5f1d16228a7afc05d00d600641228c6b007600f47af8e8b118a08ec6e283c510c607bc4114f5f807600f474588ba9ebb00ec01e8e8b119d3d6e1c3858c9eb31abc63b8f518a8e0f22635c5af0d6231aa7a6cd49198206246d34edd8c66131c3344ebb8b5e18bc3324df589be148a3c5c7e30f1532261d583a1114d1f1e1c1889e864b0c9434c458d8b1a1d6444f8383119624443ac87c7113d244601d803d1d151f1e1b988fa8eb300e401e82fd05060aba2c6c58d0b5e250c45b86270b3600fc2be893b0ab605f464488eb0d5608ec2c587c70fde1d6475d8df5113e0bbc4884ebb916e019c01c803d00d60bb418382c504f20aca752c313069e0d1274bc5e30cd11d9e3b386829c2b189c355823b1dba0b22644c3ab19121abc4a74df5807200f415a4aeb80b62bac0534c8987320eac4a78c778c621bca635c62f0b2916362c6894f122b1abc35d458d8b1a2454624c633098e198a5f4c55b007a00fc6fa858b0ad23852488c27b058923fe35986ba8b1b18a4364803f0afa24ec2ad88ff0c5e18d44a188b70d460eac37688090fc61f2435d891111d608ec2c648ff8c521b2433184ad09a224242228be909221e343dd880b0d761a8447f86ec97d31aec488c6b10d66250c20789228afb157c2be49058f8e1fbc3c4457d8b6e15f247fc3a711d522b61bb88fe82fb05f401d803f0d1e13ea3e0c7e30f811c6602087f10e3202fa383c6230b1117a63f6870700b5147625d8f5100b505f628e8905122216fc2ef817d0cd217a432288ac8e9b016c3a68214921b1efc3f787fa915b32043428c5b185e039c644843102a612ec3c987a78fda1e9c28f451d8d0a241448885bf0bbe05f433485e918b616bc322848b190230bc07386bf191210c40a9851d083e243463b80ef008e01ec75b815b17d22ff44568c488a3b3204644843109161a3c34284ff0a3a1e9c3f68793097a31ac486851701de3a4e0ad807a98d7116c20d8ec3004e31ac2308e93179525164a2851c98b71b1435f4c498206140428e81370f471e8c396c7f10e5922b636881a90a9d223e79f87b28d8b058444745e98bbe17a4024804f09561b1448688ac8fcf1fe43f38682921b320463b848f17c122b6347804b009e1a1428b890d1912140463b46c580962ff2241c48f0a0224320bec48302fa24442df859b120a198426c88ad0d0a1afc34d85fb0ab61b143478eb709f613e41f7852b0ad61efc3f787fb0dad23d60fa88f50e6122b66448c570d1e1a142f585df00960124026804f17fa2f8462482e518ee145c15f8501115930f657c811f174f1e94392c7f30e492be6216851e95d722f43824951820604da0bec68502fa1afa476c6d11d491c4675d87109143136403d417d82fa1b44369892516b60e6c595475f868e201c346c7ef0ebd05f6488817d0b5e16fc482895115f21a340a2835502c2228447686d30da231941e681e115d62a361c2838915192be62ef817d09b219a24a8c9110bbe05f433485af0b7e24142f58af90d1a03dc158468d8da217ac2ef807b1d6201244a882e50d192d3e34f87e98fde1fa43414af98bd6018445088ed049208041564aeb856e1b443698c6505be0f340d48aeb185d2bde3f687a695d7315c5f08c1901ca010404281f5017a1d0c573c7f10e3125163d388f58fda1d1a476c6d10bd6177c36982e505c607a41e648a18da21b4c476417d922216bc2df859b0906241436886850da6198435f88f502fa01bc1aa815b124a228417e88ed87963192450c6d3124a0c1c45088ec924b0e841d38b069143319416b88a091db) (ReplayFast.packedGroup 6 0x239e25f844f0c1e14d478f4097812e2c945268b1d160a2ca47ae8b190a9e3cec40284531dc210244738f1b964e39f673e84df0a521f34223852b161e184e309857c91cf190440487c111ce238c77586c3161e166c25f844f0a6a12ac35f80c50d1201ec27b85bb07de2c8434d8f18960b025c59285430a7e2c12783c09301993b8635488091e7e3dcc3834b0596322c4c20786250d52293458e854f09be112445d8b0502de14a43d98f3f1e0d3ae63068ee10af92a46141828d1d722a4278cc5fb0ad53c5630086d68fb3183c2028e888ddb18042968ec91d9a1b5a24ac0f101a1025e04b84ad156e2c942ae88e711c6293424a8b29077e1a8c3ec86ed1626132403d84bf161e1b0c58e85bb1dd6111c5908b270bfa1b8473a861515213b2626f852d11cb111c29046ed877e1a8c05d88e50dd9125604b8ab7164a293429f8ec916321aa425686270176103c24a87891db63c1e7b985889e0b342c0d98cf29df709d42e04eed88921482770c52b0a76271458e8b0f1c33059c2238524812f3d7404b8e19164e1b8430a83089d730dfc5824e19956e293475c8e191d93150c5894e19964a189c05d8f731c313b1e07780d09d732adc5268b29077e2c943ec809711ce238c75c807b1d8709d43614eb981f23a7e2ac8b1d1dd614d45874e8584f61efa73ec1671389025e70a80969c3f387c2c38e5a9cdb0f8c20e4e19964a2c64207855d0fe21f2c7a18e189c2b1abc35f4097956e293459483bf16322c9447380970d52157437085f10c2618545878a911cea111c58e46f58dea1be249ec6c9127937d60f0817895d700c457547cf8d921f3a4a8c0491edd200e0ae8ec68ff3157470a47f381ce3d523f8c6a91e6d1fbe3158ec88fdb17d477647eb809e39b23f1c6cd1d091f861d98e7c8f1b15743c647d98d923d8a3ebc1991eb11f5602189508e0f157438346c584e61b123e6c6c91be91f0e3648f188f77057c74f456b8ab615aa08ec033023916262ae8588843300d410c4217806a085a10ac03504290fc601b83f087e700dc1f940a580620292050c0310141028e01880a2814f00c40534137808604da09cc043027104d60218134824300cc09040bd808202f2060c041018102fe02080be81870104061423f808a08fa11ec0450479048e019812287eb00dc1fa421b806a086a08fc033023d104e02384128823011c20846e98d921ba22c5c55d0b151e5640187c28e77200c39d40138fb2004a3bcc7d90ef11d463ec87508e2b1f6438a471f8fb21c7a3bbc7d90f291dce3f687768e631fb439847278fda1c9a3b1c7730ec51d063b987408f3f1eec3cf473f8f761cfa3dfc7e31e491ee63f187e08ef71fbc3df476f8ede1dea3d5c76f0f551e5e3b787968efb1dbc3be47758f721f3237bc7f30ded1d563f987748deb1fc437a470d8fe21d52341c7eb0d0517463eb85d08e171f542e8405b8e1a016a382c70b00b51c0e382805a8df31c0c02d40138df2004a37bc6f700251ebe40287f90f5e14a275ac6c91e350d7e366835e8daf1b1c36b45258d961492294c6cb0a51148636585208a471b2c29145278d96149a2b6c55b0ad915c62ad85708adf156c2b745738ab615ca265c60b09951636368858c98ef1b4463b4c6b8c1231aa0bec6cf02f93abe1418f489d5b157c7834dff809e3b0a63ac2871df523863208ee09003012c78a45398d9e14e23e9c6290f051f263698eb88947013c251475984ca3ad2379c03b1d591b7601d8eae848b01341224247809a091a124c04d04910936026824c883b013c20e4421809e108220dc04f083510660278418883f013c20f46d98da21bca125c04d049508ae01e822a86df1b4c1b746438d9e1b72059c039016502be01c80ae8417159410543ed8ac60fb2095c03b0255033e02480ce81a7012406945998ac2166209ec04b027904fe025813e8287012c0a1414180960502068c04901a1032e02480ca819b012406640b1807202c205ac039016904ee025813a8aff157c2bf45818abe16022cbc5610b2d16562b085948b2715842c94229807a08a2118c03d046108b601e822c845f00f41174407807e101a1b3c6d306cd0da6369836886d71b4c1b5436d8da60db22c1c55f0b0515f636786d88a3b1b1c7b2445d8c0a15f215cc60b0eb108d60268f04812f2c9c04b8f73046a2adc58c8b25149a3dec2a1841f16263ddc05d840f00e238bc69185c101d618442bb8cd915220a746ff4235963205047b98ab7149a2ca41df8f75149a2c943548ab70c4e1b1c5948f7910121f8c3e4855d0b120efc3c6823518ea17642e98f37162624f43e9880110061fd43de85f10572174428e845c8c7b0a7c14d8cc288bb1b1c471807b019616ec0458b210d3615ac36b83ef0a5611742408b0e812f2c9458c8b270282025c31e86431ee62adc5268b29077e3dd45268ab716520efc2ae8f0f10121f8c3e486a90f1a08d4313858918ea122c4704e19892e23962248b1c8c7b2adc58c8b250c7a107c5898f77081e01c4717824b0de2386415e8e42812f2c9455b8a4d164e3dcc04b8b29077e3dd40a08a4d16322adc59483bf0aba1aa478788090fc61f243c682350c4e162463a8f3711c3238c15c8f7d164216ec03d851d81aa2adc5268b29077e239447083d11b1a391c098851c9efb3c3c40487e30fa6200440187bd0aba1b1c2fd869b0ad6))) (q (ReplayFast.packedGroup 6 0x179c34c4fbf850e0daa0e1c6ad074a04cc0e18fbd891e141a7d7c15902813d1e07680d09deb02340bc4d03812605e2553c1b71a0505ae77a816b14161b8430a8389154d3bd60b58a0b02d60e345cd434f874a0d3a756c25d1d892d6638a872882d714dc0b5484f80de0c3233ec44708d90b2676282c8876f058c1b6434f82661ab41a742c98f52146a0b5c52b02d60b2433e8b570f6205bc346884f076e2ea2427c1a90a7e150c5c88b850892025c1cf816f062a04cc356884f07ae0d1a164c1a902d60b245d4809702d614ac59b8fbd172214f47df4b378d4e3ab2164c16b0a5606a429f854317222e1426f84490a421ecc3d887b70eb61a343cd8741012e0e9409986ad0a0e10242078ba50d6a18dc2cc8f0904662b941a480bb0c5a070c1ed82c882d714ac0b5867d0dfa2cdc77a837716b13bd61d68f46966f05ac33e87b10f361a340d4853f0a862cdc04b4b5181c612f446680a4966f0e941bb8b41166e137c09986ad0a0e10242078b510d6a18dc2cc823306922dce1a686be82d705ac295853516e6059c50d8fc1075a3bac78087f713ea14f45004b739f5e1bf477a8b729f5f3f1c1d68fae9f8f3d1c7d7c38d143505ae0d4816a9f47044409e434f869e0c4c1a34fa1875209ec7d44f4790161ffc37586e90b8619bc36b4e198c2a1b821dbc7b70dfa1dac40583b68def1bdc38d80c096e72dcc70c8a1a9e5b084c34f856c96cf0ef43e14b5f8b9e0d7a33ec52b0cfa14f47e384df168214d40b78b668cfb14ac29a8faf16bd0ede1db86eb0dd2172433e835e971b18ac3754b7785060ac256cc2830bdd213e7d0852486a3089c19d434b863613b43e441c1889218b424b416b812e14fc2a183a50a56025c29a81c102d605b40b3884d109e279c50089f502661ab426f8ec90f661ec43c5868d0f36141c7968b8d0812109c20686b50c6e1664784823313360d2c1a48fa3062e0d447a384b10de9070604b8b670f6e1d0445d81c113362b640f781be8383070409981bf038a02ec0f789f4838328045bb81ef03813e867d081be8dff11542f745d18dfe17423aec6d70eba1ba27e3c52b1f5e148a7e2c0bb0ff13f0e35885989f7b14ac7de87cc9f8314d44f34fbf970a3eec224880508a614947dec16714312d7e5af85249f7718a47484b8d971a28044fa8a151f7304cc2078506971b1aac3568b8c9cf31a7473c8ef49f6f055c09d4fb586360db27d9c2270afd3d0635b8594868b1aac11d8be91e820d127d8c31b06d13ebe0b7816713ad3c5e78b86e89d0b18b47424fad85260daa7d5c59b0b292d9e2928523088e137c5b34b5f8892111c5af41c1877207027d4c0bb0c5a0b1a7d3c5ed05613e9609986ad1e593e8e22480bb0c5a124a0e0c449017614940e08fa18e821eda556c26904952a2e5458393071e2ab2545cafb072a2a2a7cfc073080d3e7627284f89f373b3429243f987f213da7ccc31b06713e5e0ac813a9f2b089c7c9c6110b053e4632085ee9f1f0a1c1b34f8d86361a627c5c28d07a13e2640286fb0dad3e1e2fd869b0dad3e1614387c89f070a447bec29306153dbe04780ac9e3708741564b2982c201ea590c52f0a49165e3588596963b16ac3ec4b19875a3ad2526ce790a4217142e386d70eba1b9204bca4d012e150c5948b1d0a7a2c643528f1b16413ab637e880b16430eb437449c58b3610242c945978b56164c2cb85d30c763ab44e28244962718ec2c949c5840215fa20ac3e30831025e20a854f163a025c367cb2707d314dc3214097812e1ad428483e916422c6426f8b1308921b3c4e285208d9f1a6c2fd86fd0ffe271436b45098b661aea1f4c6370d6a16ac2c9841907d23d447514415812e1adc35d85b3162614fc59480970d6e2c742b086bb0d7e16ac5908f83164e1b3c7b784150a123df42874f838bf6271477f4f81835636327b7c6cf012e1adc2b084e51edd3dfe13582449efb14e420384fb02be3dee087833302553dbe34c851702263ae273ec4530a412c961f8876f00b5025e5928a4d012e2c9c7b78b191ef6150c5948b1d1e7620142298e7c9ecb18342be4e9f8f3e1fc204bcf6f1632025c03b8073164a29347b28b291e763dec26181fb1d3d3dee5928a4d1ede2c647b2854e9edf025c4718f6e9ef325442554de59bda37942808d7a938b14c44e244018c1e10047444f6f8d6601e403b807309ca1aec753843f0a2e3dbc27d4f77851a0baa7bac09301953dbe084813a9eab044475cc15b0275025e04b8b25149a3ae458c8f6516523cec58e8f1b900a114c5948b19149a3d5478d4f658a862c743e28b129d732c9429e853f0d662c4c5948b1d1e7620142298eb90d763d8e13b85c09eb30a1c1b64f55871a27123e5c27306ad1f16312855d0d52103c3cf87f10b3624523cfc44909be1f143e584531e861e7c2948497036e141a7a4c2e705d20a2c1244f258a061e6c3d84ee184ae17a2587c15f02552ade14683669523024c06943bf821e04aa04bcf250a7a2c6458e8b250a862ca479d809700ea293477086c30b82157c36d86bf164e1a147758a91161e2adc25f83bf1d3e05641e88d8d0a02392279bc5350ab13c9659286c30d7e1abc59486230b363d7458c86a90aba293458987f11db6201c1d68ee6952319047758b0f089e183c54885ee9d733c9475c8b269e4b3c045878f1f8a6a1014582c4e509ed) (q (ReplayFast.packedGroup 6 0x207c40e86b309da267c1a541c39312070c4cd8e9f12de0e4449e899c9d47229475d8a4d04ce40aa74fce192071293631785af0cc5267e1b681e107a1265627d847b09f1263e336853f132524f630386e08ce3139434c466d8386266c33889550cda267c1e2858c8cdb19c44aa85451322265422484df0cda058c3f8c5290dfa202c3e9466d87d226743368287127919b61b6831b202519ae33685d30cd519c675187f10b360fa44ce81a909fe070c4cd8671132a137c376898f0c123a7c4cf854f0d4a1e0c52688090a561f04798840507de3c644cb4e9f8386266c75187f10b36262c3568e9f1d993a8e3f883e9133a070c4cd8671132a1bb44c784d11d46150c4c886251d9b16bc4cc4ea38ce22654376898f0c12170c2cd81a909fe267c2a786a5075a188c3ae844f0dd22664295847f101216a41f787c10ad6265a3f8c3e9133a070c4cd86710fe226444ca86ed131e2fee3048c488fe30fa44ce81a909fe070c4cd8671091626542a786ed0c62263c39dc60909a2198a293c55d0fe1070e0e1899486bb3b3429341c386ba267c75190350fea1cec78e87fb0f361a343fe87b907d226742fa8bfb0d121a5c26e835d133e207440f861f089214a40b184e51f06264c1b78399078a262c4aa86ad0266141c204840f133218dc2c985990b3608cc325864d06920f6c0e1503587d226742fa8bfb0d260d744cf8671103a207c36b838b070e14b44b78989131e0a1c3e484e91eb20f140bc809b0de23bba80bc6d71d9a3bb27e0c7b91df13a7e2ae85430a8e26444aa840f1d3d2fee4ca835d133e2fec2248ea38a8626425fdc35d133e40ec5fd8ea313312fee4ca90171326137c1f4899d06ba267c357903b1f821ecc2fa86cb0aba186c3df827906da0d9c81a83c5131620044aa813317f53f06369852902c63f041b6503b863626241f49039870e267281ac6af0da61a6280bc35d0a7e267a79dc15b028112063dc864a86bb26541ae83e9133a17d433890170dae14b44c7844f090226642b086391dde24f61c5896e890318741f4899d06ba19c42fa90170dae14f44c9878310121f0440284df0d4a14b44c784bf089e14ac364881d103e15743f383111e7613dc79884811f0613a47ac85d30c1e02341b38179132e0e640ee859d12793cee3388f3aa02f0d7430e87f51ce21e0c29e89929e770fbc2029011132d0d761f4899d13223cec4ca84e513261f4c3388f0106ba263a79dc99107d226742fa8f3b07d226742958eff13293cee1f4899d0bea187436984f909ee3cec4cc85610d621a64087898b06361a9c58786e50d8220242cd87c10f72405a79dc4f709f20fa44ce85f50c3a1b4c79d88090f821e2c3dc9017206a166c2ce89970d82157c81bc699021e0c6c5875035a02e16744cb86b3080a264c4c7840f095e1114248501787de19c4325856b132e12bc80b5033811a0daa6e1c5611b8540c618d8336a05f0e9c773502d84da0c1a815c0fd060d40a635b85929df317e477c50278b5218bc33146718ce2265c34d902587d22672811c68909ce1aec80ac43f080d19c640e881f0ce2263c3079023133a1a744c48535080a13dc2c184fd09d2088480a50238ce214e44c746718ce21b6c4ce46718ce226523f6c40f0fa620243c584908ce718142db857f066a1b0a338c671133618142db89151892267c78089908ce314b422386010cea1fb44cf89150b3616ac4cc861b0a421a744c486730ce21ecc3dc87bf0c9a09e41c582ed203225ba3f6c66f0c3a1fb233bc6770cde1a345b9cb73068d3df62cd82ed0c990dfe202845c86f70bd4713435d900a114c40386c7103a207c26e869709ca264c4ca86a5089214a40b1837b13123d644c6837f06ba3a043f4855b132d3d6634b90071efa0db21bdc37b072226347ac896e9e6312fc7984e818c2e3a02810c3bd1d05407e0998d7aa03b1a2c19b500f8b363b9c17a900f1011405609484512029406e2bc84faa033089c30882ac98c7318c2b55017880a263a3f6c7ed0dc94056307847f090e3a2407b85bb0b7201ea809c387131140462ce856aa01f1ee4326500d9de21b921bfc98d06fe25ba7d9c6111f650d2e369834aa01716fc02e807a822b04fc089c11502261a62804c08b01d602b40578fd901961df6227864115b10046008800b091e02fc208877d0e413f0e081812089133f0c2e0447d89121764240447188fa11c42f7500786420a441b650058c2215fa3abc77d0ead400e396870d026a08f40d482b7019540062ed85ed09093ffe014802502fd3ff632d86550bdd08c645e8755014a0fd414a856704613fee0828181023d3fa621f86091fd11cd63be87349ff30eac1ce83a316113fde1f8876f0e2d3fd622086ba909f01d44274ec3861a09cc7614ff38876107a7f8c68909f13fbe2e985e109092b6630b8ad88e33021438c4fed80f20c327f5c6150af911e623784790bdd096e12d80350086052c76246839e7e1a0a7f4c575080d045e08b86989fcf040c08f4fe584ca09127f1cb59023d3f8624d851108313f7e04680ae9fbb01fc05f80a31fb722f438d4fd9811603ac0664f2f807e3cba7ebc3cb01920f327eac30b09f53f4e04280be9fa30b7c1e84fcf8d463c3c77b87069cdb10dc736421583fa08527e6c2a504553f2e1b88383070a25d27e4c2d701de0c1a7e3c31b1f170db47c583689f83) (ReplayFast.packedGroup 6 0x179c2f68f78a1e703e40fd50f184ea0c3a51cc32100520dba1fdca390746293a110c60f1d1215fc11083fa9313160c4c48228a1df3cfc78647f7875a1fda876c3a7069543ae14683c106dd43a61d686ea9cfb1e0c26f8e7d1009439e04680b28f6b3be43da87da8137026c0bc50e58c1619a2871c75b0ec143866fd82a119a13c6e1428f1a827b056c09e50df8c760b8c7be8594a1bb0a343e450db9a363cec67940959522034c04a836ca167042409e456d8bf61a6c2b64fa98c4242ca7cdc4470a5a3e6c7c3421d851a0c6c121821d04153a562698e948ba311242e88fa8a1b300a480350d78d5e1b62869c2830c1617ba819c43b08313cd61798f34805300940148178811f02cc04790329143135c450501b84ee406a805c5bd20153e262fa8f889d7b053c75e506f82a641ba7b5c04f1ed50fce21383f2a18b10d486250b38bea42ca09bc107026d1d5606f8754802303740084fb782123eda3f6c6290fd9430e31b90d6869718741a5509f886a430a54ac04b152941fe06e909ea0e3038483840bf81ba02fa839c14d20e54176128905c9fbb035c7ee45098d62142283cc0f521a5079625081e48af309c42bc4fd5824e3f52198c26f0661409e21f907e842b094410a45278c4a149a7f0c605204d3f3621c8fe0989f09b47e6478d8d461e323eac1470fa91c1e35187068f7700ec3dd498d838626322ebc08b20f104fe020813e81d703ac6274415886e10520bec5d702f937fe21b8dfe8eb300f43ac50d78d6a263a7c4cf89069542e618f90b896ef0bf45bb50d59d1a3b9a058c407004e02c2869c26d054a0c3a1f9c14d07c214041f950d181ee02d2867c4390936107a866c4f30d3107960f28494a197010c0a685e89e0f03c425081df1e0d432632084aa8af315e411650c7820a05440c6811ea18b098c0aa85e8a187055428f4009806e1dcc2f4800907e1429e07a90a69eeb03bc7ba4e779cee12e2860c0f708ee3f7a85fc5d30bc60ab2747c2751d1d42f604d80990bdd42ee04d8458a1730c740174fe584023f9285bc633089e18242f744678c02111c2968466952b056454a4f8d8da63e324a8c63f078e1b62168c2d101de254285ac44508cd42ce179864ca1631a2435f50af8872106a174c15d03f50b8617485e305c10b1e31082c6a15b176c2be5021a0421d044068e90a1571ff43e08572a02317cc80850a981da3c1a5b3cb6720421cfc40550a7811a02b27f3c60904ea1984797847e8fc309fc3f04705828e3f9a2d3c5110279046638285a6822f046408b50a588c6068c851c07f214539fe3078e7ea147035c05150a180ea01c40fd47118e22028a84fc085017d40fe0f2903ea13b129c0e98fd8a1371ac42c942b5835207ea155c2ab0bb60ad27eac023003e005c0148fd4a1331ae434c501ba03608b284bc5010a3542560e4900891eb062447a509388761072848c0f3015d423e07980aca11b038c23080a291eb02040514137829206ac47a8136a11709dc03d4fa3838e3e8a441c08b01d602ba3aac8bd0eaa422a440c883110201ea845c465033a0fc400780a2a113005c00f807aa10f005400e807aa10b1194051508387ca101a840c6b30d621072198c33104593fee0a78ffa8123023c04885eea0ff15e42034ecd84ca3b3205fc48f017d41f60db8fd2a0b700cc82d507b80660544218905a839f073c80441dd83ba3dd23bac60b0ee941e607580aca0ef00e4079807a85b7181462442d185a20b6c2f7507583b63e8a839c501026d41c614e80a4a0df06644a2c94503e93ab601a814d008610d4756506d820a063428ac1510a2a047a10bc25103fa085a835c27704de15fa75ec1f51d7a047a834c437094e1052747c0fd1d1d3b1601b842d1d89326e0cb81851935419e0f48950a0cb066c0c28bb0a0c70ab415980f5015d41862808bf8a0bf024c7794bd981b22f6209ac147020604d282ec32f0429416e7628729023d416601e80390565415e04080a08a7714ec203505583a60baa3a6c1fd0e992f8e0cb818517c5048e0918702a0a7037c0738bc082471c94091505181de0b5c1864bad832e2eb2827c01d00be02ba81ac33520692f56022804117a9313e04580ce975b066c5d64c45a09e313c1298c44a09f098412b8c38a09b01fc5ed504b8d0e1afa824c1370f471e8c28c477982ae1de2388c71103e940d62af85652069411e01180aea08b052409b5043808e010c5f850418d0e1a4c2b085630a2e126c20d503f89423f623bac3050cd11c163ba87049047208c412807a88e711cc81ec43d080d3e0e01d8f828edf016c3b783f4a077157c2b0806500c6170281cc5bd0cc51c363438ff48df31c3437c503584de08b2815c2fd0cc9404e13b83569f07042c0468ef29eff01dc03a85c0827f010c09f8cf29d57174c2ed82e6827f011c0228d231a26163c09f42098c223a2209fc0451a26011c6918be117be3dfc124802904121434755813e9eff011468982691e6309ac3614779821204aa28ac72b0f5614621f9c51907e61de43d4450d8a1a145434c4eab80ee01d47554f1984d209222c8c10902ae04fa2c7c58f0b221aea766c20104513a7e07a80ac93270c841488366931f16647bf85929313160c1388e888cdb185c159465f8c12135407984848cb3197c32c85ee89db137c294434b8d4e3b9a0e1c98f0da619b44c981c30636)))) (q (q (ReplayFast.packedGroup 6 0x33028d9c187033a32d28d7d1af1a92067465351af833246ba886c0f9221946c62fa8efea35f068c66051ad87560bcc71351ab87220e5441151a98c2216ac2bf51a78b7a16fc03d4f338c66013c024844f1e651fb622287ec8df318dc35a86f8a29f112473e51358c66176424c8662a13716bc84d50e38c160bf47578669016e44d279ec27b1e793a9635383a71d49112e22585289dbf02bc05a860b01213b6676f8ed885973ce487182ca964308cc8a7488f911e1ed23b4c15b20e91d962238b208b9314b478a435f89be1da43b2835f100a1724773510789be441a8d2cf0f1dee1e3276bc6a51dcd1ed63548ed68e1717e43da427d8ab61b3413e870a84d33f941228269066d468e138822a87cb18144c98f2107ca262276bc6251dad46862248524a33f1a9c78b519d811a00ba486c90d13b60e345ad4a1f85ea287a74ec2871d391d36022874c9e5718c4795519b89be05bc2945199a33214a286dc0bb0266436a8ccc7b70e8207125bbc60b16ed465e2f6847e9bdb37b40cd8cdea15307248545195875a0e9c4ac4fc19f8220228c9c3a70f852e361d58b8ca32305ec7ef82870561463e07a8fdea31b09fc466428b8516141a8c5c61d0dd545662ce85268f3f1aa43cf50d582c614a2845c0fd09b53e6e32e85ee9e1b011c0228f0c96b318247904b558c521b925a9d0d50f992d36224918a968f01dc03a85c10d852cd62db866a965b1abc7b34aed85e63c8a54bc6b30d8129665ac870493ab04cc6cc42cd968e2a5c59a8b53059a29644ea81670a6205ec6dd4a97966a2d4c1668a590a6a154c0bd8b4713aa2cb40b38f9b1b4e2d341c98395032e2bb454b8d3d09ea3e5259fc44121152cd629c8537165a27541668a59168e05ec2979158859b15145a38b3508922cfc1668b2d0a5e275259fc541167e151c2a28b55166a462e3148e7ca05f1a9c817512988823d8a166d1290a722d4a103c267040e0b3412251898f16125a8c3c3ad13b51d36128874ca30b01fc05e5183828204ec3598112a303057436e47398e520482009c0130e7205c27c8c28d1f21452e37e914aa2ff137c776467d8a5e19f28bbc60922ed45f6081905a9dc73b8c76685949e431b4c7904a39852228e288cc377223100462128010a28718148a14f2d8d4a4592786c6a31e190cc62ff8f2c840b0814198517b829e416a8bccadb15c6103c56b45938d6a164a8bbc4d10cd13f9e30486631fce19a26a6c07722ed18363068d4ca2ef01bc26d4f238bee3c8a486c37506ee287236bc90d0dad45d61ba837113652d7e1f184068ecb1d942298b5ea2e71c9c382505583aa4152815c60b0c6a40aa8b8c633095545be30e864a8fc718a43f151438c5e450a8b6c6010bf6278a37fc6330dfd41260a69048896b12d42484e898c963a242344f7d9f663df480c476b89ee13e41ff876a96bf2d7c294516b8d9a18ac13f87bea29345248b2516982662a923b5c12900f50b8e141863505fa0b8a3b4c76b101a1da437e84df1dce171c29451678bda0b928b2c6291dcd45863159160a2c70a0c17251618c522b5a8afc4d10cd51a0e2ae868317d11f8631587e0a2bb0a1c183515b8c6a198a8acc1671b7540a631d90288b5318bc2d44d0383be340a8abc5f50dad43be1398eb6938b111432589c509210a2e877879c84870a2c1214f4985c209ac7a445a98c0a16a27c4c61d1f11443e366827d0fc71114887476784d6092a2e5c5cf0b961d9c3f145cd87620c540b785cca2ab3a343c151538c3a1e0a385c5ff0e1542460469090a2a342f40bb514f816e0baa2d4c5a90cc9233622488cca29b178c1585135895a124a87ec60b05613c363118f0ca1a303b40664ddd87b23772859d0d121fa19a22bec6070af90cee01e803b0675371e0ab90b29b070eac89a4d159b8e360c0d88d14a2971ffc78a4fa185de3e8289ac62b1dcd36e626091352281365e6f68d97035636e28a4ce8d1dd93c8631a8f20814b01fc06b80a4a1a718d486951478da218fc7904fed80e63fb28a2c3091c71450e2d48666a283182426091169bab34746c581b11ba944fe3b883dca27b0f0c55b45938c6e164a89dc2f321f5374e17986210c9d353601f803d0b05333e6678dd3032a353289cc55d0c4a11243df51378c6a0f4289ac5d70955437e393879282cb05bc0b28a0e8487090c86f5133874626327dec1330d5a3ef40e2513183de3a0a897c5770c313a262cd83ef1d1144b618d90eaa2571a2c36048cd8c5a1efa37cc04d009e1662157c5ed055d091e46684b884030804123423f868e0d2418b80450df208fa894c38d13a9449e0379046864b00ac0168324a24b12bc85a51218c3e4482891c1cb03f53986730846119b94486257864a94eb05a453a4fab8eb61ee4162864d04663eaa88fc6370d6a16522e6c6cd0f621edc3f4876b0b9a0d7a3cfc40f0f3e149a88ec03d00720aaa88dc16502de283288cc37506e6261288bc44f0909445603a806f060d444e222846ca2230ea40f78d9f1a82062465c510f8c061efa886c273060d442e53e82f3146d44261c28a449f6b0a1c7da5107889214a2791c61f1e4544161c48a24a207213c8795101812202ba87fd063011a0aca87ec0f5016942b6856836ca1f7188432650f98d62165277ec0271df943de1e090dc80b7016c3cb84b8a1eb01cc03b81fa823310cc08c4f798bc6) (q (ReplayFast.packedGroup 6 0x15542558c7b048f27cc14d89f081b7051c8be40c1881210fc06080d701b6091c8e081551771091e2af8563087e101c05b85dd0bca11ea060c55f0ac610fc203845b081202dc2ee85e5018206a47ee824708f712ac5e0847b0e6220e483b827504d61c8462682bf1881091e8e08bc88183158c2af843f080e102405b82470dae030403f8bf6818302dc20486d7048e157c2b1843f080e116c060871b117a028c5fbc7210e9f1a1c2af856109a2480a390c55f0ac610fc20385dd0bca179c2558bc108f620e439889910e4241da36bc43f007e4822123c43f007e0adc8df824718820afc9048c4c82ab157c2b081548a7745dc7b142478abe158c21f840709a2157c21f86870ac2480a020c55f0ac2158c612843d08e647042038bb308b600c403f80d701463f74389870f03522b9c06082b7008246fc60e82bf183e05563308efa808330ac613842900821a4c86284f9184240d460d825d21963edc5f640bf8812002c05b85dd0bca12b425580bf02aa31a461484090abe158c4f882470b3610fc29d86678dae27da123c56113e6157c4f885dd0baa30ac8ec859d13ea47543334155817e31a40aa8c8d09ea31c20aacc69001602fc25681550aa6157c2f285d50ac612143989207080d05562f284090bba02dc25684ab18d220e401f8e6f240a102434386930212145c4f68553190614045fb40bf881210940058c69017e091c29585e50812177405b84ad095631a42af85d50ac2158c4f889f302aa121420389dd087e118c5e3829b8b3a198c4fa415598d214ac2f284090bba02dc25684ab084a037402080f318fe27bc14d8731107220dc34984f902aa303a14dc9dd016a14b470c89f682ab03cc01f845b07fe12e483b8793049e1d3c2f490cb02aa2fac6038779206a1b14758832718023014601829b042931fe2f284090bba02dc255883918d23e0c638d1c71ed1091e2f285dd016e12b42558bff048e20e47c1852b0f1f1a4c27c424781ba2ecc03f8463048e028a390c26b05c902fe2f280850812177405b84ad0956109406e855f0ac2158c3c7845b08c6101c039843f18e202fc3908797097627bc29689f113e627dc2ce8e19016a2f1a638c45b18e206a42af8563080e01dc03989f71c3202d40fd8bb298e314b44f7478f8bca058c20485dd016e12b4255842501ba179c34a84b90f1e2b9c83f836d139a05bc4f7448381e60ba2005cc690906002c5ff8c71032630a238cc0dd016e15846ff8e6d091612e4288878f17a21c62638c4f503162f925bdcbff031e2eca005c4830016154c5bd4c43829a304628082c896f72dec0c98c8c96f72ec40d38c108e6300fc349855f0ac601dc03a806100de310c203400b98d215849058c69090631c42418c690aa617948e085dd016e12ac63f8b7b08b6483c06e8425241a06a40e884b90f261e3c3988ae720fe02fc6078beb001641ca621c76b18854836079869305d213e2645c0f305d2471a621c69307fe13e40ae908902552dee34980f30abe158c20380b5015e13e403b8079087e3864011812b1f6a2d746088b7b0d0e1a4c621816902ce145c0e88a5096bb48345b0853116b9310e6418b7b02d2059c5988a510a0207445fb4b7b991615842b28c4316f54836297853316fd31fe8e0920d18fd483e8e08c7ea41b15842458dff091e31c6604920509ea064c63851c18abe158c21e91c08daf1a6c2fd86d69f4705647d1426780960444133448389064814616520b9bfe14f473652058d264812904c68704ea316c03090f2a40b154c27c51d7a3ae1b028e3c6930abe158c21f91c6890731a427a9205241230a42418f83034e2eca241cc25184e02dc2ee85e50096013c9008bed0956120c611520989ea17942af85d50ac605740e69209080e3a6c242520982ba481e0e6807303f548162aa8c2c9887161c1248c429fb73f6c05052039ec61afa900c6870d26012c0278516a33b04247794a7586b60d0c4db42d5809229d2133c5650ac600e48ce423584ce0b5411a51ff80fe02828fec2d703b947ee0b087caa3f303cc891c161224547de0768ea8a3eb432c38e4fc984e60b5c1ab8fc9079207747da51e984e60adc1cc83a307560c342c691e8a3e7039c0fa51f1854208528f7c2eb23aa0b9a559c3a715652f465e881ab035a2f328f6c049009a0baa8f5c3a50736297a8f4c5d50dc22cac1c689c8a3cf17742ea866901f6402a8eac5610aca099c1244f4ba3aa01342ee85e707823d2c8eac69523a9479607682e897a32fb40db8bd094eb00ec2b285630126042c017416582ca29d44b650f1a37a43c25fcc5610aca2fc6135824897df2fbc5fc858717e1478e34a836ca3c315047db51df80ee01e41ab51dd8d361bb28ecd1d91845476e2148427190911ce2af856308e5476660e8587185542ae2fd869b21563e1a8ebc5610aca3c628ead0eb02e605d47795047961e14d482351d38bce1a544cf83caa3a307841b651cfa10e02b28e6c55f0aca46e28e5c5e50abe17542b1853b090a101a8e4c5350169471e4ca8406979f2fac5e781b117fd0a766008c05053a2ec28e2c06b00ce0c1a8e1c3ef09f5470623a840698db14d420346d78dae15aa633cc6d18ce11845df51bf84d608d28dec55f0ac246ee03980710b8146e6136822aa36f03b40fd505f8222417a871c63521c546d62ed85e30cc946ce8d98da70322) (ReplayFast.packedGroup 6 0xe2c2fc861d0d4e00f401f893b0b020e9c807451187c2187401f803b1eb600f473f85830c22224c448847b11290ae601e803f057211742c186111135036e02180da89ab13541f0803b007e3d6c47b84fb0a5614d429b86891f0e24c44918909088e39f430e8623129214444a1454da16213ea26ac4d5007e00ec7ad87f51ce20f8446b915311c61e0c31188df0a371ac4288c5af0d7513561f086a70fea39c41d386e885730ae444b449d807600fc7ad447b888e14b473e44738ab62d3a1f0c3e1007e00ec47b84fb0a6e1a5c42c894f07260cec467443d874a44c215cc2b9126d104e1bb917487c301a401f803b0d5e00f403584fb0d7e1a5c75043db9b3e2a9c6b7435f8cee1ec21adc8f30c1a23ea164c8dd0c1a23aa133c07f01ae3f6c8c24247809a01242f685e105d508d621b8b5e845f05cc19190ea83fb0eb41cf8ac683cb0a8c7b741e38d561a0a0eec38713b1015606780551859033e2a9808b80160fbc34984f680ab016400580df01b208bc02a90531756055411a8bc7176e091c5df83e10b0e022c5d78f071762041c0d580cf08261cd482240cf848e2efc2808bc28117037c02a822f20a605545e380d9175608d45db8247177e161c067804920be022a067c00b0abe158401e80cf1269022e02a80df045e03645d58235176e414c0aa8bc7048e2efc2c385e70d2a15845d8836d059a0d6c04540cf8ad22ed2045cbbd05ae079202ac22f01ce035416485110092022c11a8c4100aa077406781e307a6317a0eec5650abe313c6198f8317ce417414a90a6819f039c1648bf3045e144411a8c4101aa179c34a8c0b06da06140678a7518bd033e045835e80ab039c1648565045e157c6278c330a2208d462081fd009200e40458ef30202015406a85e70d2a1d2c3a8872904ce2fcc1ed8c5f05ae077406580cf0a9a0db47eb42678072099c3c78be317ce0cbc08e43db80aa015c06a834320050d7e16b847a859308bc0aa8f68848f1274123429d8d4e0c541af42478ac2158c85741e383c60b5c065415588820552117c0e518a5055e08281ad1d79002e634800b048e3da209dc0ef23f901060d48eb880170104005819b00821c6c005819f178901063498c690e4210f427c855f0ac6101c38d80410276055c5e4822f1d6e412a117cc69087a002c0aa8bb904ee0f6c5dd41578e361c84634843d008205545fc8c870abe15840ab85c11ec6093c018800b0dae054c2af856318d210f42038561045e01143848427097e37fc398422f98720f6c61d415798d210f42af856309a2101a09dc4d5237901062af856318d21c8421e840709a61a1c8eb8157190e1a4c6348721087a13e42af8563080e1c6c00586870ac204ec5e38bb9132e10d402480b700821b0438c8eb706a61de209dcc4500161c6c36b8c8702a6157c2b18c690e4210f4203845b0d2613e401f85610aca00c409d90411cda199c2f2870315d622f414a80a3214601f404082c91de6049c085822f05390b262af856500c60124115851a82af321c38d855f0ac24754164804b009e48044258847107a2fbc23985010b3e055c5df42c98d2631a4390843d09f21a1c87786c082af47540058c8702a6157c2b18c690e4210f4203845b0d2613e438d85610062037c09d90411cda199c2f2870315d622f414a80a321464734040851b05aa0b2209dc00b01be054c634803f0212055c3c7813b00fa06a438849978bce177417682e50abe15845e38bab176e0afc4cb89990b3a13444cd4bc989a240ea5e0c2771e5d1c86390800a903f122c2a742c9982a15846078c0117d600d412e8043059213fc2808e6d18111e3e025919c8e9f10c425c8f530a311cc662c83db18951c860f685588e3731a400581ed2382156238ccbab17862ebc5df82d50a022ec4060c1ab01811b5e07280df1771199e8ed8c6f086a31ca32fc15302922fd228dc51b20862f745ed8bd317562f345eb843502a6097406f8c108bcb011c0228c3e8a3700d40188bb48a23039c5ec447b83d2032a239cc8520c231ca060c1072091002e00580c118590a6e13b8eb6818331a42a980c0848f157c2b1843f18d9030606081d317bd03065ef8731236d010624e8dfe801731a40058041048e31a4060829b240a13d40ae84730d0e157c2b092031ed111ce2ea85e50abe158c203848501e615842458dff0d0e17742f386631fce19a4645804d2402212c41e81d520aa103c35f8c5d23d2207a14dc43f1ed10306634855f0ac60302123c561091637fc01f855f0ac6308c2478c25087a11cc8e084071766116c851871315ee1e3c6138427048e2fb4280814d0a35091e05b804b021239bc05fc1db1f6d01060058c69008202fc61182470abe158c21b840708b61584736804f0d2630942888c2717da10c414d89951f061c645ff429b88b617942ea8bb3090a428c27a871322e62f92123cc230ac2126c6ff40bf98d2157c2b180bf018310f4203874f1ed102fe6348561241602dc2ee85e50abe12ac4f885e50bba02dc255855f0ac631a405f843f080e030412385350e61091e634843f0abe15842e088390ac6101c2cd85e51e5e41dc32f91cb0a56199a060c0b70bba179c13a826b189630fc17282bf132102fe05b85dd0bca02fc2558c730bba157c2ea8561048d02fe2b0920a8083002c05b8c690bba17942af85d50ac2102405f80410182))) (q (q (ReplayFast.packedGroup 6 0x1d6602182bf006e2224216814d0e12094c12c8df286730ce407980f901f603b40e5884710d20f441e68b7706ca3a2c172875922863a62434c1cb108e0ce407c80fb165a19ac3ba8868857f334c7288e131a42393c14f848f057e2a12444ccdd1a4e386c730829f057e2a0a434c17b0052468c7454339867224540e583cd22463e6219cc01510d2469c1aa8339110b1a2c35f48698396218e03081fa90b308ec42048478c6244da348c0150d220c8c19082870dfd21063da88339dee3cb2125c24b155a3cc2415c55b0d3e0c4c3f348239e0a06f40da8d7a903b0534280848f0e9d205e0778fc88e9b00d43a647e58d4a2d4a3f1c6cb23191cd631987348e6317ac39847218be61c820abc18102ad031e25780c68f8f1b4c7c8479f874e47aa22bc6250f3d00260a3800880bb115c02e444b89c2112a3c7c15f0d85174636585d08e9742f46fa4735889e36e2398c5db1ef11c8630d8f34896b187c25a471b8d921f8a08ec6cb119900662fb91248013040c08e400788c2002438980a3000e003c00c4719854a429a1c8c39113690d6e1c6835a8e231acc33846e7802a1014274830b08a202a424346d789be141c0e0878b0f39199e6cc8d2b036237ba306cd99036e34aa2d8c1ab1b3112a627284a8899f174c2ec84aa896314cc78a44a9809e012c35985168173111425880b9092511fe5fd8c6b04ea13043048633089e450423f80f507de002c7858f21060d127625484a50bdd0f9e7a187e4840f182437488a50ac205f475d8a4d0036081c1f3865887c3005459f415781b2055a1adc387071625c219dc10320e50ae62309070851f162448284908427005434486bb216209dc59440c9819219041e08f768407390468e848f1c89076630f87b90f1612bc4e240c7888a187c24840c385820afc707406d9a2e344415e8d1c80d713a40bc406982b6460a033c1d91ea9017614780c7013900fe101822c807b18142db857e807700540258e928073037424780c28037182431784cf0b62198a00cc03708c210ac59240178a86106200ac01b0572005400c88a6802b0ae4033801b00d200ec01c8017002a00f41e4801910d220ac0fd8177222100661bb8018807b151c00d8019042622b200dc9110675006619d803b007a3a2c1f088fb003200e401e83730556227a00cc33b00ba0f8401f8f9500322524305801a80bb0ae48e2401b87c2017200cc3e1057222dc17986450572019c035830d07c2084c4a786af1276191415c801900d601b41ad85c10c6e263c1f08213129e150c1f08213129e006c036853f08310d6e1f088eb00d60ae400c8245116e084c4a7911f1286167411d8e0886770d6c1f083870f8e019c15c833b0939160e34e91568a2306d40de8d6c86b70d6c1098547119d0d6e19d88c70572228c179806700d60c3400a80cb10c60d6c45f80bb1a310d6e1098543119d0cee1f0833b11960174305851086770f841c3805d0c161f1a164cccb054237e2162c23b0f69084e15c806700d60b14186911d05920d6410986d705e60eac15c806700d60b1418686670c1a1b8c01e803f079637dc711833b0fb60d6c1b9889686b717cc2b4913a86770b24738837306750b2610986d705e60eac15c806700d60b14186862b05921b8c01e803f0e2224442c1835b111a0f2c4688df71c461b9c2b48fc08e230ae4033806b058a0c3488e871111120e1440b471180ce01ac034806d07120e0c41146d78572019c03582c5061a199c01e86d711f2244463a88c70706226a36bc2c50b060dcc44d46838be60eac3158f351de23c3a333c667058a0ae4033803d00d61a0c1868df88d070b24162894905e6084a333c2c9058a252410982f305920b1415c8067007601ac1868d4b0cce0cbc46546678572019c03582c5061a00ec10982c9129246b4371803d1d160f2a303c4631c510b1616482130756199c13d862b05de181c6c188090eb60b1449e8233114a250c11d88ea8c0f0b2435388eb0d461a9c33382950572181c75188de8ccf0b2449e889f0c1601721bcc6b10d75084e1bc82128b070ae4033849d80d61b5a1bcc2c9057222dc01d803d1d16229c1b98e191109084e16482b9116e228c10988b30c0e207415c838f110a0ae41bc9059050e229a109c6450572228c16488b70c1a22c4033803d00d60c3424e888504260bd46fc449d8572019c03586450dad0cee15c872111090b2647b82c90a6a0e3441942c98cce160c30e833b08f60b248ab853310810b2634d892b059221041ca88948677127401d803f1236172434e88c10e220cea333c7f51ce2127433386e711ae454c2c146678b06187415c88ab08f622ba2c1c2b90cce22cc3158683007600fc7ad8583123d1c4634b84fa8ccf1c4438c871b0ccd1c86373888a8e371c64034806700d601b48d547198e22244446247118c161c42374c62f21351a0e1c586e90d061c4636a805c8dd30e2c15c806700d6226c36bc30d22391a0e304860b112119de18984728ccf0e1c44445818c3a1932288c38b1111135630e8ef8859300f401f8f928573135416482b907c314dc47b42c9807e00ec7ad83e1007a237416488d71cfe117446a88e30c3a11ec46c42b989aa144415c838b0b01179617688e08b0711ec4964581807e24ec22e89488a2300f401f85810a2224ec7c9889e8a2314441c388c312220ddc479458187c2) (ReplayFast.packedGroup 6 0xc961f7901500160c92424c44f0c7212aa135c04d04d601ea0f1c31303c520fe35886be8c37188430f861b15a920ee26484c300f520de35885c09067283c4e883b3137d20c66d58db50c9236f2410c5db0ba647b2401c6b10b563b8a3ded087211205fa3cac6291dce3cb478786a7162d1e062688f368e370fa438d4757863642b238dcaab071a25fa069cfaf1b19009606980d1004a01c4122470780de0d5a373c32302e60da235ecd9508c232b2062c0c505f6458a0f3c1e71f6d19f6139826f0555152e0a68427212d11b607188f488230db4803869506461bfa1aed08d08c23fda182c55f0d310bc6136833684cb11cc5d0423d8d6216ac35e421f888e1724296835c84030994100405185e243ea002c4471cf9000e182867d1092000c002838d10990016002846d0822166c10f873b0c6201443518b5510121f0411e847f806a00dc2fd889088db11b401a8037071a2114418883721560ddc295847f105110462458035006e10442a585fb0d3615cc3de838d0f2a215c293853f1075152e49f854710e9104601a86a316aa20243e0856d047b0e34422421f88da240c2fd88930f7a39c448a88ff121624043118782800b11b41c6884d06fe20c2001c46d0bea000c3de8893070e0e34002884480a7087c37384f6800b0e2c40a88211d0220c2001c8490c8a00dc0058031006a00cc00280030da21abc48a8e151ec610fc6a88dfd19aa152c19a8e2d10063772001c00300a30e3442b40039ce243b4001859d11b50016738846d000a24543ec890b21da234a002c79508da166c00180051c2a014c5f4823d00a214fc480423d8a86149c45488bb06ee23ba029ce1511a6014629a84051cfe13dc27e84e9066a2c3a001ce710c3643b4001400592163c7c47389270a4e2462001c7951ce20014001805300a21a8c5aa87831b061e3438384110eae08f2236c71b0c0211b43bf852d0dbe1ff48ab84471e3a19d4290471b8c0211b43c0877b11261dfc78e838d109a3b2441d871b108920461a98eb68e3716dc47f469f995a337c2808cd88cfb0c141c6883e860b0fa4182456f874e45222a5c031006a00dc6fe907919a911a630584cb11123122182c469060a152c1828543129a21242b78947125e188c01880370f0620243e086df0d3e24e447389070bee19f4429469f8be622322b7c543129a188c351860b10b2312476e89390b360bf445a83ab1dce202445888e88a9714f44904469913a0e2442943059092244c44d83050ade2484474854b127216744a386c30a9624e42ae8031006e24544a683bb074e15c445a8841101218d481582330f821b7c39d889d120e17fc73d871b088a225423488c904f214ac25683550ab219ac82a90f28a97103c31287d9122a241c4a68445077615c445a88090dbe1e2c2a58491128e12b4302915a8ae30e9c796456f913623fa2a5c031006e11142fb84af08d10c1644d8913109200d401b8305128e15c449c85f30a9615ba2b8c8491226226c44f8305860a24e459688ff129a24844748527074e20ca182c3050a971ef473887950a4e2484459854b10f90c163618811006a00dc2b785710bfa17fc34f8907113a1aec464915f0d120d4c29a83050ed5226e42489130b36228c49c88ad10fa226c459c8e9116220247dd853f129922c601a80370f823cfc2b78be90be617f42ff88b5128e241c44e88af8c6a0bf48bb48ad914624e42cd8913109222b43de8e710f2a152e474852712421aac2a5894d074e4592456c59b102200d401b856f0be617f44a389070b7e16f4455c4d10a6a1564453c1f703f201ea451c59b0b6e227e4a3889f11d122862938ef70fa5227e4898849113e21f44508547129922864248913113e21f41d38fcf081e1504490489f8c4a00c41d2889f129a43b47e78809081e1b7c3dc89211df22274497861108923c7c48385f7095e3a2244fc53f1137248422b892e9133459c8644875921e21d429f891d08ae24a242cc5b705b50eee1dd885888db00c401b84470a5a11b2446c035006e16742b7484990920e2444c888d1c32250244bc611050e3ed41138e8121fd22560188037222509d681c82750be1224e01a803711231a6c2b9488d871a212200ac0151e95222600a91a68ed700543b546ff802a1bfa110c015044121a600a8e948ff300544504759802a2a52362c015217119ce00a8e8e8c0f00547ac44eb802a13aa1f5c01507d517c600a8c5a8ba300543624455802a1152228c01508a10c2e00a830a872b00547584339802a3a9a017c015005d01ee00a807a85cb1b4c0bd42bf8c561f920e5c1cb07320ce4174848302ba43cc039807100be035407680fb127a19cc0be866b1f6e211c2cd85af23ce45dc3ba86690bb617c4014824923460b941e483d106c61abc2a1853f0aa6433420f82bf072a17443038e3108c238aa303c4650c0d17466648cc708be33121cac8690ba20e543ac8aca8ba3299c1c6895c872b09ec1ca80bb0ba233a4586813316c90e565b0839513b91746313855d017617443fc8b0a90d32a6c5478a8314463f1455042bf86b221a415f875905de2a6c5118aa108ae2a7a3acca2b159e2b2422b8acc857f0afc3ac898d05de222a3acc8890a6614bc1778ade857f0afc3ac8d9308c232aa445c979130225f422b8952911314cc2978aa890d321a44bd838d154921a617783890385)) (q (ReplayFast.packedGroup 6 0x173e2e784ec8ca70bcc471412187720482050c6531bd101fe6928cdb00fe0282456c945115a356c0c38d3c929f44644ba838b13b1253622790c892932f445e74947991a30b40c38c16928b22b40c081991b7522b64568da69287185c15846499b3636143248d9492831924726493f9f960e24544493b9a1e123c701491986860d0471e433d9b1a360419e8d86919f246449d81ad119d24ee67e81ab19dd1bc637885ee923f27a425789f68a67247c299891f0a5e29ca306c60d1b750b5e16b8ec68c3318646e683d71c41243e6f781851b75242e487890a927324e46d38d7b0372375a49cc9391b5e06cc6b54939835e3e0249bcd4b1aba19246aa4935835a347a498ce651c72192473546d79a0a1b5c0d681ab19d9236646c88df19fe06c46b542c785e60b1a46fc1ad035633ca449c89311be06b40d58ce891bf34040db8d6c82af224c46f8157036e34022d8c5b11bdd030e8d780c2925f25cc5f4896e923335d468381b71b4502866ca8d550142336a470c8e11b5516c62d88dba8faf37a46aa81811b69030e3eb8dee80db030c03689191c4924b66a581811b5524ae6bc81bd1a1124a66e88d750372368a491c923124f065c0cd8c9e924732dc0d08d3e924316744c0490f830a067c487491f94ce14c4531491d86ea0e341c48a988f330d6c4c2838313651b9e4c986e70f31246e2f391ee92330b0c7034913808e010c6b947d78fae34ec0c18ca48ec31d847a6491186ea0e3452e490f833632ca485ccbf031e3692484ccab032a34d2483c9a306ee26ca482c96b12070e1c4ab40c3818601b2480c1950332335a035c08d00d523ee2ea85e705650916016824491f30a8c15485ee82ff0234085817e91ef17647d348f38ba6453246dc8f311b632740d38d4691eb104c16648f38336065c0cf8ca491b706940d08cbe88ab185c24243ed8f3e291c1d08a4e8577115425542af8bb20aba14bc02f06160fb2133c2970576099a072c8f301ca236a479c8db01d2038465e443386c61a621edc43307b523be2ed91968edf3b341048ec08daf33ec0d88d648ad30bcc50f442f808623ba1edc3db0dae33d40de8d5e806b00d42b4842f0edd23be02380451afd23ae68c8dab036e3612474d0751b55238e6e68d1903623612470cdcd0356361246fc8930356055a2d2c8231a3e375c0d88d8c800f118484680070e2616943b983f4824700cc09148dd81c6039c66042a7854e44ba328c0e70ca10d76215835c91ab342c660807f11a91cee06a80d7009201ea219c6d70e7606d40d98ce4885310cc73384291cb110ce21984251cbd236e46d80df01ce331a46dccb701c6372206bc8db01ae038c06e8c9481af32f406b8d0691b7037c07380d9192d23666d38d0b036e35ea46bcf6b0955194e69281b11b29194606c8d2482af34c46b6815719d1170e32985c30ca123566608d49014235ea20dc43f07c608d42d5841a91a736d46f481ab1b2918661ec83d51b9d15d62ba8618918b053c46248d1809e10dc03d48cf8362359a466c0351197096438448c98086310a463cd9b036234b2462c151028e35da461c14902a634ca443c2f505e6221a460c2df1fc91f0e01b8b248f4338341298e208f333eb401747618336326a35bc6b70a2d1cee6b18d9f036233e236bc6d7037606bc0dc8ce68daf0f6c0d681ab19d5028652c80a08d8b154c321446588ca1b14670845f19a91b1623084631cad11967298cdb08ca399231eccdf08c23952240cd19091e38ba164c63d05910f1e4f98be913210c7618d831d063f0fa44ec431d863626dc18e89db116e0c7c3fa8e710f850c7e18f85350d2e1a2c27c83330d7d0c7e18d89b7063a276c353882f116e272c300831f07163e1c4ba89d31f2a089c1fe803d0d8a275c1448ee90c3a3bc47be431f8636272c29689d0863b0c6c18e854313990c76460831b136e22dc18f868b06220c744c683c70c7e14fc4ad8143139e2744356813309be1cec28384090dae103c4eb82cd0bea187c2cc8b1304660b7c2cd8f3919e61d8424784808daf1ab409986d70ec7146c166473b8d160c443d0876316e51b5e26f840f08ae141c2cd87990e76114c76489ca863b0c7418d86d6824308ec20781208daf0adc4db85470a7e27444ad89cf01761ab409986d70812103c86182cc91830c6c4db88b7063a0c7c45f898d1e8a14fc2a382cd049a050c4e7895b047604cc6be48bf8c7e435a45bc31b117e26dc899831b117e26dc45b868b074e25444ed48bf916e1a2c45f895107360e744c548bf87360e844e443b58d4a26f21d7c3af076a0ec44c543af92aa0ebc4ac48b7916e0e7c1cd8958916f0c6c4ad83a5136d22ce19986f2916337bc0d38cc0915b37bc0c68d489153137c792917e8c5b07e4183429d88a23bba0b7c16f053903ee0b080fb07c10b2e26f8522843714c429689e28433042c77a4121817618b479c82cb0ec2173c8c440578296040c1958120801b002439487150ea2086c10c8057001a0282000c45f0856038c25c87930f221dcc45e80012109228e2189048913f1a5c27b409981260264173489d809e10ec14d489b82a6251209ec1110279225628081030a29222e445897a912733dc6ce81b11ac122463568fb8911b34e46cf8195196121f64dc89eb0766272a43ac16514bd215e35386a30d4a2c5a0c4c18903063502426c4310a3d) (ReplayFast.packedGroup 6 0xeac1798b1b0d4e2a3c55283090bf219fa317c4df0d4a18bc33c87af07122a1a3d7c4df0d4a18bc22489891b0519fe6288e748cf311247c28fb50732058c3d7462f87122a3c55145a1a2c213545bc8adb17220eac17986eb101220143dc84531e4646845b481630a6a3ed48a244d5a2c2453c8b0871d1f0a3ed41cc81630fc9006e1c68647071a006c18143798ade2c6a181c38515e509ee13d84490d960c0c33d867f1ce64592181c4490d963bb48a487b30cf23a1200dc38d040e0df426f86a509aa0de4297830315ae2b44224801b0b4220143e945a195621b2c229852902c6401c55c882b0b41006e56888b511722b5c322916100362b8c8bc862f074e2ae2317c6a51e5a210440488070f163cfc3cd8491092e149c283850301ba10d412b90cb1ee10c0e1d586cb09be1a943da844913123cb200dc62f003645dc18188aa8fc707543c047b595e22d742688d83100e20143468b151d4a20ac11d8b831fc22e0226ac207071a45841bc84d50e3a11243078a8a8e3b0e2455144d5a2c2088429786a509be1b2c2468afb15ca252c5b88d830c2e20140298ba110562c9a246c4490c1d0de6103838d22c2453c110c38515e1070620781c0840f0df41c68b9d16fe2e2431487e30636081c00a828d045e0f048758f8502ea2aa424682210c6a2d6458f84430ae2202438e851b173108865ce893317361f4c4048f3f0f7213542cd8221172a45641bc8b98891b2aa45ce8b6d0166027c58f83a719a1081e3f18b9d17121a945bf8adf1b0620243da8b1f07762e641038b9d15be0eac314851d151e2b7c5cd82f30f721d6c554830904f63cf42fc8c510f7e12346e948fd9f0a0c2471347b5973a1a9456f8d8310121ee45bf8b6d07121ed455482871f6a182c87f8fe5163e0eec4528b988fc70e1457a47b595da2e6a3b1c4d10c12121238ec40f0f163cfc24b8b210f69191e1c28afc80a714d473f840500a5183e26f8b5322a516863078ae0871f2bcc1c78aa485cf18ec173437d87d215141be459799c206846ad42c799a2392c0d18d4e848309042da90f884ff09fc1ce82c6896b0e4435f438187562aca1bec5470702165c1c68b6506fa0dd45a188fd1672137c583856f0a5e1684597437d97122dfc5a483a11e5a202479f837d1552182c17e902b1d7612d22d0c6350c1213448bb878120720bfc453459787020e341ba8b5b16722b145a18b0707761d8a25ac59b0a4e2e620e0c7b5058607021c0c547070112ce298917f0476223a140c40f0c4a1aa42ae84df08922bac3d987b10f163cfc3cd8497092212d429385030a0e191c25985a121961f8c52c871d050202f21c0cb5f0b2e2d141c08b928b2f165c1ba8b428b2f2dcc1c08b40841316ac104859696e717d41c08b3b1e062cc25afcb5f12192d961ba8b5a96bf0e341ba8b39169218a426f84490f062d4e73e8989900a114c0c98528844f089c8d4460f8c1e26225a8c63921f12d3e8ef86c2967f3a3478743f989ce0fe2594c52b0af92c9600a822f07822d644c9824708a126262028988962f037473b8fd283b317dc0ec4b0d881e0a3a585c59b11410d467ca84f506a12bae0b49106841310541044ad59202378a567c28d22b92b3631a888d85fa43922f0c52f000906262308b50830322340c48cb9030232822ecc5d90bc2198a4a0d13522e124a64a08e2684bf230c4628d4484ab095412f8e0a8d271a4c8e1800a844b08d411288d0845309bc11441b3836624a246bc6330b5e235a0ddcda71a1606ec6eb43d387b20f4c71341b3836606bc0d58d88836736b40d98d6692570c2c1fc802e836306c44958dd495973e7c7ef47f188921fc24a7c68909ed22c6458819b033e3382498c9311bde065c6ad43af875e253c4c64ac98d4a1a9c4de4aad8bea17e44c242cf859e2872555c0f71fbd2a9e8b48a92954318748aa8528929f0eac1d4896c87230d541c8491d923a253a54fc6890d752a6e44486ba902320445874285850a00ba260c10b22a10a8e26090b72282178c15190e49533213c3e54a9588921ebe3d79164951f3ed40f08f848f9f156c2f987ce9513182c7894a858bb217843344909921235e2541c63121c9199631a8f490cc906c654181b303623472541cd8b036a33c2180c2ff060201ea53ac3a1075628a22b7c6a70add0e461a9807a859f0e444c342c18bea3ca215ec2cf05b217ba0decf5f057a0b0468941b994ea06f40dc81bb19e506f667f81bd1ad529d668f8d8d036e36ba52fce4b1b3206f469546918d2a1a420b7c3b302dd296636591388cbb054c42642a78cba0a9a028c5f900a1293e0a38fc29237177448d48c3829e230a2ddc5bb0449291e3108faa944706a486d43e58abe0f92147c625051d287e6e28d810362344a288cd150a2233a40d98d009283250472341fd875207f24cbc39f230d2406480899693c738642eb49c59dd23bc42c045ad846a16b4736499b829e047a17cc2fb05f201ea4ccc3630799265e651819d1aa50896112900493234034327492192421c6a485d1b3121524b64968dcc931704146b54931834a067c6a440e981ba03a468c4831926e24c40c6883081c303840718e328d7b1af46c7402b8056101a1e3c3c7137525fe2fa85f713d125be0cd8197194d078e34e81e292ab3e340bd4945846a420c25548c7918e37c2377cd850366389a219c6ef0865))))) (q (q (q (ReplayFast.packedGroup 6 0x414446e842f11c2197e17b87088bd325fc4b1895d12d6258476482d50f6625b43dc85432242257a153c277109e0a9c75045e786123ed454c45dd874a3a0a2b1c5631dea16a22eac4fb0acb16a403585a08ac71d8444188d885af29cc53785e114cd06ce46782d70365147e1d089b6876b1a6c1bb851e86973ba41a583b488231d8444184108ac3265c1d0895a8abf29ac2578a668a77187431489f48a3f26dc7c489d889770e34884442386ee2732208c8d90282449c0a1440187a20da21cec00b00d106d61cc81b480a7185c02940ff8c4203fa180c60b0d21090631d824085ab14b47758f270cde111c33d914b0a41001e2158006857313fc511428f8da61042145c6a90515096606e881c8003068c0004155884e225207fc39d1d9d033e488896b01170ddc4ad400b8116154c00540bf94220ddc4e9400b8d0e1afc005869302be12b406786870abe17542b086bb0e1a166c0aa82771ec63b7426887f91096480441e8839106a1aa42078445051d002e343800b0d7d01568f085908017015434990350ac2159415c82d51e32002c05f80fe80172f5406b8259001600dc2008709060241345e14401986e0944623430184b2033c00580370e061c2445e8c79211a2f0a15cc5d50dc21a4c81a805511f6179c34a81e786da247202ac6870d76156415c91c90d26057c2ac86870d760ae48238bf9064e1754370903504b2179c14a82ad0a6a049c82788831022402c7f6891b03ce015407f8c370e9a311a15cc5dd0baa03d43c440ff8cbe03fa12cc00b085610b463c425382d625a20c4c271066d03fe613814d17d9033e29d8259019e002c1f786870bba179c34a85d50ac215942b186bb0d7e1b9c0af90350f42042c16a808b06ce180c47d85511f6e3c64644817901ae01f407f90f10c8a40e418091d30a7e424c1298bb3184a100460d82a10311094e00582b902a610b412942b983362f0a129cbd5001600dc384851f0f521ddc1298c4104a230ca129c00b07de1fcc25d8c6708c2123c5d540ff97aa035c81a800b006e17742af85d50ac219a407f8f63113a108c1298c23184e307c5f68dbf1191094e3d782530cbe002c01b85e90e121c4c15c8c788f5f066c5dc46e78a76033c37342b997860ae461a453b8d26096406785e70d2a0db47c1853b0a6a413a3d0c5e723c6096606785d50f1a1e842dc87af0a6a1a4c37088831f6e2524488425384b2094c61847af8b72033c4a3453b8d0e17742af85610d76156435f844102aa14ec55547a1819e16e48328b7a8f1b15041be47898cd246f23afc64111311996152902c83cb03d40f28ede8caf3aac33244a5950a45c2168c4a50c66128416886688a17144c2858f8c8c1f195c7cd433f91a610c46cb433d867a0cfc3074027804e18143048fe9207a19aa260c5e30bd6176c2604255861613e20c3cc19185e061c64741bb84aa1e820dac1bb036a06bc67f46f18da60d94378471d843224c2383c8f3055623dc765822c8dcf2eb45d981a117c91ade7ba8d0306462ada33fc60b0c62440407b87748cf3384448c8d8c8cef0f247a245b986fe05ea2d0c5b90b423522323cad51202350c0d18cba882f105c35b42dd85ba1272317c6e702ea00ba019c033006e3542307c3431c19180e8e883668b2f165c0d381a5194d15c62b88193034a34f22ffc2871edd170e86085a88b73065c0c58da68b5325bc66081a11a9116860c28d3c8ae3356c0c58dba8333352c6e681991c7113560de8e271c160b0c68c44718bb63a5a01ac25d00691166272851684bf230c12f441f957214c455a425f918a097c0a68d2e880310046f3842d1bb11006218842b1bb50f96218870884c3098471a82531c39098612b82611c090e3e1d386a70ebe40ba1c0c35b15190dfe2a0829686f30e841c0427b870a09ea189c9931ffd0c0e1ba893e83cb03d40f2847085c705741df42af80e21c1a14bc3e9002909ee1ba838d15dd09966ab8deb032a3372110c2ed0b85081e20f8296833b16e4200418389be2a8200dc01b030606740c38cae830736a40c18cc8803736746e58191196d00562a2854706fa0e3400d801521ee191a00ac01b06fa43dc1c6820706fa006c1e080150da609941108b7908920e3c31488af05c640ac17e8eaf21a6438c119859b11060abc3c48ec11db616a43c68b8e84430f0414684df04f614bc110844906d62c940b18b110a523a342b8427b8d4a137c1e0828d002a1b2c11084490c5245fc3d987b10f16438c1b58ab7164a05d4188830304f611cc2b78ae8860718141f284591e4109ee2b78b2284cb0e34181838d040e0df400d83c1051a137c13d826506d6058c3f88af107062a8a132c52f06f20dfc30b86a509be1b2c2468afb12962c9c2b8831300a60994403448d8c5212321bfc6290892183c5b8437996ba2e148a988070c2e245c57886a509be1b2c0298b150cee2e0213dc207071a0df400d8b4d07822e1430e8e7d088e2d8458a83a70a6a392a00dc38d040e0df400d827b151e0e24557427b8b4209ec295852f06fe2da42688da1151e0de21bfc52b0a5e137c547871d08921ebc5688ab90ae22014229852902c60de626887e306d61e04149908f200109ee2d0916109aa2de456d83ab06f22a9413d86030bfe2da41bf8b8a86f311247da816306f2149433d86fd1016360a2d0c5a10c5e2de456d8b910892) (q (ReplayFast.packedGroup 6 0xe3436981a909de021c27a816b03de06a42958099075a10446eb918b1dfa0d9440285a908a6463c8738acb070a0dbc80c8af4813307bc5ce8b9302ce160c3db87410bba2caa019cb75173a2abc2c184470065021e005853d0d663d7447f80690836145a019c09f1da100162958005006614fc2a385430132021c5068a0312d627dc26f917f0f621e6c4e386ad0266141c207851b142d021e04c8033000a150c2a3853f010e25844b1895d12be3b243d98f3f019e2564357851b0c7a0b144b34087813200cc00285430a7e14ac04389e10b22277c4ee87b109be1e6c4dc86ad0266141c207851b13c9021e04c8033000a14ac2a185470a7e163448a8e15010e146c2cd8f3b09ba13a40d5824884fb0ddc4e842498792081e566891c83571abc2c688bb0c7a06ac3ce87b3087623944fd89ef112226fa0d5c00b0c621b443ad8f3f078e3e84445860b150619fc3ba90670e9606aa0e0c16722362d220d9c681051506ae0d986d7017611846498c910356325205fc00b0da210ca04cc0330a8e021c2788564810f0b5c27d403380660014295817d0492021c28d845d013228745cf89e9141a284450b8a0313b2137c22385fd0c4614843d986fd22d609f44ce8acd13090266043851b08ba45b405f891d121a1a6c566885706f21d72043c00b02fa021c27286b31eb640dc7ae40878a36000c22e851d013228747b08b9f13d228345088a171406111c2fe862309be14843d987b10dfa1e2c79f87bf0f36202c787820712d615144fb840f092e149c0e088a90922141c06e8087017a167c21a91f4840f3a444e3409981321514103835b050e180c34b888506462c3c27d420786b2146c18e8fd50c06176c2f185ed05220a4c81c820689970e2c1c38987151e26d2147c7951e1e27ca04cc54f09960264147835a899705f42a7863309960d6428d831d1faa3e2c175919510ae058c1c58f1712f9132e1c58387130e26d47ea82ea887727fc5048ec913c900ce2918032883b264c31743b5871a4412147c60b050e0a3a1b7c1670a4a1f342238b68860f20042d24033800a05f401982498d661aec35f84e5030319bc7ad403380160014019817b02fa153c319891d0c16132c44682d12202033c1e781fd07b6371c0c04033800a153c12480050a9e00cc17f80998c66146c0148efd01321bcc27d868909d20fac35d8d03212645c204cc6c30a9a424c0858d03057500ce002838d06363e2c7ea81430a9e18cc18d851b0a56058c77e809b02f23bd4049917121261074335807300f20c1c04c839906de0ed45b68b7516d200cc5b743b583de10ec1c48aa686df29fc53d8a73006629ba17fc00b02fa0bfc7c583b5110a1d841578ede85ff178c423836a8493002c319817d0c160c041438a89111a0f4451c83690dfe0fac12442eb8016182c7da874b1f09092608584fa81330a3451c836f02f2340c04c82eb05fe09222c8c5430a7e27748bf89de8b07059c16591a10a4a111c5b1853d16d511ae0858d02818f059c43a4005800a031c2358a0b13ce28642a2854713ea3c0450d446b86fe031a133c37713ad031e129816b071a29f2019c6230fc9001601984f105ae00142c1854109e20b5c295897f035214742a280c70c3a0cfc1f989fb13c227bc8a98445095e20244028c7d0dbe1e2c3dc87d108d6124c1338f2287e73bfc16a89dc818f281450e89eb141e27e476486ed095e1ecc34d85911cc6394c6ca878b07e6031a2c1c03309e20b5c00285238a82005216bc6d10d5e24543378e1485830b5416089a502c63f1a002c03309e20b5c00284ff11fe1acc7ae866f05ca30bc6408c1901ce04dc02a8bfc800b14ac6e382a70a9e148c0bd88d911a6220c25385d50c3a160c00245d582f627ac50289db0d3e05942308db08a470a9c4bf852b0a46187419f83b51b8e14ac0b1810b1dea1c044fd89e10baa26fa16bc03309e20b5c47f86b31eba057c334817b0cde30bc0c28c188d0f12bc606466f8016057c7bd90988cd3002c3698f8d077d194e11b858a887732a46ba84611ae10b5e01982d702f6371c1e68939019d0b5e0198dc705ae0e3453f8b93165607bc80f42d7801613c4369854f1b8e18741da810b00523bf477a809b1a06035c09f838d05ae169405083d106c637b486486990862420435880790876000c12488c7143e095c3848153029a35ea2eac1330d790ed67c58fc7021a2c3c44240338066151c1da45838a4618741bb833e800b27444e58005139d0ed67ad8033002a13ec344852b0d7615142cd83b502c625fc291861d067e1c044fd89e113de454c7789120876b1a2435d8f5b0c0e148c1da887d124a0b5441943b58a4618742cd897f0dd6247440488050f721bec8b7891f076a160c05f85ab1f2a23d44d388a113510cfe50689e9000a280a153c96312ba25ac16a896c8067002c7ad85d509f61a2435d868f0d7e01a4274800b0b3617a432f8d030b4a026c0bd803304be09dc4bf86890d2e1a3c26e833f0a463c2431e86f1054e194a32fc25f11a6365c42687a50e4a197c08f87051315197e6a48d3d035634da31ecf090385148e50e89eb140a283c376869d0d3626d45098f95096f0e2c4c3433f8a561b8c30e854f067e058c77a8d03027e208c06b80a10dd6202440287b908a6160429189e10c7a12dc32f433f8016234c46c89391b2e0cfc80484a71fa2) (ReplayFast.packedGroup 6 0x42520e0c00b0f8d06ae005871082eb002c76f417380163c2a0b7c00b217905ae005914682af002c3be4155801642da09dc00b1f19024600580908247002c1df41198016073a08bc00b022d044e0058658821f002c28640ef801619c2072c00b0225038e005900881af002c56c40d1801611e205fc00b021d0286005850e813f002c3a54099801617ba03fc00b0d3101a62fa916e80731acc25a403382ce4682002c5350009009e1c58978803318245264005806614fc00c80050066009c1f7852b122a150c2cd854700d227a45068a0313b225ac88d89f708ae0b2c50b87b30a361b7c01c4069801600cc70a86d1000a151c03486af1d66245400c84ef09ea009c03f8b2d064a0ddc18e407f8a8e05ec48a859b04ce197c2f440198016001427784f500661b4401383ef0a561abc48a85431c2a22ec2a3863d1f1a3acc2cd843f082a0d3479d83110642430c00c82530c6231dc59682af017e0d8484180d10bde183c305888b05de055c48240198c3617a403f80bb013200644ef407f93760ee403f4099817600644f0845713c900662228019095e1dfc3c2849280ff26ec1a289f28073006450c40338066001401380390a7a15040d5817d00fe02644f489f7013e286204cc17d0132278450589ef013f12bc64040998a5602644f3897f07e501fe0bd89eb13b627e40b28687143500e601980270a5601fc01c89e9141a280c4ec84df11ca1bf44058a0d138e1a940b783b312d64594047c54513ed00e60028027006601fc2958039013e1514047827c813f153c071860b123900e627a807f0a5600e204cc2d504a500e604c83ef007215148ca83cd1c8e353c6eb8e491b5e3fec5d3865c81330fbc0bd8545007101fe50e837713b500ce0198005004e0fbc29585450a82105403f84cb0072146c04789fb137e27bc50483a70776103c0e183c11c85023e04789df169a2772047cf011dd6464c4dd40398072278450589fb13de09248a940398a7600e42e285f51cfa280201cceff07e627d2019c00509de00cc36980270a56021c01c808f13d22834501896b138e137c59b88e4811f13bc29586d3010e00e40478253013e3f1c1ad408f870e3f1c16089aa8073281450e89eb141e25b44e48ec90f621a341a789b51f6a12da019c52b000a009c27a80330a8a15040f0817502e600e403f808f083a0ff41ad82870c163e3c8318205110901fe50e8a0d140627dc4e384df0add00e620a81db03be078427a852b011e0264143829509ea097c0b981a9083a0c4c7c783fd0d16221410286bb055e404c87f8f7f1fbe174c06b88d500fe263c0fa82b70e861d1c5738af7109a396c01c8d2881330b3c29d835b067d023e0f0808e8067001401380331dfa1b4c27781ab010e2004072885904a6026415380a10b49039680a8b4f080d02866818323156e1adc1d78e2707b2375a04cc00b09de1b4c0438253054e13d4400825f03563bf4014852b13320d941e88eb30c821a843588e6d0006026407286c30852477c1578f19080e3f7c2178611093a1d2c46380d70142287a072c579202a184487f40998732058c87380e50d86477c1148f19080e15fc267813b059202644c289871cf225f2072c00b12fe166c2ba8bf1093a1d7c1ad82ed138a2872059c5db0bc6198a019c00b000a009c0148efd09de3e3436984f50356021c3588e6d00663e141ac831d156e3a2c7cc87c9075e409c137822b0bc617b439882db095603bc49482528067002c00284ef0da6021c7c686b11cda200400181ab004e00a427a83d11d163e6474c826f06aa00cc04f8859045500ce21784f51f323a2c1378efd204e190412f802906b20c7419386d304a60a9c214803306a22b2c04c813b01ae0aec50f88c70143040412b905b0e12356204cc429085e097c49b864901ca048c17b826102aa38ba019c00b085210bc873822b0ace100c2bd873b05ba287c05088c704ae04643848e1e804f00cc2a38026811f05cc7c28e8b1f321074189826f0381009e019853f000a02640f1800509de13d4019808f004e0a2c2c6808f8a8613d4047841102d61f5a047c4ef09ea02fc00580290d5e245470a88bb21ae3e342bc8a99217e023c7b68922804f002c31886d10cfe42cc0f280270165078e00281e3013305ec04c41e3801600140198543082a13bc27a86d107de14ac35789151c2a22ec7c68eb30b363cec190832321860abc0f1800b0da218c42c68edf051702fc3b041e38ac6150c0f18a491496025c162801883c71b1c1458a6114c628ec5158a6509be078a145c28b058a00641c98a42858b1dfc78e839314823b2451f428b8a860e4c51e42499da600620e0c3fd045506ae27780870a9d038e005817d0c662164071416b8abe29f2019c033000a026627a85a0806700cc002816b0131027e043854f10b2027a0b5c5231dfa05ec27a85a91596225c25d4099800a13d487385a8806700cc04c800509de002c0d4817d010e153c3198859123a182c071c4c505a22512019c38d000a13bc27a86d3013206a41f7852b0a36021c001854f10b2027c01981ef075a038c7e382fe81c739b46ef80291dfa20048739015080e097c48986c30cd6250403b8f192372205c6e08cb9199e3744071870880672dd45d185fd0065027e305809f098a3bf4203409f959a0c042004099871a02640d4817b03de07046d34099800a))) (q (ReplayFast.packedGroup 6 0x36a02cd069082a3464074848b20f9003e46885ad044900062a98e390aaa38cc0078d19000238b402d8d4b09e638dc6d0805904323bf4665846304b238bc21b908080b7154c71c85551c66003c68c81470206024a007c5551c66315c07681c9038642a4665848b05d203846a581470206003c717842500b6118c0d184b921be047a007c4a7215100060418d4b0206051c2aa8e3318ae029c00781c31996000402dc5531c71003e2aa8e330106352c0a38103014e019c2158037008603a425c805b0f261e4412787270ee6293c1fa83f1064e08440078df904620292053c48b215234642a98e390127024c052cccb00ae0922049c1a31fc64292041c5551c66019c1f780430216154c0e684f71c6e2c1410c802909ce05346818ccb1a3203a412c8e2f0106122c20c807305d1020e21580370972016c3c98791049e1dcc45e83f5014a159c1078295045637e2033c45b08c2011e8488cca804737342ac80231c6e38b40238082804737340a48023001a38dc21680671a3203640fa874715ee2be2033ce371b9a315c78384a11b56019c0608ccb09fe14040758e2f219e10e431d84a31106035c2eb405983be4602023c5410a7a13fc2aa8dcd0046011c02c80cb1b0a04dc04940478aaa37340068e39014e332c7ec80471a32352c06c906e814f15546e68023001a0b3a023c023008e3f646d58d1901b204dc02a8d848107011c6d580831c5e109c28080c08127011c6d540679c72054c006802301be07d43a280671c5a1c943a1872d218e352c02a8d85020e04dc83984ff1c5e020e24d841480cf10b43aa4047808e07841e9404780ce361471b81530106011c011800d03da204c2ac8f071a3203640fa87450e9222f439280091a96057c3dd8df91d5a38ec1f080f719960b248ff40679c6e020c0238023001a315c03387691c4e13fc04988b7021e38bc213839d1c6e008c00681d71a32036444d409383b6255a041c3270106011c0498d850de63e743b440939c4e011c3798d4b0046003408180930faa04d427f83431c1638dc19d8c3d1c5e38b42c78e6c8127352c011872f0e4a1c12041c327008e00343798d4b00ce36140a780230e0a1c943a291f31c663c1c68c80d903e9008e0cf8e38801b07b462b81a900462384471800d01c611ac493400d83da008c4718d8511c23c1c71980cd0352024c13a86ef18aa31440848ccb1a063bf4080810b1a96029c0a18e3b13361ca4041845b08c238b4813800c814f07b401188e111c63614681810b1a9604040d48f071c6603340498275008645ea006c1431c76093c6658df905920cbc128800d1c16159c16f82452029020e38a8777014e12e425e80a30532187c041870a8287097412b8df91182382a084c02303da051447140e781c6332a066c4311c6d010607380df01b238cc665903f1a31008e06685130d7e008c02040cd804606a40a140cb885a109c7168e2f07c63f32023c1ed0c31008e0d481ed004604040848111125a36ac0d681af1a32389c13a80cd0942129c7198e2f008e0a3c79d81411a9638dc03780cb05be06ec83d428f9c6e10c40848d4b02020a3a066c1111b5606b468c81ed021224b46a58101004638dc0d480cd00de03c4719843102820a3e27f851484eb035407380cd094238ca0a2c1a918ae038a02bc0570aaa38ca02bc15902ba05840a28e371a9638846c280570e561eac426425b8206096c19687388493073474d40db828e040c06d811f049e1cac46887ab15f238b20bfcf8502fd06060c088fe8453154c15d41818d6600640be86bf09ca021c27286b30301021e2a08086803309242a0824903ca0bdc14785bd0b7e166c26880190a7205f400a84d1045209d4453800484eb212c41c885b114220f2124c17d05ee079412486b30a9e08a6304844f0c6631ac04882291d3d092612484e504e9092629a860909a200643f5817d05fe092439a42ff83ca153a13ac2f7051e05f435f866f1329079626882f70c6245dc13a817d03ca156213ac6af0c6245dc17b86090a8e09d407a886285ef134429a87810ec62a1407c82f70a8e3aa470a42f789a214d48008fef0c12445c3c080190a720bdc02684a90a9e005482a8827109620e442d82c5077620f217bc4d10a6a3fbc30491170f020a3c2de85bf114e09d4359854e85c7271c50e8a0313ee0eec50b4005800a1562147c78122be13442ec85350ec61824331863505c60a3c8fd86c285c703d4332428f89a200648af86090cc618d42ec85350ec603d435d88ff0f0207b45fd82ed1e5614e480e834d221a3aa400a8da11f6a0a14486828f227e2032159cd13068233ca068c61701a20aca00bc53f002d0b760bd88d884eb37842aa82750cc5099e2a9826681cb03940a142db85b62da470c8a9d0712277a16dc38d13bd0b16162898c850b3fe414242d79d523fc435f42c586ee4092142c379058905961448284818f05944ed80c716950b464ed839b13910b3e06f889a858b2aec1cd8ac68583166c89042bd8d6613ac09d42bb8a6e099a038c07104da4642153c5c30b410a8e1bb89ce853b0e2c4a9428b8d522c32089cacf022509f63f68a0884cf1544002400b8016142a130c00b1ff9079600581e484bf002c260425380160b8a124c00b054508a600588f8840b002c54441e380160af20efc00b12a904560058114839f002c14e41c38016) (q (ReplayFast.packedGroup 6 0x2400f800d0092013417082ed02f2028c439855110e202c4025807902d221aa058c05d00c2018c02f8065014a220443886a5015e21fc2fa84ad010102be02e80830012148c43d40ad854e24c2006c00d19120784006c555001a017400480a5071a21fa052c5230011003600680090f1a14dc00dc05d010621ec004805f003a018c7f580ad061e217417a801a801b00241bf800d07320174030805f00c60194440805d010621ec30e84ad0012462c40487b91dca21747da88650726386443f400d80ba020c1e2807910f60034430405d814a007400f81a902f20172053c88506090296030805f0569012e027804b1b6e36cc2808d68814700242988872810700241c6808281270024433887910e221bc43084b310e5020e004806100be020c1bf81fa8107020c644809186fe0022041c93d001201741bf887e810318744c8407d88a613b203cc3c3048e20840b540219c8e123c72140098012215470c800910aa017c00e802100c6206c05686db045624f418782c880bb012c02488d88013018402f801f003a0124025806300ba214403c881303f60e1c412800907b605dc7c2881b061e0bd42884009801201e41e6807919120174428807910260e1c412805f00c207ec024804b00c63ed440d830f05ea224a03cc05d0012214442d807d058a0eac03c81631086462c40284a908a620f427684490a8a20e203ec07902c60ddc417884300ba2144004885b009a032441c84490306150441e407986ee20bc02e8851070e20947da912d00cf0c2402c800080bb013c02e88430012216c311806710723ccc41a853d08f620f2033c00910b63c0400c883480bb1ba4425400980120ddc417400d8c8a017c03182b705e60032004c54310721abc024863d0a8e204c05d8008808b02ec022405b85de260a02cc2f30589015e18e80ee80ab26fc29689b8808f104c023827b13b1011e13d838706ee268a022caed07ce187c22284af0925010e7f986ba80830eb458440379bae24d46d7403581220172008c3090001003e27c84fd153e2f04858400980c20194031805f0012473c14a801d015e003c68d804f1a460134689804b19e62f8401a83271c3200dc42a8377105e3ed42ff8f8523f2342c0a483d900020a9468680110e9a1944068846f02260b6476a4037806a0c9c030806500c6017c00491cf052a0074057800f1a36013c691804d1a26012c679803719c60cd40088d0d0082342c0a4819f0e9a34ac23b8650808300dc671803500c20194031805f0012473c00e80af001e346c29a8d2b032633fc8fc817e806f00d4030806500c6017c00491cf001e346c0cb818b1a1633fc8fc8f850f7900d60308063001e0d5c68d40099932003c68d806100c63d3c0078d1b009a344c00f800919c62c3c19a8d0d23e200dc3a94009809633cc01a80090e5600de3d5804f1a46012c679854b1a5100d60d181951a56154c685402387aa0002007c04f1a460044011800f009a012c1598cf30296018402f81fb035234a43d1813880470f5c6854011884e34a2007c04b19e6013c69185011a5100361868000800f01147704001800236140038e3702a637340a8800d1a95001e0038e36801b07447db40078002361400380551a95001e0078e390002361408d800702b6008c6e685590332003402080cb1d7a41bc0828010804700046c2800702b6003c71c855503a238cc21880231b56010c83640238aaa38cc0008d8503a2001c09e80370a7a011a003c00f1c72008c8638dab000e00d2023d0a901d1001e00080071b0900de0008d851f4613fc0e381590222003c71c85550b4e14f471990a909021d3c22d8463008d00d6007811b000236146e685590332010406580350f4e1d1a011c11b001e00046c287250e8a008c6e68199008200d2011ce210046332c39587ab213e38ec3948751000236140ac80f3006e015c220875904d6093c1388e0b1bf2011419682171d8a08542b38e2d052a11d40584057800236140ac872b0f5638cc21881d10a32010e27f8140806f38840118ccb0002361462b85551c66046407440238e561eac84f87250e8a1ca438a8023006e037c2aa8dcc806f38ec220800f1c72068c0008d85006a37343ac800704e236ac6fc82a120ad00d600681f480471cac3d587290e2a003c71c80011b0a38cc2ac843108c6056428c846d002313fc474400f800236140258228800f04440e38f968003000401180070aa238ca003ce370862001c68c80011b9a003401182bb009e38bc28080112091001e000802300920aea000c5530aaa38cc62b800101d203840e980e6800315540008e391c6e015c6a580071c6610c40a68dab020e04b462b9049035223ac007846301cd003e21885190f4a22f43a7848b1fb24344665807d0322028a003ce33086205346d584ff0a0238bc0078ccb01c20644040846301461c3c38b8ae70f2e016425c84bd1c5a122c1ae800707be40cc71d400f8a0238bc27f815d1b5604b4079909d1a3203a4475803508b6117c05a800f1c5900d62808e2f09fe10c40a6815d00862c5c24584151c5a016c19c8e3b006a37e401b826304ae388470583350edd00de021814d006e0f9202dc079049e10641ef87c280af00046d58e39031a051c08385551c66047c391872915ce1c5471b84310a2a13fc2808e2f00b238b422f846d199603cc84e80e900ae) (ReplayFast.packedGroup 6 0x4e2017c08121da25cc369861d0d421a8c4e1854913763ad425783ab13720b1470c8617138e17d401740818716044c040808f87d2280a040c295021e0fa409b828d0102022c1e08a0d06d6058c0c18449011d04de040808b0c3a04dc40487b91dca0dcc4ec8539139612bc2a289cc82830a540874137822604d6876813c8103044c1f480810716280a040c38b075a187476b813706e604cc1c1880b0e7e201c3cd868d0bf20bd4352808107d206a409a859b0dc626cc4ec831d1f16058c2ee83d706920e3c11986810a0e3ef40a08b5113ed04de1f4813682830d241c58587142d04de1c589c68227044c09ac5f905ea0a542c083730fbe1f743ed877b08a639c48768135026e26dc4df8b551d0e112433d86a30a5614a41c589c302c6271c31d87571006268419889c0826f17e417a85810fb639c48768137075a022c09c813da2a626f209cc549137504de2fc82f50b021f6c738918a826b17e417a85810fb639c45c682c4825f151c02840fd81ce03f42ac40d7823e3e141cc80d710120d2a06bc7b90f82047c44b89fd0be63e141cc861d137a04bc70c8a030d363e2406b80690c9a15b42b582ed041a117c74e82da81af225c4fe869b1f6a058c369859d13fe18ec358821d0276045c26e80d705b6087c4fd412f823e0a1c7c2831b0dc6267a08fc11f0546280a08fc9cf1c320dcc4bd411b8aae039a089c59b11fd0446274832300fd026688a90f280e30a1c87f90d900e208b2017c28d045e0f0431d8243005e0262081c1670ec9015e4d18057139d02e627c902309f9000e2a18003059a090435789510da2116c29f89150a12039428d85ab01e2039c2ac80b92116294c52a8a5714b600048ee82f514ba386451040f18d7e116c2a9855502c201842329023020502e6073855909b603c416e404381e63aa2001c1130c02010c2c2863f0d5e1b641cc89510a7e000c4788b0114a62cc459d86ab0c4a14b435f8915069a166c08d8111202e1ff43fd87f50d021384271878b1e7e1a3478e80b90b16194c2c48347234208e4205812f02da1bd208dc52d0c0219d434d88e5167a1ecc59687b922422d02089c113008614fc5a141138b0a1b1435780e70afa3d9470a86bb22521562021c6af12a2044c27f86af0b0a010c36880e5081e364408d8a55011614bc0048e5c823704cc3e28b0282271abc36884ff01ca044c5998a5102f627340b38d6a82331edc3a0843c822729440998afe822312c44e7410f8c8a0bd40084105820a043c2a08104821f0df41624105821e2b1c08283cf02222b141c682c4822324f43708ac30c2a2a04184837a821f043c2a18abc821f14fc48a859b15822afc2a38a2908ae19dc166410583fa29d2062c641018904060738558819f11c406f91b4811704044b483e912d6022c3fa8e7100a2033c4b641018202146c4b3410187d225ac04587f51ce201444b691951e1d033e87689588117240c14e808b019e257444b89650d3617244b140cf80a225b436a8101020a25941c58905019e254c3698617050e043c4af844f02aa07046e18969058a1a0c4b3410f92ca17ec34d852b0da60c6c7da89650212083408781ab12c1043e0b1861700a225b43e98809100a1f04229857307de043c243844309da258a087c06b09ed04261438fb51d1608643364105853a3a0448141018daa0e2c7c3890312a6259444b80ce81f71acc07d88fe81af00bc06b40518a86014407bc3e9019d014602880f703ca25a470a86af0c7a22ec2f380cb85e60002028c95f01ee14fc0f289690c3e0fa44b585f512c61124080852b0d5e258448a859b0da2058c0bd8029022e13b431e802f01961ecc04687b90c960144256845512a5040e33784f8820314fc4b0891512be0fa44b5810122fe258a080c59b0f661bf479f87ff0a4e3e1c4b385ab12c903de4ae80f70a7e258207dc4e51eba19bc7ce40f792be24542cd896307d225ac30086ed1d921a6c3d989650f722cb4890896880130024114400f8012003a002c009000903be004826681d700240b240e980120af2073c009057500e6004803881c3002425a40df801203ea06dc00904a9014e004805281a3002445340cd801243ba065c0091255032600488108183002454d40b580120e42058c00905f102be00481ce814b002441d40a380122f02049c00908d1024600482128107002414d407b8012222203cc0090ed50196004886880c700243fc4061801241da02fc0090ce501760048606809f00241f5404d801217c2024c0090ba100be0048450803f0024185401d80123ada00dc009005d003603d80098952003402e80830012018402f804f009a012403180650036024443d880f10e2220437c854310f221cc4378281081e21ac03c809310c2219c43f823b1c32385c18688871275006e004837f0952003402e80830012013c024887b10e21874352801b10de21cc37285e1101221b43dc8849129a239c43c88610e4221da00dc4a90dc6207a006c06100be02440fd85510122003400f801d02f2006a025c4bf0a9d003602e80af014a21fc02580a3001a1be42a18092801b02bc05280a300ba012c430800d009a01240de80b08147017443f85f500c2017c03180650a7e14f4440887310de028c77f404b80ba029443f80af00c2017c031806510e6028c025853f0a7a22048d8886e80970174052887f003a)))) (q (q (ReplayFast.packedGroup 6 0x7ec07684a50a9d016629586bf1fe21b0c2be8661000a03e40ae807a8043008468f4027804e00644c14027804e261c02c854312f1016601389870916016402e87d90b362c742a3888a80bb016401389870916151c03f86b500b901fe490888a80bb009c4c38539130a19141bb89751e12016a02cc0270a7e261a013c0270fb2166c4738b1d12f226044508f1f12f5009e29c89850e36156c00c8983155a02a4013844900fe0174162810f00b2202413c811c80ff14e448e405d8152112400c8983051a01663698387005e0c6c0d5814912f5009e38d8539130a1a6c2ad80191306205440c80a90d9614d44bc80db100a202c229873f123a009c4bd84df0d4a1f9c1888059056e0a3455b854506da0e644b9808b02c60c6418b85dd026613b422581f3038a113437b4059803214d438d8539130a1a6c4c180a901b6201448e802712f61a942ad86cb09be1f9c18888091e7e01644c08921125d016616280190a6a009c4bd86d30152260c29c80db100a114c4048aad0d6218e403f805900ba0eac0b185cf148d036e8a9853d12f502fe2ce89c4815325f41c585391419007e1fc86171e36007c14480eb024e036a00fc6171e360ab41588223015202ac00f8078805f00bc05f893d1362000c29c89a4817f241c012c13d028a04f401289b5135600bc4d38147136217d48d8852b017e1a2c34b87ad113e2684334815f07de1014353912b135a2d542cd869b18c502fe4d58147136200944da802f134e02fc162828d0da611240d589a902930edc0c14147803204f601789a5000626c409e802f134a000c4d889ab134e112401289b50c523c0473e8b29136502fe4d5802f134e00944da83e9136602fc8d889b1089218a473e813d830226a205fc3e9136626ac29689a50a5600944da802f134e11241d58eb5101220143dc8453017e26c47d4859b0fb226b42ce89af0d6204443608b0f09f2137486a805c817f26ac1f489b30a5a04f2017c009004a26d405f89b1005e26cc0408e1912e100be0a389a3017e26c401289b513561b240a4802f0a5a269425f88e7135a156c0a589a90d4a137c8a988070fd20c440a783ef0a8a23bc23e836d00d6086427d414f804a26d405f89b11356052c4d4915310121f040a4802f0a5a269447389ad028e268c80889af0c7205cc1ad414b93560524017852d134a051c4d180bf004d052605f89b1004a26d44d5869b135a239c16a89a4805f02fc4d88025136a00bc8ab4147817e26c401289b506ee26cc0408feb12e104f600c89a4817f26ac01289b50afa26cc28d89af0c4600640c089a508f626a2012c0bf1362150c00189a50292184c4d986af134e051c045853f1352385448a83f913560d342cd845706ee26bc4d18637027a22ec31e8025057226820a4c0bf1362150c00185351349051e0d4812e817f1b4459686af0012006435f80bf0171051629c89b2828727a40018a18827b1664819859480ef01d403b88370f1d016e184800100b30b1402c805a80e705845a3400f80e6003a09cc14b04b504de3718560806b05bc01a413586fe12ea088c6d30221048671e83291bf503c619e8678818f36bc0c58d4e816333440d08d4e805b00b42eb80b11f7e03c407189e30da2304c63080c7075a2442078c02d0162175c7df878c816300b40f488ed01c500b66dd818f19c1005e0168016810f0abc0fd40278da61acc27281ab1f3a2c14088813b0cd21de4587840507fe01d420b85c12255003605882830c2e250c15680ab04460032001c00907d2000c0788a1d004e04d4090845b141e153c29684e5160a021c36982e5018e304a090ca1d0bee15045078a050a5a3b243d986df0f7242d41f784f705822a7a078c027026a03c435980091f3a1504087880902423edc09b41218d66111430f85f70f161ee40ec849122de177c204859b08b22a5c2a0839c81e30fa4013813501e2280c3e987ed1012285c3dc86b103b218ec09040f1804e3c0409a80f10d6209f44fd40f19e0227ec78087d30fda202450487b900d2166c30f84450f1612442048b130241000e0018914817f02fc58740038bee009c2cd912100060fa430f81350a7e1f6c3c287dd08a61f7c76d859b0d5e1b442228a030a4e285c2d585b30b6a12442498409016e151c0978a0d01ca03c46f288df09d9048657682c4808b0484099840f0365000e01386af0a8e022c0228377058a18f40014137960a37fc22c4027804e27dc321802713ee1b140734027826a27bc16a89f9004e14fc4f640279d921bb43d9869d0d361b7c4d389f108ce0fbc7ca8026826b12b425781370daa04d44fc85470a7e27bc29680050aa612b400289ed011626ec7d789d4826b12bc09b8135070e269a09ac4af026e04d44f686b309ca04ec2114137895e12b44fb86c5020104d6257861d08f627ba017c7f50df639c4017410fa1da02044b9810f136e0ddc09b410f810243b44b9802f08a62e34162813513762c6404583c1137e3e1474389a10a560e1c7f589c6805f43b404087dd005e25cc08782c51ba617d409bce19138d043e8768137027a02044b98287005e1f743c3861d1e4e1a8c4e1810f0c3a0f042a489bf137611242488493081202dc81482e70b36088209ac1350c3a43a42a4808a805f00bc09bd0ed0a3e462a017c02f0c3a043e874808a805f43b430e8783137a43b43ee802f16aa) (q (ReplayFast.packedGroup 6 0x3e8c7a28029049a01ea01ec5430a7e00b401b8f45007a040407980911f46440c014824d1d5201ea048c03d020203cc0048f450da2079488182e91d5220c485090f50122170435780a683cb00dc045403d8aaa002c2aa8009006e01444878193033e369a005c54701ce00dc0058050806f14fc0048543035200b47a281e5006e200452f855503da28e48818efd049a1354210803d039e01041d2802083db14fc2a181a9005a05ec0f2402d805a3d1c07340598a8e016201fc67d007d07a65c38add16fa01145cb4037860e00da0f3c5311461079601b8faf03710786005803681df272c1c680ee808b08ec313804481f303e4761415382a6283a0efc15707a1054e1c681528023071c008406b80d613e20eecff501c1076e04081ac803b0fa400e41d987d21e6201dc3e9007502ce1f480b282870fa40a141d787d2104a023c3e9008d07561f482e2826b0fa409a41d387d225fa0e8c3e90701073e1f4841e83930fa488541c787d23db20e2c3e910a507061f48b06837b0fa458f41bb87d22b7a0dbc3e914dd06d61f48ada83670fa453541b187d228da0d7c3e9141906b61f4898483470fa44e341a187d2285a0ccc3e913ed065e1f489e8832b0fa450c418f87d229ca0c5c3e914fd06261f48a1c82ff0fa455c417d87d22caa0bbc3e914b905d61f48a7a82df0fa453e416d87d22b5a0b5c3e9172105a61f48b8482cb0fa4572415f87d22ea20adc3e916ad054e1f48b9c82a30fa45cd414f87d22e920a5c3e91489049e1f48a66820f0fa458840ef87d22cba06ec3e9144903661f48a76817b0fa4508409d87d200bc20987991f7e0772042cd1f01ba391a020c3e915a614c456b402d892a3d1c2ac400b8e3a22c2002c3e90a82001417280ef01f500161f4809d0a82002c29980ef005a242c0028475160900b61f485410016139407780fb09f2120c020400b87d2027400580ef1b32052c1f484ff0a820274077800b1b3236ec083802d1a56021429f8def01b24114399871f017a0adc1e88e4b0756049a0a5cdbb020e13fc2aa8e65114639a204ec3e9001603bc04e8147805a183204ec00b0a7a15040a3814b029e46cc04e815d032246dc64c414fa36602740ae91b719fd052e0d38149995a06dc65a414787d203bc7ec88d9090615c20a2cd37036e338a04ec09d1a7a068c65a4041983206445e5400b87d2150407780c10a7e056487a90a1010e018400580411f6e0f34163414192e60fa41c68a92827b0fa448e412b87d20dfc017841303b9009e013897680831e7c1f6839f0081049e1d483fa824b0c5411d86271db102fe35180be82470adc0a040c382be030c3c7407382c220fc03940678c8a019a08eca91005904367da844f021212fc00f871908a903ae8cd8e8d1dad038e18a83b109be172c8cd84df0b9902be01480ae806b190401a409f93820fa41c68b2280c7018c0804075893242ea031c06306aa3e64092831b066e01d4054806306aa3e6409286d30caa0baa03ac0750da602a432d86550b6e08ac4c9809f200d018e03185bf0151037e13b818881b709cc17840d181c62362051cfb301463e52066c2d1074e147a064cd4f065e37ea01ec2e1007900de0da8036818720fc7bf40c19f6e22b205cc0151c2902ce1da808a80db058403640a9802a1b0a04ec191031a329a043c06d1c2a021c8c0812b021a0dfc7c5827b1c320c0a043c37f21ea4284030807f8012165a03dc4d501e2289a036c37f010d01662b48000807f264c383403d89aa0b1201dca01170e14c45c8402b87aa38fa00eca1d13b21f844e3401b802a1afc00a86c30b7a16fc06881810d5e153a00ac009002a007400c801b09b203e459a80b8803700540b0801d00f6006a00ac01d001e05f400c81810202136426b84c701ce15f401585af0b7e1ae432d86550cc23fcc01d8175007a3c1c08b809f0cae06c43b3806d058a0054132864712121404517403d820213640158655003205f40ba84d701ce0074330857d016a030c3cc85b70b7e0aac01f90fc8057039c00d801d82fa00640af801d0202136426b806304de039c01e802a803b016449e815f02fa060400e86bb0182094c2de80df01e607e40768333150a11c406d401d82fa006435c866b09b2135c08d801c80b3057c13980f90092018c03d80c1122a02cc87a8009127a060400a868b0a36003c4a781d303aa180c2a28e6d123a0bf4162828505c6080c211400f8a5615f402c807f013a00140b0800f03a643ca04ec07f00b214ac26c84d70cc2033400dca9f09f1003e02c807f0a3614ac2be817d0032060407c804902c201ec06084d7001e2454345894f0bb202cc3e58e6d07ee43d4093833522e200540ea81cd0c06006c0ba8635058a0a1417183770042273200dc52b0afa027400d820b040e092a03fc0590a5615f40be8019030203240b0807f015216f42df85b701be1ae4068806101722a1423882530666036e87e88d70a9e31dc0e581e681530164295817d003202a4335407f80b203240b0852b02fa0064076807b00fe19aa064c0590a5605f400c85590153136403fc4d7003b0074015405d82a63d5a00ec6051ece41ac00e8ff0805702d405c815f02460324015894e80b31afc2958ff10d8616fc02e806302ba016430c405d80b21b0c35f85b7003214ac4a785bd046a06047f885bf1c2a15f400280d102ba) (ReplayFast.packedGroup 6 0x225c1cc8a07013e467c509401d83520e341bb83870036009418e86d3003a007c0168f8b02a6058c7c387f51e3a0b2c0d58a04805b007c34d85fb0ace006c0d490d9071a0ddc1c38025063a1b4c357913d04d2150c04a802d1f6a045c0bc808d007a039c29f88010ccd00f677e85430016428487a853f0396440c20c88f309122452016c543070e006c1c680250d5e04ec26e838b12fa405c4bc401f803a159c00d81a921b20e341bb8387004a0c741c580371f6a3e3c00f86af227a3bf400785430a7e385448a83552066430c8dd81fb03ba040200fcfb50a564364369815307a214b44f586170212007c11181e305f6013c03c401d80360e341bb8387004a0c7436981ab07160e341d6869b0bf600f4788803700360e1c012801d001e014200ec38d0ace0eb401e8f0f10121f0400e869b0bf63c4400d8377070e009418e81a90dc63e2c0b1802d137e2d9c1ec800f017e282a016c1a90dc60e341bb83870036009418e838b006e3e3c1e883ad1e1e202479f8f0d100e1e6c34686230d463e2c0b186d309be2a540228b6702660f5c0f98349046e00b2022c04500a900f600d838d06ee0e1c012831d03521b8c7c58163075a1a6c2fd838b007a0124564875d006e3e3c1e8805316ce270c02a86b10c760444057404980360e341bb8387004a0c741d6838b09fe012402986a70d3617ec3ae403d875a1a6c2fd838d06ee0e1c00d8025063a0e2c01e80490d4e1d74029c6d3006e003c0d5805181ae2802024c38d06ee0e1c00d8025063a1b4c0d589bc807b07c40f983d700360e341bb8387004a0c740d486e31f16058c1d6869b0bf6159c369838b0d4a1fdc3ae8809100e00dc3e0868d0f363e3c00e83d1056e00f44df805509be2a54022c157137500f6099834706921a042838505084e08fc3a682570ad900e60f88131037d007623f884480370e3400640138bea17cc05e400d8026000c00d8019032a00e40c481d70c3a003408f86b311fe1afc13b81a3069a0d540328315071e04040968541011605ec1e691f703710036009801b0032065401c8189021e201c34688090eb6000c1d084ff0d4a068c00682c507960bcc00e80ff04fe31940008163024a08cc05b884f1fda06843588115037203c4045804903d5003600980030036006401c81d7032a062409e810f10123cfc1d0803d017a01140cc915903421ac428486bf06aa0032022c1570a8a0f34632403d833a3ecc113859b034222848d28199046603140ab868501c100e600980030a7e047c0d186ad0a86066400583990d5e1b3409781af02661124010c0e306be466a00dc013003606242a180b90285006e009819700061b8c01c811f007a050c0cc80210d6207540d082c50aba006a01ec0390026065c0d7811f00060e84009844709be00f40ca8021001e1ac42908b3f034100f608f844700060e8430e80eb0a8a022a01cc013030214f40a14021802a1afa00dc4450c520e847968809221e06b4566902b095a166c2d7828b0341004e1bb80038036039c010801313b61b4435780030a8e003c0bd808b01ca16c2001c01313b61abc18f801b007a275c00180ef0202134c26680e1070e00ba009c0130042047c01c86b1059a00f44e68f73114100e635f8013807a2734010811f063e1f4c4068771100e1e6c40487b90d4a18a4371801b01ce1b1c4168829069a00544eb85f500060e1c04080ef005e25d44db80cd13a2112426f818300a6274c2a7855b0d361f3c0d487e903fe022418c8171003e004c39b82ed081a2bdc1ee864f0cba140a010c31f007a06044eb800301de006c073853f13b63c7c4e9869b160a0ffc1f78f9d0bea1acc27f8113070e043c4ba802f00ae202418e81290bbe17ac3e090110ae615ac166820d0b363d0419b866d01560e5200dc01b0042151c4ed4021803607dc0fc813d025600f44e68629136e40bc4048f3f004214241668039002a028c4eb89d322b2150408f4039807a273435f86c30d66166c293811e804300f44e680e1016a00e435886c3023e2c2c166401b801243d4850803d0aaa006c4eb8003027a03bc30b802113b61abc70a804d02c2018447b8484804300f42aa90f50116273418f86e3026e0e1c017831d136e0f346328045023e00e405080ed0041011627f813301a500f618f854313b600f429e811f008a04f42a2808b214243d43fb800913a23bac077801900a6185c88b807300c10116080803d8a86276c18f84ad098e132426189d7007a047c3598387021e00bc40480b50f721b042cd8068807b150c4ed84c713ae187418f84bf139611ec4e8403b8d5e18f201bc97d035a14b4013402d8d4e04cc8108fa509be0174283400b917e151c2c6803700163d1429f8543005a025a01bc00b1e8a14fc2a18009006e014401d8169007a27d201dc0bb0076053c50a8531008901460b282c5007b14c40b3811d14be36ec7d181e0807702ec01e803b1402011608e8d2a807b011404b40378012002c7a2853f0a8628d40b78a7914d229b40288531023a392c69582c3111e45fa016c1e914e1002e2a3803700a2002c01680e7007a242a016c5430a7e00b401b8f4500a2440c02c809114723e147d7824d00da01ea048c0372206000402885430a7e3d141798105145e28cc518885f050228b2005c00b0a8600b401b8051220605ec048806d1f0a0162048d1030a7e))) (q (q (ReplayFast.packedGroup 6 0x1b4c0018007009212640018009008600542ac90b102ba13e2003c003003606bc0078199009e2d340474003801a001c00183c1003e0b12001c007001a00cc009801b0312187408788090f72005c00181d3227619342f282c4802f007400d808f035e137c00680330312076c7c2802f021e201c35286c90026066422488a1030606840b183690622082400b4003801a00cc00d818903b61b4c0ab82c50756000a009c59b1ea20082003c01d001a00cc008801b011e06240ed810f100e1a340038f8500bd001e00e800d0066006c0c4810f100e1a34008808f00be003401983d1003a00341ac803300360624040832703b60e5c3b68011011e043c405873f075a3ed40b18039112e02f400988070d1a20243dc86a5038a016c01285dd03e60f641eb85810692168c0034021801a3e3c55b8066803b006c29e800d0da6014429a80fa802f11cc05e400b8aaa0024056800b0f1e1b0c36e835300ca2aac458400b86fe0b942aa800b015a042c04d801d004211042dc83630066005c06f83d102f2009c01a84c9014a020c07080530aee40c200bc017001500860268056803b0d9412f400b86fe0044783855500163edc2d2400b80160dfc002801d00962aaa00ec5550b51005e0e8837f0052007400b804705561c1c13782710d850076004821900d5005e1bf8047007600cc01386d303a2077c01d8009002e0aa4308801d005a236a00ec0210db9005e023836521fe1c641368047007600241bf8efd005a236c37986dd003a040400b86c28077011c1b2837f0da60164013804103a200ec022807080bf00bc1a781a280bb052464c405b80ba190400d801100b605f41d6918b100a114c0d1801106ea0e240e0814102e6041c08181bc80bb006c02d80270345016e00d8059006607041ba81a2807b06a406080d1121500de0c68144805b021c0ae806f0ae23f7c2cb4027800a153a00fc2b7006e032a008c01b00220064045813501ee0c6c04580110da6049c01e81ab00aa06dc0ba862300590046008801f0295004607b86d30636016c00881ab004e06dc045803d0c3a063c2f0812702ae02ca02dc0f700220f440d88f8502460372019c645006500de3228036802f191400b40218c8a030a007c00f0041016605c8020802b005401040578152008202ac51b0041014e322807680a319140a1401980320082027c18100410136130802080930814010404590b20082021c093004101060aa8020807f2294010403b8c160082019c8bb0076150c00d803f037600fc0b682c50dc6151c01e817f03de00cc0b387b70e82177429f81b48077150c01f86e30a8e22ec29f803b039e010402181e70079010e021801b0375010e2988167089206d408c84ec807f0adc01082f3000200de07c80fd1d85008600d8021000a0652010c6cf004205bc14b8194804306a401b802102bd00de0a8816b032a059c0f7843d20421cf42e3807c8043150c357816902d6025c0b7815100160e6409984df089200841e18165032a02ec0b3919880431b2c09986ad0042056a012c08f0266068a00ec2d31d8208f410040178882353403a849b093e3b2c2444003803a000c0068993006e005c6a7803f03b200947c780c906561a2c34b8e3d20361aea01fc2ed1f323e1486e88fd221a018a01bcfb10139005e00e800d00060bb401b8e3d07ae375c8c08f8521ba005c47e4037806e0074006801b0f7622cc8708f8f035900de00e800d000603d42ff803f06d60d9c0128719064603245878120803b000c00e80f5006e375c0c2819f1b5e392c29a8fde806f00740018c65006e05740b081591c92353c0638e3d1b1a069484881c30e32392c23b80851bf6391c2188138806f000c1bf90f2803b33440cd81a71bae154c72540038036000402483d31bae0584001801d010e02c419a82ab027a1f2486e80cf038d0076000800319a20a7c024801b003a00da001c00307a6375c0798049008600fc1bf800c807f17fc3e4400380920f4c6eb8161010e00bc02483d31bae058404380f306e20e0c7548003008a00fa024c0231c7901160e68fbe807f006c0d6403d8022062a01bc1ad007e003200ec1ad1f0a003200bc31b00c6036c3168098802300dc05c81c90d5e005c0088001122a00242dd884f1fda013402f8558802f036405c816f006e06c400e81c90f7218842f9864d0b361c840ba911f0b2600047a28fed002e3afa00ec08b0f66150c00e818f089214fc0db917f032613b201bc8bb02ee0dd4045402d8bc2063a013c01b031606dc00e808b091a063a00fc38501150076045838d0365006e00d8387071a0ddc012831d003a022c301838d003a022c00d838b070e009400f83c521ee0b141438291052625f44c380e90c5625ec23d8026803f43dc16287c913263ec47c2829302c625f401b814101d20e8c4bd82bf0a8e261a00ec1a9071a0ddc1c3801b004a0c74369838b003a007c29580371f6a3e3c44b81630732281c04f821b035627f408686ad09be04cc4f88449152a466450980bb227a0b1200fc01d00360e341bb8387004a0c7400f86af227a04ec162854309ba0ea40168fb5112e058c503809f13e2112405d9199026614fc4fe402d80360e341bb8387004a0c7489e838b0e362cb402d401f83520e341bb83870036009418e838b1f16058c00f897d0282261c1d3919e803f06a47c581631f1e) (ReplayFast.packedGroup 3 0xdfc00382e5001203b40e182e90b2d001e1bf80110012001c00691e50ae100361bf80090022001c0028faf028e00342b88483034e32d2006c011006e0644241805c801715541bf80110236002c003c1870079000e003801b035e000c00c819700260624007804f011e137c47286fd10163c3c02a81a0800f001c008801b002606241de81a2800f0034001804f0036005418d80130312001c0d68003011e1a9400b83a7003a0b143f78233047600fc0d0401d803606bc04784df0026062435290eb02c62a542a28198802f006c0d14015805e006c00383830359004e0018058800f003400d8003000e01640c44007850e)) (q (ReplayFast.packedGroup 2 0x120c8798001000e4604006813f000a2004004800b002236647328e6919c2053421880310056035419a88cb1c010046003837f001e05740fd80d5090643cc0009181001a04fc00288010016069c66f8cdb195a10c40a68011199a0cd44668cc280230dfc007815d21e6008a007c07f06fe002407982d6801b) (ReplayFast.packedGroup 0 0x1800b0202003c0ae837f03f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24116 : (runProg 6 (evenMask 217) (s24116,get4 s24116 0) p24116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4872 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z6238,Z1750,Z1750⟩,⟨(R u53 Z2761 53),(R (R Z7563 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4118,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),Z5059,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1972,(R (R Z6672 u64 64) u128 128),Z1972,Z1972⟩,(R u57 Z2928 57)⟩,⟨⟨Z387,Z4477,Z387,Z387⟩,⟨Z1218,(R Z5422 u91 91),Z1218,Z1218⟩,⟨Z2198,Z6934,Z2198,Z2198⟩,Z3341⟩,⟨⟨Z653,(R Z4763 u78 78),Z653,Z653⟩,⟨(R u30 Z1510 30),Z5741,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2610 u122 122),(R (R Z7226 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3985 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4907,Z899,Z899⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,⟨(R u53 Z2810 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,Z4184,Z249,Z249⟩,⟨(R u30 Z1093 30),Z5133,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u111 Z2012 111),Z6739,(R u111 Z2012 111),(R u111 Z2012 111)⟩,Z2999⟩,⟨⟨(R Z464 u42 42),Z4613,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),(R Z5495 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u47 47),Z7012,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3390⟩,⟨⟨(R u30 Z669 30),(R (R Z4784 u78 78) u91 91),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1557 32),Z5858,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2673,Z7299,Z2673,Z2673⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4018 u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z950,(R Z4944 u109 109),Z950,Z950⟩,⟨(R u68 Z1863 68),Z6426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),Z7778,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z304,Z4278,Z304,Z304⟩,⟨Z1137,(R Z5227 u109 109),Z1137,Z1137⟩,⟨Z2059,(R (R Z6792 u64 64) u128 128),Z2059,Z2059⟩,(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩,⟨⟨(R Z544 u91 91),Z4701,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1349,Z5555,Z1349,Z1349⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7073,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3467⟩,⟨⟨(R Z729 u47 47),(R (R Z4807 u78 78) u91 91),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1593,Z6006,Z1593,Z1593⟩,⟨Z2715,Z7409,Z2715,Z2715⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4056,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z4993,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6588,Z1937,Z1937⟩,⟨Z2904,(R Z7833 u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),(R Z4353 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,Z5301,Z1176,Z1176⟩,⟨(R u57 Z2100 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u68 Z589 68),(R Z4742 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,Z5661,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7176,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R u111 Z747 111),(R (R Z4841 u78 78) u109 109),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u1 Z1663 1),(R (R Z6100 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2744 117),(R Z7469 u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4878 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6266,Z1765,Z1765⟩,⟨(R u117 Z2782 117),Z7576,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4126,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),Z5074,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1976,(R (R (R Z6688 u64 64) u108 108) u128 128),Z1976,Z1976⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5430 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2226 111),Z6942,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3355⟩,⟨⟨Z657,(R Z4768 u78 78),Z657,Z657⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5794 u109 109),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2634,Z7259,Z2634,Z2634⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3993 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4923,Z911,Z911⟩,⟨(R u4 Z1828 4),Z6334,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2820 53),Z7661,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z264,Z4209,Z264,Z264⟩,⟨Z1118,(R Z5170 u109 109),Z1118,Z1118⟩,⟨(R u111 Z2023 111),Z6749,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u106 Z482 106),(R Z4625 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u30 Z1299 30),(R Z5505 u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2321 u47 47),(R (R (R Z7030 u64 64) u108 108) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3417⟩,⟨⟨Z705,(R Z4790 u78 78),Z705,Z705⟩,⟨(R u32 Z1561 32),Z5871,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2693,Z7339,Z2693,Z2693⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4029 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),(R Z4954 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z6448 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,(R (R (R Z7790 u64 64) u108 108) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z327,Z4305,Z327,Z327⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨(R u112 Z2065 112),Z6825,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),Z4714,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1366,(R Z5564 u109 109),Z1366,Z1366⟩,⟨(R u111 Z2445 111),(R (R Z7081 u64 64) u128 128),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3472⟩,⟨⟨Z733,(R (R Z4812 u78 78) u91 91),Z733,Z733⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6026 u64 64) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z7428,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4066,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),Z5008,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1947,(R (R Z6626 u64 64) u128 128),Z1947,Z1947⟩,⟨(R Z2909 u128 128),(R (R (R Z7845 u64 64) u108 108) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4361 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,(R Z5325 u91 91),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6905,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z609,(R Z4747 u78 78),Z609,Z609⟩,⟨(R Z1496 u94 94),Z5678,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,Z7184,Z2576,Z2576⟩,Z3595⟩,⟨⟨(R u111 Z751 111),(R Z4847 u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u65 Z1700 65),(R (R Z6168 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3966,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R Z4892 u78 78),Z879,Z879⟩,⟨Z1787,Z6278,Z1787,Z1787⟩,⟨(R u117 Z2786 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4142,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R Z5098 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),Z6714,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4532,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5452 u91 91),Z1235,Z1235⟩,⟨(R u111 Z2233 111),Z6967,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3373⟩,⟨⟨Z661,(R Z4773 u78 78),Z661,Z661⟩,⟨(R u30 Z1518 30),Z5812,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2659,(R (R Z7277 u64 64) u128 128),Z2659,Z2659⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4001 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,(R Z4929 u109 109),Z916,Z916⟩,⟨(R u4 Z1836 4),Z6350,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2834 117),Z7674,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z277,Z4230,Z277,Z277⟩,⟨(R Z1126 u94 94),Z5206,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2034,Z6770,Z2034,Z2034⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z500,(R Z4642 u109 109),Z500,Z500⟩,⟨Z1316,Z5533,Z1316,Z1316⟩,⟨Z2358,Z7041,Z2358,Z2358⟩,Z3425⟩,⟨⟨Z710,(R Z4795 u78 78),Z710,Z710⟩,⟨Z1565,Z5966,Z1565,Z1565⟩,⟨Z2698,(R (R Z7376 u64 64) u128 128),Z2698,Z2698⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4036 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z973 4),Z4968,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z6489 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2884 u64 64),Z7804,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z332,(R Z4314 u91 91),Z332,Z332⟩,⟨Z1158,Z5256,Z1158,Z1158⟩,⟨(R u112 Z2070 112),(R (R Z6855 u64 64) u128 128),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z561 4),Z4732,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),Z5577,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R (R Z7151 u64 64) u128 128),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3493⟩,⟨⟨(R u111 Z738 111),(R (R Z4818 u78 78) u109 109),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6042,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),Z7455,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4088,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R Z5032 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z6638,Z1959,Z1959⟩,(R u57 Z2915 57)⟩,⟨⟨(R u68 Z367 68),Z4387,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,Z5371,Z1186,Z1186⟩,⟨(R u106 Z2169 106),Z6913,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u111 Z3257 111)⟩,⟨⟨Z620,(R Z4752 u78 78),Z620,Z620⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5703,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2584,Z7194,Z2584,Z2584⟩,Z3619⟩,⟨⟨(R u32 Z764 32),(R Z4853 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1734 u42 42),Z6206,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2753,(R (R Z7488 u64 64) u128 128),Z2753,Z2753⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3979 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,(R Z4899 u78 78),Z889,Z889⟩,⟨Z1813,(R (R Z6292 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2805,(R (R Z7617 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z218 65),Z4169,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1084 30),Z5113,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u111 Z2005 111),(R (R Z6730 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4549,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R Z5477 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6981 u64 64) u128 128),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3382⟩,⟨⟨Z665,(R Z4779 u78 78),Z665,Z665⟩,⟨Z1553,(R Z5830 u109 109),Z1553,Z1553⟩,⟨Z2665,(R (R Z7289 u64 64) u128 128),Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨(R u68 Z1851 68),Z6402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2844 117),(R (R Z7684 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨Z1130,(R Z5220 u91 91),Z1130,Z1130⟩,⟨(R Z2052 u48 48),Z6784,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u124 Z3087 124)⟩,⟨⟨Z518,Z4685,Z518,Z518⟩,⟨(R (R Z1337 u94 94) u122 122),Z5540,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u112 Z2388 112),Z7059,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3446⟩,⟨⟨Z717,(R (R Z4801 u78 78) u91 91),Z717,Z717⟩,⟨Z1570,Z5982,Z1570,Z1570⟩,⟨(R u124 Z2706 124),(R (R (R Z7391 u64 64) u108 108) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4046 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4974,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u109 109),Z6506,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2895,(R (R Z7822 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4338 u91 91) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,Z5281,Z1164,Z1164⟩,⟨(R u112 Z2076 112),(R (R Z6868 u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R Z4736 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z5583,Z1447,Z1447⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R (R Z7166 u64 64) u108 108) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,Z3539⟩,⟨⟨Z743,(R Z4824 u78 78),Z743,Z743⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6078,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u117 Z2740 117),Z7462,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4104,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,Z5047,Z1023,Z1023⟩,⟨Z1966,(R Z6654 u108 108),Z1966,Z1966⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z377 68),Z4406,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1209,Z5410,Z1209,Z1209⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6923,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,Z3323⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4757 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u30 Z1506 30),Z5723,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2602,Z7198,Z2602,Z2602⟩,Z3637⟩,⟨⟨(R u112 Z793 112),(R Z4858 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u106 Z1743 106),Z6226,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2757 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4874 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),Z6242,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2763 53),Z7571,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4120,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1053 117),Z5061,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,(R Z6674 u108 108),Z1973,Z1973⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z389 1),Z4489,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R (R Z5423 u91 91) u109 109),Z1221,Z1221⟩,⟨(R Z2210 u47 47),Z6937,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3351⟩,⟨⟨Z654,(R Z4764 u78 78),Z654,Z654⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5745,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2611 u122 122),Z7229,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3986 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z4909,Z901,Z901⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R u53 Z2817 53),Z7652,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,Z4190,Z250,Z250⟩,⟨Z1105,Z5146,Z1105,Z1105⟩,⟨(R u111 Z2014 111),Z6741,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z466 u42 42),Z4614,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1280 121),(R Z5497 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u47 47),(R (R Z7021 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3412⟩,⟨⟨Z670,(R Z4785 u78 78),Z670,Z670⟩,⟨(R u32 Z1558 32),Z5862,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2678,Z7301,Z2678,Z2678⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4020 u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,Z4948,Z956,Z956⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨Z2857,(R (R Z7781 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z306,Z4290,Z306,Z306⟩,⟨Z1146,Z5231,Z1146,Z1146⟩,⟨(R u112 Z2061 112),(R (R Z6805 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z545 u91 91),Z4702,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z5557,Z1358,Z1358⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7075,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3469⟩,⟨⟨(R Z730 u47 47),(R (R Z4808 u78 78) u91 91),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1594,(R Z6010 u108 108),Z1594,Z1594⟩,⟨(R u53 Z2721 53),Z7421,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4058,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R Z4994 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,(R (R Z6598 u64 64) u128 128),Z1939,Z1939⟩,⟨(R Z2906 u128 128),(R (R (R Z7836 u64 64) u108 108) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4354 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R u57 Z2102 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3211⟩,⟨⟨Z599,(R (R Z4743 u78 78) u109 109),Z599,Z599⟩,⟨Z1485,Z5662,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7179,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩,⟨⟨Z748,(R Z4843 u78 78),Z748,Z748⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),Z7470,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z4879 u78 78) u109 109),Z859,Z859⟩,⟨Z1771,Z6270,Z1771,Z1771⟩,⟨(R u117 Z2783 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),Z5084,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6694,Z1977,Z1977⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z418 65),Z4509,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R (R Z5446 u91 91) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2228 111),(R (R Z6945 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3357⟩,⟨⟨(R u30 Z658 30),(R (R Z4769 u78 78) u91 91),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5805,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2635,Z7261,Z2635,Z2635⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3994 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4925,Z913,Z913⟩,⟨(R u4 Z1831 4),Z6342,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2821 53),Z7663,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z270,Z4218,Z270,Z270⟩,⟨(R Z1123 u94 94),Z5181,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2026,Z6760,Z2026,Z2026⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z487 u78 78),(R Z4626 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1300 30),(R Z5508 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2348,(R (R Z7033 u64 64) u128 128),Z2348,Z2348⟩,Z3420⟩,⟨⟨Z706,(R (R Z4791 u78 78) u109 109),Z706,Z706⟩,⟨(R u32 Z1562 32),Z5954,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u124 Z2694 124),(R (R Z7342 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u91 91),(R Z4955 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1888 53),Z6466,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2880 u64 64),(R (R Z7793 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z328,Z4306,Z328,Z328⟩,⟨Z1155,Z5249,Z1155,Z1155⟩,⟨Z2066,(R (R Z6828 u64 64) u128 128),Z2066,Z2066⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z554 4),Z4716,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R Z5565 u109 109),Z1367,Z1367⟩,⟨(R u111 Z2446 111),(R (R Z7117 u64 64) u128 128),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3488⟩,⟨⟨Z734,(R Z4814 u78 78),Z734,Z734⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),Z7430,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4068,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),Z5010,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,(R (R Z6628 u64 64) u128 128),Z1948,Z1948⟩,⟨(R Z2910 u128 128),(R (R Z7851 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4362 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,Z5334,Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6908,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z612,(R Z4749 u78 78),Z612,Z612⟩,⟨(R Z1497 u94 94),Z5679,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2581,(R (R Z7187 u64 64) u128 128),Z2581,Z2581⟩,Z3596⟩,⟨⟨Z752,(R Z4848 u78 78),Z752,Z752⟩,⟨(R u65 Z1703 65),Z6170,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2750 117),(R Z7479 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z4893 u78 78),Z882,Z882⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨(R u117 Z2787 117),Z7608,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4154,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R Z5100 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z6715,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4545,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5460 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2234 111),(R (R Z6970 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3375⟩,⟨⟨(R u30 Z662 30),(R Z4775 u78 78),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u30 Z1519 30),Z5816,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2660,Z7279,Z2660,Z2660⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨(R u4 Z1837 4),Z6378,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2835 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4238,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1127 u94 94),(R Z5208 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2036,Z6775,Z2036,Z2036⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z512,(R Z4644 u109 109),Z512,Z512⟩,⟨Z1317,(R Z5534 u109 109),Z1317,Z1317⟩,⟨Z2368,(R Z7048 u108 108),Z2368,Z2368⟩,Z3427⟩,⟨⟨Z711,(R Z4797 u78 78),Z711,Z711⟩,⟨Z1566,Z5970,Z1566,Z1566⟩,⟨(R u124 Z2700 124),Z7379,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4041 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z976 4),Z4970,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R (R Z6490 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2885 u64 64),(R (R Z7807 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z333,(R Z4321 u91 91),Z333,Z333⟩,⟨Z1160,(R Z5260 u109 109),Z1160,Z1160⟩,⟨(R u112 Z2071 112),Z6859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z4733 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1435 124),Z5579,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7154,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3496⟩,⟨⟨(R u111 Z740 111),(R Z4820 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6046,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u117 Z2737 117),(R Z7456 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4092 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R Z5034 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z6646,Z1961,Z1961⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z371 68),Z4398,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1191 32),Z5388,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2171 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3259 u128 128)⟩,⟨⟨Z637,(R (R Z4753 u78 78) u91 91),Z637,Z637⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5704,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2585,Z7195,Z2585,Z2585⟩,Z3620⟩,⟨⟨(R u32 Z766 32),(R Z4854 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1736 u42 42),Z6210,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2754 53),Z7497,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z890,(R Z4900 u78 78),Z890,Z890⟩,⟨Z1814,Z6294,Z1814,Z1814⟩,⟨(R u53 Z2807 53),(R Z7623 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4174,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1087 30),Z5127,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u111 Z2008 111),Z6732,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2951 57)⟩,⟨⟨Z440,(R Z4590 u109 109),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5479 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6991 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3384⟩,⟨⟨(R u30 Z666 30),(R Z4780 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 Z1554 32),(R Z5833 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2666,(R (R Z7292 u64 64) u128 128),Z2666,Z2666⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,Z4940,Z935,Z935⟩,⟨(R u68 Z1854 68),Z6406,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z301,(R Z4254 u91 91),Z301,Z301⟩,⟨Z1132,(R Z5221 u91 91),Z1132,Z1132⟩,⟨(R Z2055 u48 48),Z6786,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z540 u91 91),Z4686,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5551 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u106 Z2391 106),Z7064,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3460⟩,⟨⟨Z719,(R (R Z4802 u78 78) u91 91),Z719,Z719⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨(R u124 Z2707 124),(R (R Z7394 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4048 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4975,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R (R Z6532 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2897,(R (R (R Z7826 u64 64) u108 108) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R Z4345 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,Z5283,Z1165,Z1165⟩,⟨Z2079,(R (R Z6873 u64 64) u128 128),Z2079,Z2079⟩,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u68 Z580 68),(R Z4737 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1450 30),Z5586,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u111 Z744 111),(R Z4825 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1623 32),(R Z6082 u108 108),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2741 117),(R Z7463 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4108,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),Z5049,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z378 68),Z4414,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1211,Z5413,Z1211,Z1211⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6924,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3331⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4759 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u30 Z1507 30),(R Z5727 u109 109),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2605,(R (R Z7201 u64 64) u128 128),Z2605,Z2605⟩,Z3641⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4868 u78 78) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1744,(R (R Z6230 u64 64) u128 128),Z1744,Z1744⟩,⟨(R u53 Z2758 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4875 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),Z6246,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2780 117),(R Z7573 u108 108),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),Z5062,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,(R Z6682 u108 108),Z1974,Z1974⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z392 1),Z4490,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5427 u91 91),Z1224,Z1224⟩,⟨(R Z2212 u47 47),Z6938,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3352⟩,⟨⟨(R u30 Z655 30),(R Z4766 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5748,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2613,(R (R Z7237 u64 64) u128 128),Z2613,Z2613⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3988 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z903,Z4919,Z903,Z903⟩,⟨(R u4 Z1825 4),Z6326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),Z7656,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,(R Z4194 u91 91),Z251,Z251⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨(R u111 Z2018 111),Z6744,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z3011 57)⟩,⟨⟨Z469,Z4616,Z469,Z469⟩,⟨(R Z1282 u91 91),(R Z5499 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2319 u47 47),(R (R Z7026 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3413⟩,⟨⟨(R u30 Z671 30),(R Z4787 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1559 32),Z5864,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2679,Z7303,Z2679,Z2679⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4025 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u91 91),Z4950,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1874 53),Z6442,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,Z7783,Z2859,Z2859⟩⟩,⟨⟨Z317,Z4294,Z317,Z317⟩,⟨Z1151,Z5233,Z1151,Z1151⟩,⟨Z2062,Z6821,Z2062,Z2062⟩,Z3105⟩,⟨⟨Z546,Z4704,Z546,Z546⟩,⟨Z1363,Z5558,Z1363,Z1363⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7077 u108 108),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3470⟩,⟨⟨(R Z731 u47 47),(R (R Z4809 u78 78) u91 91),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1595,Z6014,Z1595,Z1595⟩,⟨(R u53 Z2724 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4060,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),Z4997,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R (R Z6600 u64 64) u128 128),Z1942,Z1942⟩,⟨(R Z2907 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4355 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,Z5308,Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6901,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z602,(R Z4745 u78 78),Z602,Z602⟩,⟨Z1487,Z5675,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7180,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨(R u111 Z749 111),(R Z4844 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1692 65),Z6110,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4881 u78 78) u109 109),Z864,Z864⟩,⟨Z1776,Z6272,Z1776,Z1776⟩,⟨(R u117 Z2784 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),Z5086,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1981,(R (R Z6698 u64 64) u128 128),Z1981,Z1981⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z421 65),Z4520,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),(R Z5449 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2230,(R (R Z6958 u64 64) u128 128),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z659,(R Z4770 u78 78),Z659,Z659⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5807,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2639,(R (R Z7264 u64 64) u128 128),Z2639,Z2639⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3995 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,Z4926,Z914,Z914⟩,⟨(R u4 Z1833 4),(R (R Z6346 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2822 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4220,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1124 u94 94),Z5188,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R (R Z6763 u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z3015 57)⟩,⟨⟨Z493,(R Z4634 u109 109),Z493,Z493⟩,⟨Z1302,Z5527,Z1302,Z1302⟩,⟨Z2356,(R (R Z7036 u64 64) u128 128),Z2356,Z2356⟩,Z3422⟩,⟨⟨Z707,(R Z4793 u78 78),Z707,Z707⟩,⟨(R u32 Z1563 32),Z5958,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2696,Z7364,Z2696,Z2696⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4033 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u91 91),(R Z4962 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1891 53),Z6470,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2881 u64 64),(R (R Z7796 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z329,Z4308,Z329,Z329⟩,⟨Z1156,(R Z5250 u109 109),Z1156,Z1156⟩,⟨(R u112 Z2067 112),(R (R Z6838 u64 64) u128 128),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z555 4),Z4729,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨(R u111 Z2447 111),(R Z7140 u108 108),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3489⟩,⟨⟨(R u111 Z735 111),(R Z4815 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6034,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4076,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),Z5025,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z6630,Z1949,Z1949⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z4364 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z5335,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6909,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3237 u47 47)⟩,⟨⟨Z614,(R Z4750 u78 78),Z614,Z614⟩,⟨(R Z1498 u94 94),(R Z5685 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2582,Z7190,Z2582,Z2582⟩,Z3601⟩,⟨⟨Z758,(R Z4850 u78 78),Z758,Z758⟩,⟨Z1706,Z6174,Z1706,Z1706⟩,⟨(R u117 Z2751 117),(R (R (R Z7482 u64 64) u108 108) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3977 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R Z4894 u78 78),Z885,Z885⟩,⟨Z1805,Z6286,Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R (R Z7611 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4158 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,Z5109,Z1076,Z1076⟩,⟨(R Z2002 u47 47),Z6716,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),Z4546,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5462 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6973,Z2235,Z2235⟩,Z3376⟩,⟨⟨Z663,(R (R Z4776 u78 78) u109 109),Z663,Z663⟩,⟨(R u30 Z1520 30),(R Z5826 u109 109),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2661,(R (R Z7282 u64 64) u128 128),Z2661,Z2661⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,Z4933,Z924,Z924⟩,⟨(R u4 Z1838 4),(R Z6382 u108 108),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2836 117),(R Z7680 u108 108),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4245,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1128 u94 94),(R (R Z5214 u91 91) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2040,(R (R Z6778 u64 64) u128 128),Z2040,Z2040⟩,(R u121 Z3036 121)⟩,⟨⟨Z514,Z4674,Z514,Z514⟩,⟨Z1328,Z5537,Z1328,Z1328⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7049,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3430⟩,⟨⟨Z713,(R Z4798 u78 78),Z713,Z713⟩,⟨Z1567,Z5974,Z1567,Z1567⟩,⟨(R u124 Z2701 124),(R (R Z7387 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4044 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4971 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R (R Z6491 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2891,(R (R (R Z7811 u64 64) u108 108) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z334,(R Z4322 u91 91),Z334,Z334⟩,⟨Z1161,Z5263,Z1161,Z1161⟩,⟨Z2072,(R (R Z6862 u64 64) u128 128),Z2072,Z2072⟩,Z3158⟩,⟨⟨(R u4 Z566 4),(R Z4734 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1436 124),Z5580,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R (R Z7162 u64 64) u128 128),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3498⟩,⟨⟨(R u111 Z741 111),(R Z4821 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6050,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u117 Z2738 117),Z7457,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4097,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R Z5035 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,(R (R Z6650 u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z372 68),Z4400,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1197 32),(R Z5395 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2180 106),Z6917,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3317⟩,⟨⟨Z639,(R Z4754 u78 78),Z639,Z639⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5707,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2598,Z7196,Z2598,Z2598⟩,Z3633⟩,⟨⟨(R Z780 u48 48),(R Z4855 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1738 u42 42),(R Z6214 u108 108),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2755 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R Z4903 u78 78),Z895,Z895⟩,⟨Z1815,Z6298,Z1815,Z1815⟩,⟨(R u53 Z2808 53),(R Z7625 u108 108),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z4181,Z225,Z225⟩,⟨Z1088,Z5129,Z1088,Z1088⟩,⟨Z2010,Z6733,Z2010,Z2010⟩,(R u57 Z2953 57)⟩,⟨⟨Z461,Z4597,Z461,Z461⟩,⟨(R u121 Z1270 121),(R (R Z5484 u91 91) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7005,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3385⟩,⟨⟨Z667,(R Z4782 u78 78),Z667,Z667⟩,⟨(R u32 Z1555 32),(R Z5837 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2667,Z7295,Z2667,Z2667⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,Z4941,Z938,Z938⟩,⟨(R u68 Z1857 68),Z6416,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2846 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z302,Z4260,Z302,Z302⟩,⟨Z1134,Z5224,Z1134,Z1134⟩,⟨(R Z2056 u48 48),Z6787,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,⟨⟨Z541,Z4688,Z541,Z541⟩,⟨Z1346,Z5553,Z1346,Z1346⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7067 u64 64) u128 128),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3462⟩,⟨⟨Z722,(R (R Z4804 u78 78) u91 91),Z722,Z722⟩,⟨Z1572,Z5994,Z1572,Z1572⟩,⟨(R u124 Z2709 124),(R (R Z7397 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4052,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z4977,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,Z6574,Z1929,Z1929⟩,⟨Z2898,(R (R Z7829 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z341 4),(R Z4346 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,(R Z5288 u109 109),Z1169,Z1169⟩,⟨Z2083,(R Z6874 u108 108),Z2083,Z2083⟩,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z4739 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1453 30),(R Z5655 u109 109),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3543⟩,⟨⟨Z745,(R Z4838 u78 78),Z745,Z745⟩,⟨(R (R u32 Z1631 32) u64 64),Z6094,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2742 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3827⟩⟩,⟨⟨⟨Z175,Z4113,Z175,Z175⟩,⟨(R u53 Z1032 53),Z5052,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R (R Z6669 u64 64) u128 128),Z1970,Z1970⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z379 68),Z4416,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1212,Z5417,Z1212,Z1212⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6926,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,Z3337⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4760 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u30 Z1508 30),(R Z5728 u109 109),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2607 u122 122),Z7218,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R Z4870 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R (R Z6232 u64 64) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2759 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z4877 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6250,Z1761,Z1761⟩,⟨(R u117 Z2781 117),Z7574,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z187 1),Z4124,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u117 Z1058 117),Z5071,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,(R (R (R Z6686 u64 64) u108 108) u128 128),Z1975,Z1975⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z398 1),Z4505,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5429 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2215 u47 47),Z6940,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3353⟩,⟨⟨Z656,(R Z4767 u78 78),Z656,Z656⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5792 u109 109),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2623,(R (R Z7247 u64 64) u128 128),Z2623,Z2623⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3992 u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z4922 u91 91),Z908,Z908⟩,⟨(R u4 Z1827 4),(R Z6330 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z254,Z4198,Z254,Z254⟩,⟨Z1115,(R Z5168 u109 109),Z1115,Z1115⟩,⟨(R u111 Z2021 111),(R (R Z6747 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u106 Z476 106),Z4617,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1288,(R Z5504 u91 91),Z1288,Z1288⟩,⟨Z2320,(R Z7027 u108 108),Z2320,Z2320⟩,Z3415⟩,⟨⟨(R u30 Z672 30),(R Z4788 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u32 Z1560 32),Z5868,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2690 u60 60),(R (R Z7306 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4952 u91 91),Z966,Z966⟩,⟨(R u53 Z1879 53),(R (R Z6446 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2871,(R (R Z7786 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨Z323,Z4298,Z323,Z323⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨(R u112 Z2064 112),Z6823,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z548 4),Z4713,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R Z5561 u109 109),Z1364,Z1364⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7078,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3471⟩,⟨⟨Z732,(R (R Z4811 u78 78) u91 91),Z732,Z732⟩,⟨Z1599,Z6022,Z1599,Z1599⟩,⟨(R u53 Z2728 53),Z7425,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4064 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),Z5000,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z6602,Z1945,Z1945⟩,⟨Z2908,(R (R Z7842 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z352 4),(R Z4356 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,Z5312,Z1179,Z1179⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6902,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z603,(R Z4746 u78 78),Z603,Z603⟩,⟨(R Z1495 u94 94),Z5676,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,Z7182,Z2560,Z2560⟩,Z3593⟩,⟨⟨(R u111 Z750 111),(R Z4845 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1698 65),Z6146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z7474 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3898,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R Z4882 u78 78) u109 109),Z877,Z877⟩,⟨Z1782,(R Z6274 u108 108),Z1782,Z1782⟩,⟨(R u117 Z2785 117),Z7601,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4136,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R Z5090 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R (R Z6700 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),Z4529,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z5450 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2232 111),Z6959,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3372⟩,⟨⟨(R u30 Z660 30),(R Z4772 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1517 30),Z5809,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2649,(R (R Z7271 u64 64) u128 128),Z2649,Z2649⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z4928,Z915,Z915⟩,⟨(R u4 Z1834 4),(R (R Z6348 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2833 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4222 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2033,Z6767,Z2033,Z2033⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z499,(R Z4641 u109 109),Z499,Z499⟩,⟨(R u30 Z1305 30),Z5530,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2357,Z7038,Z2357,Z2357⟩,Z3424⟩,⟨⟨Z708,(R Z4794 u78 78),Z708,Z708⟩,⟨Z1564,Z5962,Z1564,Z1564⟩,⟨(R u124 Z2697 124),(R (R Z7369 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4035 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z4965 u91 91),Z970,Z970⟩,⟨(R u117 Z1900 117),Z6486,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),Z7799,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,Z4310,Z330,Z330⟩,⟨Z1157,Z5253,Z1157,Z1157⟩,⟨Z2068,(R Z6851 u108 108),Z2068,Z2068⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z557 4),Z4730,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),Z5575,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R (R Z7144 u64 64) u128 128),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,Z3491⟩,⟨⟨Z736,(R Z4817 u78 78),Z736,Z736⟩,⟨(R Z1603 u96 96),Z6038,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4080,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),Z5027,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,(R Z6634 u108 108),Z1954,Z1954⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z366 68),Z4377,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1184 32),Z5338,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2167 106),Z6911,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u111 Z3256 111)⟩,⟨⟨Z615,(R Z4751 u78 78),Z615,Z615⟩,⟨Z1499,Z5700,Z1499,Z1499⟩,⟨Z2583,Z7193,Z2583,Z2583⟩,Z3613⟩,⟨⟨(R u32 Z761 32),(R (R Z4851 u78 78) u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R u117 Z2752 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,(R Z4896 u78 78),Z888,Z888⟩,⟨Z1808,(R (R Z6290 u64 64) u128 128),Z1808,Z1808⟩,⟨(R u117 Z2789 117),Z7612,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4166,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1079,Z5110,Z1079,Z1079⟩,⟨(R Z2003 u47 47),Z6725,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z430 65),Z4548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5476 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2239 u108 108),Z6978,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3380⟩,⟨⟨(R u30 Z664 30),(R Z4778 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1525 30),(R Z5828 u109 109),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2663,(R (R (R Z7286 u64 64) u108 108) u128 128),Z2663,Z2663⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4005 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨(R u68 Z1848 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2843 117),(R (R (R Z7681 u64 64) u108 108) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨Z1129,(R Z5218 u91 91),Z1129,Z1129⟩,⟨Z2042,Z6781,Z2042,Z2042⟩,(R u121 Z3039 121)⟩,⟨⟨Z515,Z4678,Z515,Z515⟩,⟨(R (R Z1336 u94 94) u122 122),Z5538,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7052 u64 64) u128 128),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3445⟩,⟨⟨Z716,(R (R Z4799 u78 78) u91 91),Z716,Z716⟩,⟨Z1569,Z5978,Z1569,Z1569⟩,⟨(R u124 Z2703 124),(R Z7388 u108 108),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4045 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z4973,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R (R Z6492 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2892,(R (R Z7814 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z335 4),(R Z4334 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,Z5266,Z1163,Z1163⟩,⟨(R u112 Z2073 112),Z6865,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4735 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5582,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2495 112),(R Z7163 u108 108),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3506⟩,⟨⟨Z742,(R Z4822 u78 78),Z742,Z742⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6074,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u117 Z2739 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4100,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),Z5045,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R (R Z6652 u64 64) u128 128),Z1965,Z1965⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z373 68),Z4402,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6920,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,Z3319⟩,⟨⟨(R Z646 u78 78),(R Z4756 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5721,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2599,(R Z7197 u108 108),Z2599,Z2599⟩,Z3635⟩,⟨⟨(R u112 Z791 112),(R Z4857 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u106 Z1740 106),Z6218,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2756 53),Z7503,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3984 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4904,Z897,Z897⟩,⟨Z1816,Z6302,Z1816,Z1816⟩,⟨(R u53 Z2809 53),(R (R (R Z7626 u64 64) u108 108) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z248,Z4182,Z248,Z248⟩,⟨(R u30 Z1090 30),(R Z5130 u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u111 Z2011 111),Z6736,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z462 u42 42),Z4606,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R (R Z5486 u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R Z7008 u64 64) u128 128),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3386⟩,⟨⟨(R u30 Z668 30),(R Z4783 u78 78),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u32 Z1556 32),Z5855,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2670,Z7298,Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4017 u78 78) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4943,Z940,Z940⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2847 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z303,Z4270,Z303,Z303⟩,⟨Z1135,Z5226,Z1135,Z1135⟩,⟨(R u112 Z2058 112),Z6789,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z543 u91 91),Z4689,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,Z5554,Z1347,Z1347⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7070,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3465⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1573,Z6002,Z1573,Z1573⟩,⟨(R u124 Z2710 124),Z7398,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4053,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z4978,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,Z6578,Z1935,Z1935⟩,⟨Z2901,(R (R Z7832 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R Z4350 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,(R Z5290 u109 109),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R (R (R Z6877 u64 64) u108 108) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u68 Z586 68),(R Z4740 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5659,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7173,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩,⟨⟨(R u111 Z746 111),(R Z4840 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1659,(R (R Z6098 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u117 Z2743 117),Z7468,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4116,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z5056,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1971,(R (R Z6670 u64 64) u128 128),Z1971,Z1971⟩,(R u57 Z2926 57)⟩,⟨⟨Z384,Z4418,Z384,Z384⟩,⟨Z1215,(R Z5420 u91 91),Z1215,Z1215⟩,⟨Z2189,(R (R Z6931 u64 64) u128 128),Z2189,Z2189⟩,Z3339⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4762 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u30 Z1509 30),(R Z5730 u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2608 u122 122),Z7220,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3671⟩,⟨⟨(R u1 Z828 1),(R Z4871 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1749 106),Z6234,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2760 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24116 ok24116)
