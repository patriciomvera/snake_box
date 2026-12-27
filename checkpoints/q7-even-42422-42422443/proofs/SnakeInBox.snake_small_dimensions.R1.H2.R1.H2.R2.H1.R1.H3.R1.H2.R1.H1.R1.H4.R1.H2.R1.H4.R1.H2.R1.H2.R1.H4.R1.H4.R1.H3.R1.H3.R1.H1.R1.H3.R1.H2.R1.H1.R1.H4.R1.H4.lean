import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1144039658604183652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4765294659) (lf 1008926169741606996) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 6493947549655459119124) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1646761) (lf 3178833) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 117661569302606) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 1022398488803180558) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227497) (lf 6936804522011184791584) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 101553901283135817486237712) (lf 1022424878290599968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 8191327249606954909756) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983751221386) (lf 1008908577555300357) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 9298122885732774887482) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272279) (lf 1022435875822960708) (lf 15101272279) (lf 15101272279)) (lf 2007257))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 123156845821996) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 9371927891819419615318) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 6493992585651732906004) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3277151) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 123159664394326) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448781) (lf 1022399588717477908) (lf 5436448781) (lf 5436448781)) (node (lf 909411) (lf 7674737335355692335136) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 15033171975) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 8855401021365870575662) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609906966672) (lf 1022439172210409508) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129722695761)) (node (node (lf 499745) (lf 113255335444485) (lf 499745) (lf 499745)) (node (lf 4094124085) (lf 9371873843126332932172) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967331803290) (lf 6493920523659648335884) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056411))) (node (node (node (lf 122887) (lf 3424565) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 139649654702126) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 9298194960918998990938) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859747) (lf 8560136008302017871892) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 139653010145376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 1022407285433204758) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 7305757426680649449520) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 918828890909671468) (lf 3825410071) (lf 3825410071)) (node (lf 12416606375) (lf 1008905279020630068) (lf 12416606375) (lf 12416606375)) (node (lf 48933972254741) (lf 1022421580829409328) (lf 48933972254741) (lf 48933972254741)) (lf 958515)) (node (node (lf 123156108083344) (lf 139646433132549) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 9298185946023162839116) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402701) (lf 6493974566855176880140) (lf 8389402701) (lf 8389402701)) (lf 1148555359906676926))) (node (node (node (lf 598041) (lf 3440961) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 119859250413626) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1022399588180606988) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 8191075029336124031002) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 7527082324569524437036) (lf 132503030849709) (lf 132503030849709)) (node (lf 131406606491847) (lf 846761398985261082) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175177957) (lf 7969840217733447778360) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942553) (lf 1144009971924451374) (lf 14563942553) (lf 14563942553)) (node (lf 3825639449) (lf 9371972909123995729972) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 882808887701962812) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565)) (node (node (lf 88255274414894044227608580) (lf 1144034161046044762) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 9371927887421373104206) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 8191201122429109239820) (lf 69825364451407) (lf 69825364451407)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3326229) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 1135033558256893959) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 1144034160575987796) (lf 14161584323) (lf 14161584323)) (node (lf 6510338081) (lf 8191048004439824875540) (lf 6510338081) (lf 6510338081))) (node (node (lf 1812045835) (lf 3342673) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 131955220676686) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 1022407284896333838) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404901) (lf 8560118000500578123808) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9298239971626505338924) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 1022439171941974048) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 8191327255104513048646) (lf 7449731119) (lf 7449731119))) (node (node (lf 270363) (lf 1080966174076698682) (lf 270363) (lf 270363)) (node (lf 102816351084699) (lf 8855446063959214129210) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1022435875957178438) (lf 15101272265) (lf 15101272265)) (lf 16443449529))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 9371954913417183887446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 7010555462912068419604) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3020038157) (lf 3375461) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943850287122137102) (lf 138552827412566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 1022408384810631188) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 8191327234213792120864) (lf 614443) (lf 614443))) (node (node (lf 98966248267908) (lf 15436128358) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 9371972905825460846638) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 846767996055027750) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510795824)) (node (node (lf 499725) (lf 1080977169192976462) (lf 499725) (lf 499725)) (node (lf 8389107771) (lf 1135019264605585484) (lf 8389107771) (lf 8389107771)) (node (lf 6510305357) (lf 7674512144379207122956) (lf 6510305357) (lf 6510305357)) (lf 16980549821))) (node (node (node (lf 1171591) (lf 3277113) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 12080283700) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 9298185957018279116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 7674566193072293806102) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 131956831289446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 846759199962005526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023323630321834) (lf 8560136023695180660784) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 963864887183458348) (lf 5972893717) (lf 5972893717)) (node (lf 12416508055) (lf 1144013269855010868) (lf 12416508055) (lf 12416508055)) (node (lf 52232775721031) (lf 1022435874480783408) (lf 52232775721031) (lf 52232775721031)) (lf 811059)) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 981897974504915022) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 696397) (lf 7231844329804901122060) (lf 696397) (lf 696397)) (lf 2089185))) (node (node (node (lf 1253511) (lf 3178821) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 131953878499386) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027399367) (lf 1022408384273760268) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 6493992592248802672672) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 9297996777246626889772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191291231262545068174) (lf 1022425977399590938) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 7674737348549831868472) (lf 15906676941) (lf 15906676941))) (node (node (lf 3959644179) (lf 98964972666932) (lf 3959644179) (lf 3959644179)) (node (lf 1515673) (lf 9372080995515052818484) (lf 1515673) (lf 1515673)) (node (lf 999917878962176198) (lf 1022431477239513148) (lf 999917878962176198) (lf 999917878962176198)) (lf 7852564533)) (node (node (lf 99517413531813) (lf 1035951066443415557) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358177) (lf 9371954909019137376334) (lf 4228358177) (lf 4228358177)) (node (lf 123710025195735) (lf 6936696425724523053070) (lf 123710025195735) (lf 123710025195735)) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1144046255673950320) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 1135032458745249876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 6493974571253223391252) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403029131) (lf 3178841) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 14630469716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 846754801915494414) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 7969840204539308245024) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 1089620) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 9297996778346138517550) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1022418281489170468) (lf 123709085556937) (lf 123709085556937)) (lf 17114718439)) (node (node (lf 4093861901) (lf 112159112200268) (lf 4093861901) (lf 4093861901)) (node (lf 9224218816401005428890) (lf 9371972912422530613306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 1044959922079203408) (lf 6376087579) (lf 6376087579)) (lf 15638143161))) (node (node (node (lf 106501) (lf 3440941) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 113261375242286) (lf 12416524453) (lf 12416524453)) (node (lf 56630151012419) (lf 8412724223781565628506) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 7010591491709087449108) (lf 1859683) (lf 1859683))) (node (node (lf 95117487743115) (lf 3539301) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524477583) (lf 126458467762266) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 6936768496512700645414) (lf 2056429) (lf 2056429))) (node (node (lf 1252047976952643590) (lf 16912449541) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 134702322458773) (lf 7896044232040197341236) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (lf 16175177961)) (node (node (lf 6509830161) (lf 119855693643860) (lf 6509830161) (lf 6509830161)) (node (lf 499757) (lf 8855401037858544992332) (lf 499757) (lf 499757)) (node (lf 8389353557) (lf 5903651734897633214476) (lf 8389353557) (lf 8389353557)) (lf 14093884496544902529118))) (node (node (node (lf 139271) (lf 3391803) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 125356405981236) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9372026976508780085344) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 7305757412386998288406) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 139654083887216) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 1022435872735952918) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 7674728336952530599984) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 1035922481221517356) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 9371909858729212428340) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215151174) (lf 1022420481854636088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007219)) (node (node (lf 1351717) (lf 1035945570965700694) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8265105228598277226574) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 6493992581253686394892) (lf 53332690034775) (lf 53332690034775)) (lf 1974497))) (node (node (node (lf 1253509) (lf 3293509) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 13690896460) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1022420478901846028) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 7674593220167616217120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 1080961228892078224) (lf 981879282807242796) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092016033906830) (lf 1044959918455324698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906480301) (lf 7969849227131725791292) (lf 15906480301) (lf 15906480301))) (node (node (lf 6107389979) (lf 1035926879268028468) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 8043708259921224646714) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 1130525564877914172) (lf 999917328870719638) (lf 999917328870719638)) (lf 2007221)) (node (node (lf 6641602578041397330052) (lf 1080987063388209159) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 9372026966613175435342) (lf 4094107697) (lf 4094107697)) (node (lf 122610245099727) (lf 7305703364793423233038) (lf 122610245099727) (lf 122610245099727)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 98967589650476) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 1144046255204073556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 7674566191972782178324) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476787339) (lf 3342681) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 16107044948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1022431474152505358) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145129) (lf 7674701306558673305632) (lf 16175145129) (lf 16175145129))) (node (node (lf 7748434236364146507923) (lf 14630821978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8265069182209072152622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579089) (lf 1022424878559035428) (lf 132505178579089) (lf 132505178579089)) (lf 17114718383)) (node (node (lf 4093911061) (lf 1035940073407561804) (lf 4093911061) (lf 4093911061)) (node (lf 4094124077) (lf 8043708269816829296716) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 5903597691702104670220) (lf 122610245001371) (lf 122610245001371)) (lf 1007707))) (node (node (node (lf 1155205) (lf 3408175) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 123156980039726) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 9371954915616207143002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 7305757411287486660628) (lf 811043) (lf 811043))) (node (node (lf 918813498284261508) (lf 3457383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 125359358771296) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1022435872601735188) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 7969822198936891752496) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 7600977391653600460852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 981902380672499858) (lf 1022418282294476848) (lf 981902380672499858) (lf 981902380672499858)) (lf 132506789224625)) (node (node (lf 10805772432) (lf 126452763508820) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 8412724216084984234060) (lf 68723570810925) (lf 68723570810925)) (node (lf 1024091) (lf 8191048000041778364428) (lf 1024091) (lf 1024091)) (lf 115457101795695841518534718))) (node (node (node (lf 204817) (lf 3522875) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 112162668904506) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9372081021903331885156) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229092) (lf 6493974574551758274586) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3359091) (lf 2214731791) (lf 2214731791)) (node (lf 7583703057) (lf 8043564137036567134252) (lf 7583703057) (lf 7583703057)) (node (lf 122609573945487) (lf 1022407285701640218) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 8560226095687728234544) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 104465954029718) (lf 8486511179185817124916) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311441748119) (lf 1022431476971077688) (lf 119311441748119) (lf 119311441748119)) (lf 1859763)) (node (node (lf 55528894341157) (lf 1008926169741606919) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 9298122896727891165262) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 7674638245168773726220) (lf 69825498701911) (lf 69825498701911)) (lf 3227907))) (node (node (node (lf 1384593) (lf 3260743) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 131955086458956) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 1022431474018287628) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 7674638256163890004000) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 8855401020266358947884) (lf 1482931) (lf 1482931)) (node (lf 62128917192783) (lf 1022418281220735008) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 7969885255928744820796) (lf 8523751535) (lf 8523751535))) (node (node (lf 119857170497674) (lf 1144013270459334708) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 1026922976333430842) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1022431477373730878) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 8523800679)) (node (node (lf 8412526040113757855876) (lf 1035953267547095140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 1035945568885194836) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9371954918371161194702) (lf 6789077440436839301140) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 1144039658738401380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5570601027) (lf 1026940568519524436) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 6936669407425293664276) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767374980) (lf 3211601) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 119860592590926) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 13282128667113555558440) (lf 7010591498306157215776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 11543814188) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 9371972904725949218860) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461164236816) (lf 1022425977802244128) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 8560289152679581302844) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214813717) (lf 1008908580038639674) (lf 2214813717) (lf 2214813717)) (node (lf 103916399583387) (lf 8265123232001670463546) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 1022439174357893188) (lf 123709622509721) (lf 123709622509721)) (lf 2007225))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 125355869110316) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 8412724221582542372950) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 6936714443421567451156) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 125358687682646) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167947789) (lf 1022401787740766228) (lf 5167947789) (lf 5167947789)) (node (lf 909387) (lf 7969930276531855818784) (lf 909387) (lf 909387))) (node (node (lf 83572884127876) (lf 15033491552) (lf 83572884127876) (lf 83572884127876)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 1044959919126413348) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129454063665)) (node (node (lf 4093812749) (lf 963883578881130574) (lf 4093812749) (lf 4093812749)) (node (lf 68723570860085) (lf 963882476215369804) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 6936642381429482881036) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056379))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (node (lf 127007486173379) (lf 9371981937213971415130) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 7674539171474529533974) (lf 1876069) (lf 1876069))) (node (node (lf 43433863553039) (lf 3342697) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 1022408384944848918) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056395) (lf 7674692308155511570480) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 927836090164428844) (lf 5972893719) (lf 5972893719)) (node (lf 12416606359) (lf 1026919677798547508) (lf 12416606359) (lf 12416606359)) (node (lf 5704818709) (lf 1022424879364341808) (lf 5704818709) (lf 5704818709)) (lf 974947)) (node (node (lf 123156108083344) (lf 139646903238740) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 9371981929517390020684) (lf 139100906021037) (lf 139100906021037)) (node (lf 794701) (lf 6789122472035066576908) (lf 794701) (lf 794701)) (lf 2089213))) (node (node (node (lf 598057) (lf 3473729) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 123157785346106) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 1022401787203895308) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 8560009910810986151962) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849681) (lf 8855247897879028072492) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609439662223) (lf 1022420479841370138) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177933) (lf 7674701319752812838968) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 837768495663366196) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423310975000) (lf 9298194940028278063156) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976631447) (lf 1022424880169648188) (lf 122609976631447) (lf 122609976631447)) (lf 8389566549)) (node (node (lf 99517413499043) (lf 1026943869269082208) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 8412724217184495861838) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418639) (lf 5903624714399380570126) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3162391) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1135033558995271782) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 1080987063388209236) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 8559982885914686996500) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812062219) (lf 3424597) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884133) (lf 138552290541646) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1022408384407977998) (lf 13758980235) (lf 13758980235)) (node (lf 15638257893) (lf 7010609512704666730528) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 13691297868) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1044959918857977888) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 8191327260602071187536) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111373) (lf 1135009369605242938) (lf 1812111373) (lf 1812111373)) (node (lf 9224227824150620029098) (lf 9298167921729048674362) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 1022439174492110918) (lf 15101272217) (lf 15101272217)) (lf 1908953))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 8486529212276024311894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101272225) (lf 7674638249566820237332) (lf 15101272225) (lf 15101272225))) (node (node (lf 5167521805) (lf 3391845) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155307) (lf 139652339056726) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 1022413882368851988) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 6936768495413189017636) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 9371981913024715604014) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107603027) (lf 1022420480646676518) (lf 6107603027) (lf 6107603027)) (lf 13577312604388730732592)) (node (node (lf 1318945) (lf 1144027563976278094) (lf 1318945) (lf 1318945)) (node (lf 4094074925) (lf 1144026463994544204) (lf 4094074925) (lf 4094074925)) (node (lf 8389402715) (lf 8191020978444014092300) (lf 8389402715) (lf 8389402715)) (lf 16980484285))) (node (node (node (lf 1237127) (lf 3309881) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9371972933313251541088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 7969714098252183502870) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113811198697611) (lf 3285391) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 138553901154406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1022424877619511318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 7674701315354766327856) (lf 1941613) (lf 1941613))) (node (node (lf 3825475609) (lf 981879285692973100) (lf 3825475609) (lf 3825475609)) (node (lf 12819259559) (lf 8043744285419708792884) (lf 12819259559) (lf 12819259559)) (node (lf 52232775720983) (lf 1022439173015715888) (lf 52232775720983) (lf 52232775720983)) (lf 111830139851395718072385586)) (node (node (lf 12013838499) (lf 1008923973201428566) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198964) (lf 1135020364117213262) (lf 138551150198964) (lf 138551150198964)) (node (lf 1024085) (lf 7674566187574735667212) (lf 1024085) (lf 1024085)) (lf 17114734817))) (node (node (node (lf 1384583) (lf 3195205) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 138550948364346) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 6789140497428692369440) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328744) (lf 9371783753541599313964) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781587041621250719886) (lf 1022431474957811738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676909) (lf 8191291218610912624696) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107127827) (lf 981883683739484212) (lf 6107127827) (lf 6107127827)) (node (lf 12416622761) (lf 7600977394952135344186) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 972880880249536572) (lf 999917878962176150) (lf 999917878962176150)) (lf 7852433461)) (node (node (lf 125905692598437) (lf 1035951068523839584) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228325425) (lf 8486529207877977800782) (lf 4228325425) (lf 4228325425)) (node (lf 123710025195727) (lf 7674566188674247294990) (lf 123710025195727) (lf 123710025195727)) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3293463) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 1144039658134208596) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 6789122476433113088020) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476770955) (lf 3227993) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 15033172052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1022420479036063758) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 8191201133424225517600) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 1106004) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 7600977388355065577518) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 846766896543399972) (lf 132505178579145) (lf 132505178579145)) (lf 16040911055)) (node (node (lf 221197) (lf 963882479369502796) (lf 221197) (lf 221197)) (node (lf 9224227823600260169882) (lf 9372026955618059157562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 1022439175700070488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 134155989614776))) (node (node (node (lf 172037) (lf 3457325) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 11677630510) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 8486511200076538052698) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 7674674278363839266836) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3359079) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 131956025983066) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1022424877485293588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941707) (lf 6936804530807277813808) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 16912523388) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 8264979113515059462196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1022435873809694758) (lf 14430134419) (lf 14430134419)) (lf 16175177937)) (node (node (lf 794657) (lf 123154228576340) (lf 794657) (lf 794657)) (node (lf 8389107757) (lf 8265123241897275113548) (lf 8389107757) (lf 8389107757)) (node (lf 745557) (lf 6493947545257412608012) (lf 745557) (lf 745557)) (lf 14093884496544902529086))) (node (node (node (lf 204807) (lf 3440955) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 126455917625396) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 9372081019704308629600) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 7969840199041750106134) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288719377) (lf 139654889193596) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 1022439171270885398) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 8560172052492199690288) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780631) (lf 1080958477495304236) (lf 10805780631) (lf 10805780631)) (node (lf 104465954128038) (lf 8265123228703135580212) (lf 104465954128038) (lf 104465954128038)) (node (lf 103367511432038389123694614) (lf 1022421581366280248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056419)) (node (node (lf 55528357404707) (lf 1135024762163740677) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228341807) (lf 8412679181188222074958) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034767) (lf 6936714439023520940044) (lf 53332690034767) (lf 53332690034767)) (lf 139654890127584))) (node (node (node (lf 1384581) (lf 3342661) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 117661435084876) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 1022421578413490188) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999238) (lf 6789194540624220913696) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 8191210156016643063868) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073868947) (lf 1080962875541815348) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 8265069188806141919290) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1044938474623098940) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 8412490009117514285188) (lf 1144037459580928096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107681) (lf 981902372551442516) (lf 4094107681) (lf 4094107681)) (node (lf 140202699612375) (lf 7674638246268285353998) (lf 140202699612375) (lf 140202699612375)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 1144052852273938516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 7969714097152671875092) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 16912449620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1022435872199081998) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 7969849211738563002400) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 9371873826633658515502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855446076609906966728) (lf 1022425978070679588) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16040714415)) (node (node (lf 270357) (lf 1080976069681348684) (lf 270357) (lf 270357)) (node (lf 499771) (lf 8265069198701746569292) (lf 499771) (lf 499771)) (node (lf 120410684874907) (lf 6493893502061884063756) (lf 120410684874907) (lf 120410684874907)) (lf 1007675))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 125356003328046) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 8486529214475047567450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 7674692292762348781588) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 126458870415456) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232238784587) (lf 1022439171136667668) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958091) (lf 8560118009296671146032) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 8265060178308352278580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 846773493613166640) (lf 5704933445) (lf 5704933445)) (lf 16174948529)) (node (node (lf 123156108083344) (lf 131948912214021) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 8855446073854818779212) (lf 8389107765) (lf 8389107765)) (node (lf 6510256205) (lf 8559982881516640485388) (lf 6510256205) (lf 6510256205)) (lf 17114718431))) (node (node (node (lf 335889) (lf 3350935) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 113262180548666) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 138001326563388) (lf 5436416069) (lf 5436416069)) (node (lf 8707908163813707907236) (lf 6936696432321592819738) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3391859) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 8264925065921484406828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405666967695) (lf 1022408385213284378) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 8191327243009885143088) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 95663149137925) (lf 12416393365) (lf 12416393365)) (node (lf 104465551376534) (lf 8855446060660679245876) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610110881991) (lf 1022439173552586808) (lf 122610110881991) (lf 122610110881991)) (lf 1728691)) (node (node (lf 88253503491431971867082756) (lf 1026940570734198874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9371909873022863589454) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701903) (lf 8191147079233580695564) (lf 69825498701903) (lf 69825498701903)) (lf 3293443))) (node (node (node (lf 1646737) (lf 3293511) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 138552156323916) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 1022435872064864268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243941) (lf 7969786161343779700768) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 846764697520144416) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 8191246184813662093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 119859250946194) (lf 918836587491065914) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559987) (lf 1080966172667183162) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210438467608) (lf 1044959920871243838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8523800663)) (node (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010400) (lf 1080981565829988436) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1008928926708973774) (lf 7674521155976508391444) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 1080990363332509798) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 1080983764853276756) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 7010456383720266088468) (lf 6510338137) (lf 6510338137))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 123159127523406) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 1022401787338113038) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 7674674284960909033504) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1812127763) (lf 11678031918) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8855473077860397006892) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 1022431475360464928) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 7969930293024530235454) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214813709) (lf 1008908577555300359) (lf 2214813709) (lf 2214813709)) (node (lf 105015911276699) (lf 8412724206189379584058) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 1044959921273897028) (lf 14564384969) (lf 14564384969)) (lf 16443580633))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 131952938975276) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 8486511197877514797142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321377) (lf 6789194534027151147028) (lf 15101321377) (lf 15101321377))) (node (node (lf 1140957195) (lf 3342687) (lf 1140957195) (lf 1140957195)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1022405086275698708) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 8191291205416773091360) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 15301910628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 9371954891426951331886) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609772716176) (lf 1022413883576811558) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13577312605488510992464)) (node (node (lf 172045) (lf 963883579015348302) (lf 172045) (lf 172045)) (node (lf 4094124077) (lf 981896874993287244) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 7010429357724455305228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2072701))) (node (node (node (lf 319495) (lf 3178809) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 112162266251316) (lf 3154468875) (lf 3154468875)) (node (lf 127008023109831) (lf 9372081016405773746266) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328477483045) (lf 6789122477532624715798) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 9961448974183116652550) (lf 3359083) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 138553766936676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534031) (lf 1022413882503069718) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056363) (lf 7969840213335401267248) (lf 2056363) (lf 2056363))) (node (node (lf 2214797333) (lf 94563637493765) (lf 2214797333) (lf 2214797333)) (node (lf 12819308711) (lf 1080962874132299828) (lf 12819308711) (lf 12819308711)) (node (lf 102762974708232082422267924) (lf 1022425978875985968) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 974931)) (node (node (lf 2617548835) (lf 139646433132551) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 9372026965513663807564) (lf 139100905971885) (lf 139100905971885)) (node (lf 1024097) (lf 6936696424625011425292) (lf 1024097) (lf 1024097)) (lf 17114833121))) (node (node (node (lf 79791760605869320014184452) (lf 3522881) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 125356808634426) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047159881) (lf 1022405085738827788) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 6936768489915630878746) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 9297969755648862617644) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532684431) (lf 1022421579353014298) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 8560145035292481929272) (lf 16175177901) (lf 16175177901))) (node (node (lf 7969822190145161576596) (lf 918833288956182580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 9371981916323250487348) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 891816086956720188) (lf 118211661586583) (lf 118211661586583)) (lf 8389566517)) (node (node (lf 125905692565667) (lf 1026943867054456839) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228358201) (lf 8486511193479468286030) (lf 4228358201) (lf 4228358201)) (node (lf 12913153249393756520526) (lf 7305586271203111387150) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 3211543) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 1144040757645852679) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 1135030259721961556) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 6051252713483388846100) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (node (lf 130303739076749) (lf 139651802185806) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 1022413881966198798) (lf 13893198019) (lf 13893198019)) (node (lf 16175145191) (lf 7231970441589584003104) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 13825515598) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 9372080991117006307372) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 1022408385884373028) (lf 132506252353743) (lf 132506252353743)) (lf 16175194319)) (node (node (lf 4093861909) (lf 1144016568860000314) (lf 4093861909) (lf 4093861909)) (node (lf 9224227824150620029082) (lf 9371954898024021098554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905540248) (lf 1022435876628267088) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1908921))) (node (node (node (lf 1597603) (lf 3375405) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 102266258800686) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 9298185951520720978006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101206689) (lf 8191147083631627206676) (lf 15101206689) (lf 15101206689))) (node (node (lf 5167751181) (lf 3424613) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510351) (lf 123159932829786) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1022418280415428628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958125) (lf 7231916400593078714404) (lf 1958125) (lf 1958125))) (node (node (lf 1252013892092182534) (lf 16107217008) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702591025301) (lf 9372026949020989390894) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 1022421580158320678) (lf 6107619411) (lf 6107619411)) (lf 16175194345)) (node (node (lf 270361) (lf 117653516222469) (lf 270361) (lf 270361)) (node (lf 499765) (lf 8265105227498765598796) (lf 499765) (lf 499765)) (node (lf 794715) (lf 8559955859918876213260) (lf 794715) (lf 794715)) (lf 1139548161054703804))) (node (node (node (lf 1368199) (lf 3326265) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 8855473106447699329120) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 6936768487716607623190) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 783705509597364358) (lf 3375473) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 1022425977131155478) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 8191210149419573297200) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972959257) (lf 1008900883457245228) (lf 5972959257) (lf 5972959257)) (node (lf 12819259543) (lf 8265105214304626065460) (lf 12819259543) (lf 12819259543)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (lf 2007267)) (node (node (lf 11476983971) (lf 1026938369496236039) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198956) (lf 1144027563506171982) (lf 138551150198956) (lf 138551150198956)) (node (lf 1024077) (lf 8191075021639542636556) (lf 1024077) (lf 1024077)) (lf 2072817))) (node (node (node (lf 1646727) (lf 3227973) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 139650460008506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1022418279878557708) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 6936714450018637217824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328720) (lf 8265060173910305767468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8781650092566125297806) (lf 1022435873004388378) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484301) (lf 7231979464182001549372) (lf 16980484301) (lf 16980484301))) (node (node (lf 3959644171) (lf 1008905281503756340) (lf 3959644171) (lf 3959644171)) (node (lf 12416622745) (lf 8265060181606887161914) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 1022435875286089788) (lf 972895731106496662) (lf 972895731106496662)) (lf 2072821)) (node (node (lf 125906229469349) (lf 1035951066443415559) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325409) (lf 9298185947122674466894) (lf 4228325409) (lf 4228325409)) (node (lf 123710025162959) (lf 6936768483318561112078) (lf 123710025162959) (lf 123710025162959)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 1144040757645852756) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 6936696429023057936404) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 15301640276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 1022424877082640398) (lf 14698504331) (lf 14698504331)) (node (lf 15638241481) (lf 8560136014899087638560) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 14362386518) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 1022420480512458788) (lf 132506252353741) (lf 132506252353741)) (lf 16040911023)) (node (node (lf 499739) (lf 1008918475643289676) (lf 499739) (lf 499739)) (node (lf 1548349) (lf 9372080998813587701818) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 1044959922616074328) (lf 122610245066955) (lf 122610245066955)) (lf 1024123))) (node (node (node (lf 303109) (lf 3522861) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 8855446081551400173658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 7010609506107596963860) (lf 843875) (lf 843875))) (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155279) (lf 138553095848026) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941675) (lf 7010591507102250238000) (lf 1941675) (lf 1941675))) (node (node (lf 14429659287) (lf 16912449543) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 9297996781644673400884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 1022439172344627238) (lf 14698569923) (lf 14698569923)) (lf 16175145169)) (node (node (lf 6509830169) (lf 125351037140997) (lf 6509830169) (lf 6509830169)) (node (lf 1024061) (lf 9298140910026889052236) (lf 1024061) (lf 1024061)) (node (lf 8389353549) (lf 6936669403027247153164) (lf 8389353549) (lf 8389353549)) (lf 14093884496544902398014))) (node (node (node (lf 139269) (lf 3473723) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 138550545711156) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 9298194966416557129828) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 8191201127926667378710) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 783720898799976492) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1044959918186889238) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 7674737344151785357360) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 12416393367) (lf 12416393367)) (node (lf 104465954128022) (lf 9371927873127721943092) (lf 104465954128022) (lf 104465954128022)) (node (lf 122610110882003) (lf 1022424879901212728) (lf 122610110882003) (lf 122610110882003)) (lf 2056403)) (node (node (lf 55528894275619) (lf 1144031962022789206) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341883) (lf 8486466157483194499150) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 6936768482219049484300) (lf 69825498701915) (lf 69825498701915)) (lf 3162371))) (node (node (node (lf 1646725) (lf 3162439) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 123158993305676) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 1022424876948422668) (lf 14564335817) (lf 14564335817)) (node (lf 1071984270166999206) (lf 6936768493214165762080) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1135001672419541036) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 1022408385615937568) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8560145037491505184828) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868939) (lf 1135006071070359604) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 8855364999165921312826) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 1044959920737026108) (lf 53332287348821) (lf 53332287348821)) (lf 16980549813)) (node (node (lf 8412526037914533249156) (lf 1144037459110920199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094042145) (lf 1008923970718318676) (lf 4094042145) (lf 4094042145)) (node (lf 140202699612367) (lf 7674674275065304383502) (lf 140202699612367) (lf 140202699612367)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 11543412780) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943859833552900) (lf 8265123247394833252438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321433) (lf 8191075026037589147668) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 17046683732) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1022439170734014478) (lf 5436448837) (lf 5436448837)) (node (lf 909421) (lf 8191210140623480274976) (lf 909421) (lf 909421))) (node (node (lf 5704687637) (lf 15033171973) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 1026916379263664174) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265082710607389065360) (lf 1022431475628900388) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9372026984762097385646)) (node (node (lf 4093911053) (lf 1135019265209892940) (lf 4093911053) (lf 4093911053)) (node (lf 8389107771) (lf 8412643151291691417676) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331868874) (lf 5682263784414951669772) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2072827))) (node (node (node (lf 1351813) (lf 3309873) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 9298185953719744233562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 7969840197942238478356) (lf 1892579) (lf 1892579))) (node (node (lf 918828891447050372) (lf 3228009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 131956428636256) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139599) (lf 1044959918052671508) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958059) (lf 7010609521500759752752) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 810742499852582956) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8265069185507607035956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385285) (lf 1022420481317765168) (lf 5973385285) (lf 5973385285)) (lf 8892402629997261095088)) (node (node (lf 15033704600) (lf 131950321729620) (lf 15033704600) (lf 15033704600)) (node (lf 8389107757) (lf 9298167931624653324364) (lf 8389107757) (lf 8389107757)) (node (lf 8389402709) (lf 6051252709085342334988) (lf 8389402709) (lf 8389402709)) (lf 17114718399))) (node (node (node (lf 598033) (lf 3375425) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 12482936890) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 9003056068993060733092) (lf 7010483408616565243930) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957263) (lf 3424627) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 9371729710346070769708) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609439695047) (lf 1022413882771505178) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 7010609525898806263864) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 1080959577006932014) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1044959920468590648) (lf 122610110881943) (lf 122610110881943)) (lf 1126034062429536434)) (node (node (lf 88255274378863047984037892) (lf 1026940570868416602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 8265123242996786741326) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 7674674273965792755724) (lf 52232909938767) (lf 52232909938767)) (lf 3326211))) (node (node (node (lf 1384601) (lf 3342663) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1022439170599796748) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 8191147090228696973344) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 9298140892434703007788) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 1022420480244023328) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 7969930291925018607676) (lf 7584210991) (lf 7584210991))) (node (node (lf 119859250946186) (lf 102263507550266) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559963) (lf 1135009369000935482) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210304249880) (lf 1022425980218163268) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 7986798679)) (node (node (lf 10846892702916925472774) (lf 1080989263820882020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1441185969645944864) (lf 1135024762163740756) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1144037465621479638) (lf 7969669061156398088212) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260687))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 1135033558861054054) (lf 15503532199) (lf 15503532199)) (node (lf 13624713411) (lf 1135026961187029076) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 7674539170375017906196) (lf 6510338129) (lf 6510338129))) (node (node (lf 1006739467) (lf 3293521) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 125358150811726) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1022405085873045518) (lf 13758980291) (lf 13758980291)) (node (lf 13282160193960214593576) (lf 7969822190140798730272) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 1022435873407041568) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735087) (lf 8560181070686570725444) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093911067) (lf 1026922978548154426) (lf 4093911067) (lf 4093911067)) (node (lf 105015911211163) (lf 8486511182484352008250) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 1022431477910601798) (lf 14564384921) (lf 14564384921)) (lf 16443580601))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 8855446079352376918102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 6936768486617095995412) (lf 15101272273) (lf 15101272273))) (node (node (lf 5167489035) (lf 3490145) (lf 5167489035) (lf 5167489035)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1022407285298987028) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 8560226086891635212320) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 15435874309) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 9298185929530488422446) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1022418281623388198) (lf 1728595) (lf 1728595)) (lf 13577312605488510992432)) (node (node (lf 499733) (lf 1008919575154917454) (lf 499733) (lf 499733)) (node (lf 68723570860077) (lf 1008918473160163404) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305365) (lf 7305577262904345001996) (lf 6510305365) (lf 6510305365)) (lf 14020088513050675347516))) (node (node (node (lf 581639) (lf 3211577) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 113261777895476) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 8486529217773582450784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 7010483406417541988374) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 139653278580836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 1022418280549646358) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 8191201142220318539824) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 94566926155820) (lf 3825410069) (lf 3825410069)) (node (lf 12819308695) (lf 1135006070466052148) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 1022431476434206768) (lf 1761367) (lf 1761367)) (lf 974899)) (node (node (lf 11208532131) (lf 139647037456468) (lf 11208532131) (lf 11208532131)) (node (lf 103916332548268) (lf 963883575726997582) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389304397) (lf 7010483400919983849484) (lf 8389304397) (lf 8389304397)) (lf 2089201))) (node (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1022407284762116108) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 7674692296060883664922) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 9371756731943835041836) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297862) (lf 1022424877887946778) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 7674728341350577111096) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 98961684070405) (lf 1269787) (lf 1269787)) (node (lf 1515689) (lf 9298239976024551850036) (lf 1515689) (lf 1515689)) (node (lf 122609976533143) (lf 936852083230507068) (lf 122609976533143) (lf 122609976533143)) (lf 7852564565)) (node (node (lf 125906229436579) (lf 1026943869403299936) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358193) (lf 8855446074954330406990) (lf 4228358193) (lf 4228358193)) (node (lf 12913288357932669026382) (lf 6493974567954688507918) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 1135039056419192944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161633475) (lf 1144037459110920276) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 6125039689778361270292) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 14362001492) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 1022418280012775438) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 7674692299359418548256) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403111059) (lf 13825531982) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 9371756733043346669614) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 1022413883442593828) (lf 132505178595473) (lf 132505178595473)) (lf 16175194287)) (node (node (lf 221205) (lf 112155823800325) (lf 221205) (lf 221205)) (node (lf 9224227824150619963546) (lf 9298185936127558189114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 1022439175163199568) (lf 1794139) (lf 1794139)) (lf 1777849))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 112161863598126) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9298194958719975735382) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 6936804515414115024916) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 125358956118106) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 846758100450377748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941731) (lf 7010609514903689986084) (lf 1941731) (lf 1941731))) (node (node (lf 10256777027746147745798) (lf 16107233392) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 7600896326860307644468) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 1022424878693253158) (lf 14698602707) (lf 14698602707)) (lf 16175194321)) (node (node (lf 270353) (lf 119852807913477) (lf 270353) (lf 270353)) (node (lf 8389107765) (lf 8486466156383682871372) (lf 8389107765) (lf 8389107765)) (node (lf 6107603021) (lf 5903633720499123699724) (lf 6107603021) (lf 6107603021)) (lf 2089087))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 9371981940512506298464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 7674638250666331865110) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 927820697673220230) (lf 3408241) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719405) (lf 138554572243056) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1022431474689376278) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 8560145030894435418160) (lf 8389533805) (lf 8389533805))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 9298122882434240004148) (lf 12013854871) (lf 12013854871)) (node (lf 52232641372183) (lf 846777891659677752) (lf 52232641372183) (lf 52232641372183)) (lf 2007251)) (node (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 8043744299713359953998) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826911) (lf 8560009903114404757516) (lf 1826911) (lf 1826911)) (lf 2072801))) (node (node (node (lf 1187973) (lf 3260741) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 113263388508236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 846753702403866636) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 7674584212968361459744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026295952) (lf 9371864818334892130348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092566125265038) (lf 1022439171539320858) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 7674701321951836094524) (lf 16980484269) (lf 16980484269))) (node (node (lf 6107127819) (lf 1026919680013271092) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 8855355991966666555450) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 999902478013808700) (lf 999917878962077846) (lf 999917878962077846)) (lf 2007269)) (node (node (lf 125906229502117) (lf 1080987064797626464) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228259873) (lf 9298194954321929224270) (lf 4228259873) (lf 4228259873)) (node (lf 140202833862863) (lf 7010555459613533536270) (lf 140202833862863) (lf 140202833862863)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 1135039055815114836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 7010483405318030360596) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3293529) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 15435874388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 7305766425083811184672) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8412634127599762243630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1022421580024102948) (lf 123709085556881) (lf 123709085556881)) (lf 17114718415)) (node (node (lf 2214764557) (lf 1026932874152804428) (lf 2214764557) (lf 2214764557)) (node (lf 4094124085) (lf 7896134317226884448332) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 1044959923018727518) (lf 122610245066907) (lf 122610245066907)) (lf 1040507))) (node (node (node (lf 565253) (lf 3359023) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 119858445107246) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 7231970434992514236436) (lf 811075) (lf 811075))) (node (node (lf 774698310208405636) (lf 3424615) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 139652607492186) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 1022431474555158548) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958115) (lf 7674674293757002055728) (lf 1958115) (lf 1958115))) (node (node (lf 14429642899) (lf 16912539772) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9371783757939645825076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 1044959919260631078) (lf 14698569875) (lf 14698569875)) (lf 16175145137)) (node (node (lf 6509830161) (lf 125353251864660) (lf 6509830161) (lf 6509830161)) (node (lf 4094074925) (lf 9371927886321861476428) (lf 4094074925) (lf 4094074925)) (node (lf 745549) (lf 7674539165976971395084) (lf 745549) (lf 745549)) (lf 14093884496544365527102))) (node (node (node (lf 204805) (lf 3506491) (lf 204805) (lf 204805)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9371981942711529554020) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229124) (lf 8560172038198548529174) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3539313) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 7895990184446622285868) (lf 7583703085) (lf 7583703085)) (node (lf 131406606508239) (lf 1022405086678351898) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 8191291214212866113584) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 1144008872278605868) (lf 14563877015) (lf 14563877015)) (node (lf 101167016493206) (lf 8412724202890844700724) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441748167) (lf 1022425979412856888) (lf 119311441748167) (lf 119311441748167)) (lf 1859795)) (node (node (lf 55528894308389) (lf 1008926169741606917) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 8855401038958056620110) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 7231916387398939181068) (lf 53332690001999) (lf 53332690001999)) (lf 3195139))) (node (node (node (lf 1253521) (lf 3211591) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 125358016593996) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 1022425976460066828) (lf 15638077641) (lf 15638077641)) (node (lf 1071983720075411622) (lf 7010555469509138186272) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 1144008871808499756) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 1022413883174158368) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 7969876248729490063420) (lf 7584211047) (lf 7584211047))) (node (node (lf 102264984453258) (lf 1144013270325116980) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 9298086856935755857978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 1022424880303865918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16443547829)) (node (node (lf 8412526040113556504708) (lf 1144037459715145824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3825606689) (lf 1026938369496236116) (lf 3825606689) (lf 3825606689)) (node (lf 140202699579599) (lf 5903633724897170210836) (lf 140202699579599) (lf 140202699579599)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 9298140915524447191126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025179297) (lf 8560009907512451268628) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 119861129461846) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1044959917650018318) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 7674728328156437577760) (lf 892971) (lf 892971))) (node (node (lf 83418980840614172431630340) (lf 15033475168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 1144009971320127534) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 1022435873675477028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1974385)) (node (node (lf 270349) (lf 1144026464464650316) (lf 270349) (lf 270349)) (node (lf 33539064504365) (lf 9298086866831360507980) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868826) (lf 5903624713299868942348) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2089211))) (node (node (node (lf 1613957) (lf 3375413) (lf 1613957) (lf 1613957)) (node (lf 3020251171) (lf 138550143057966) (lf 3020251171) (lf 3020251171)) (node (lf 118211393167559) (lf 9371972930014716657754) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 8191201126827155750932) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401540) (lf 3260777) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458746023) (lf 138553498501216) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232238784583) (lf 1022405086409916438) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 7231970450385677025328) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 2214797335) (lf 2214797335)) (node (lf 12819308723) (lf 9298086853637220974644) (lf 12819308723) (lf 12819308723)) (node (lf 5973385237) (lf 1130506872374657072) (lf 5973385237) (lf 5973385237)) (lf 974965)) (node (node (lf 15033704592) (lf 138547391594580) (lf 15033704592) (lf 15033704592)) (node (lf 103916399665325) (lf 9371954907919625748556) (lf 103916399665325) (lf 103916399665325)) (node (lf 794709) (lf 6125039685380314759180) (lf 794709) (lf 794709)) (lf 17114587327))) (node (node (node (lf 335897) (lf 3408193) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1022398488668962828) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 7674566195271317061658) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 6862999537914772619308) (lf 97318524526737) (lf 97318524526737)) (node (lf 113813078204559) (lf 1022418280818081818) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 7674692312553558081592) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 1144009971790233646) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 9371954894725486215220) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 855787289937690684) (lf 119311441649815) (lf 119311441649815)) (lf 2007157)) (node (node (lf 88255274414891845003001860) (lf 1080983766262743130) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 9298140911126400680014) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 7010609501709550452748) (lf 69825364451415) (lf 69825364451415)) (lf 3416479))) (node (node (node (lf 1646745) (lf 3457359) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 13825114190) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1044959917515800588) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 8560081971703559094304) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 1022421579755667488) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 8191291220809935880252) (lf 8523735143) (lf 8523735143))) (node (node (lf 981886983751221386) (lf 981886982274367546) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648939) (lf 1144016568389894202) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622509769) (lf 1022431477776384068) (lf 123709622509769) (lf 123709622509769)) (lf 2007273)) (node (node (lf 88859811084653856798556166) (lf 1135032459349426276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441184869865881632) (lf 1144031961552699476) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1144037465621479630) (lf 5903651739295679725588) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p29425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc03982e89c4700ec01e811d079e388a82fc70b0ce94176290885c8d2308f415246578c761dbc3488656a0b70d941e7505991aa22ba3fbc04111ca1fdc06350578f3e1e8c15a83e2a0ab1bfc33247eb91c21fac0325039a0720192829c33d06ad414645688e311dd413e0aa8082855f0abc107504d9122202e472880aa07f057c81f48db91da236c3a549a5898215344d2480391ce200a614c5ab1851412e60085c7176530a62da85b1174d3086080812e97b730842e885d30baa2f6a610cc2117d217746144c218bbe17845e84c1d97ba178c60e4be19842175c5f04bcf8bb2176c5e745a9a09616a45de85af181916a62d385a91751412e61b8bb50b76301a824c44b09e1411e025804d06b52b961d683b115c9237647188dd0e95411647287f68fe7239c3f9504387c60d4a820c161207f03e4041503d809601341ab503b874e0e8c49e49dd81f6020a4edc9dd13b6020a4f3c9e313ce020a3f6c0650fda225281cd0390fd5224e230814d0c2e15f4281889320732384442503785ce020a40dc8e1103528065008a03010540d60788082a0673c641fc503182c6020a0bec7a10f4605ee0be802302f540be12083a706ed40b6297840d088d40ae1ad8353021e055409c50298f42168435d87c0a04f40442d186c90a6e14d4128824d005d1ede3cc85d50f6d2236471888ca04b03f4041485990ce216245cc8d51171408e16782a68f6f0f543db5021888a19ca47bc8f7109e1ece3cb87b30e8e0dca80fc52111d1407639382cd0585406e07e852501020bc280ccfc10d913ece3698fb29f5318d47d450178ef21bfc3d85015841a0b12809c0ef019d404635f87570b45403e2198664a01b19ec393500b831238160cd8e04a0130ecc803c2cf07f9401624284ac9fab11cc0414f158f463c4c1c88f15060e0c247ea50038fda0192789c7a30d8e096412d8f129097228c42547e58fca20b2464c6f90f611aae46486aaa0031b947ffc48f1fcd3ff63ca877b0f693f463d1875b060e0c247e885a49ff714d401748eb8f46167c3ad83928fbf1f7c4754ff989ee1ca27fbc2550d913fd67e786c887bf1e8c1ef87190f81226e47c889a9e8f1e8c0ba84951e8e3fc27f9c7970f6d3fc63d1825b02ea0e427f7c07b00fe06ea7f6c445037d3fae1fe8f2591d623b442f48a78e1a3de23f0c7e1114d0bb63d18f2485d70bb403c82ea9fd31e8c1ee87c09fcf1c343644fe5892212340174fe39f5e3f863cb87790dfe1eca334c6350cd13f7e31e8713088a19da7eec4851f713f6e11682270cb13f6631e8641041d23163f288c50d55227e3f0889e9faf23b444e4fd5892a3f427e9c09f02e63f46249802e9f9f122c243802e9f9b00ac0bc4fcb813e103c08b802e9f930f0c37782929f8f0abc1774fc585ae1c9a7e1c67b0ccd22de45b88fc9f8318fc320802e9f7f1dec2f187b09f7b23ac47688ce9f773c5c4664fb98de23de27dbc6f91f6b1e5c3d94fb385ae1ca27d8c63b0ee61b9c32c4faf9f4623da7d6c3550eb615c245bc8e3116d3eae11e82d10549231e46386aa9f5310cc334488f917223544474fa781ea0bba2a8c5290aa11ec63cb87b09f4b090c16a82a49f4723e4474483b91aa20ea7d0c83b11aa23fa3f6c8cb0fd93e7e182875d02260d527cec40508910ace026866d0566083a19ec03d044e071c0fa433386661d4419e4f9b81f2070a05bc039050602da7ccc52f0b3d3e5e086810b0eb93e5617d838a9f270be41aa4f9180761dc40944f8f8aaa1d727c6cf8d1ce6089473f4f8d8442088c7444f8b8076056c04146718c7a19c43644f89838e07cc0f88777066d3e1e0e381f29f0b1dc419b4f83809e102c24284469f030134125824d041d3dfe114822705253df626e840b088d0aee15d8387039a0972787cf0f1ef6113422584d1080a12b27bdc46708d212b2787c4dd1e1d3de63d1824f0d913dde3898f75890a1b227b9c039051a12ac05d4f71809a08ac0414121821204827b7c10902b604827b6c24b0de23dae24486c89ed315843ae4f6782be06e27b2c46909a2148a7b1c04f08da020a7b0c28305e13d7e31e879f0eb93d761448f549eb7042419481209eb33d5405c86f105253d5e07981b89eab00e405b481991ce20627a9c15f0381001e00680070002019421a87e710eb239443a4f518a22020a7a7c47701053d3608381269e671e842f58f329e9701dc2c64f498e3613c2290c8f9109d146e28d807b0a413d1e3ad85a49e233c442d24f458f2e0f6438382430f6e3cb41bb4f238c661da436c8f229e870bec19d4f418c76195a79fc7a10912168a79ec79d0dda12243d6874f0b453cee1db81d9023a388a432c90107fa1f8e3f188649e730c043ae4f37884200ba79ac7a10a5e17c4799c48f0b393cc63d0852f0be2123c2d24f2f8eca1b741dc87a69e531e8c180838a9e431e5c79748518f2e3ca43f288e91e4221443ef88fb1e5f1ed43db873f0d3a1e9a790c3750e823c82796c8fb1e5723b44284f298f2e213c47b83750e8e1ed2793c2f506e53c96180825507153c8e0ec864c9e430ddc34f87a69e3f1fdc4728880918f23b44634f1d880a119c3b784289e370b3c38383d707f21ecc78cc85d1e2f23e447b4f158b461d6c1c84f138b463c4629a8537005d06fe31e8715041a19da0dec1bd00ee06fa787c40b089d3c3603b807d05e1) (ReplayFast.packedGroup 6 0x4066047802e9f5707bc32c4b678e123eaa584c6790ce92b8e3638296877b01e403e81ba87770ef41dd83b716110ef65b383bd15c50e1e0ba8173070e4062872c07b0381438e03b8524a1c30bec19b50df86fa05ea86ec28b0d91436e0f790d98dd6197a86bc6e9085143561e087aca1a70bd41bc4377873209041bb50d18e361b22867c24f071540e681c8500a19b093c7ca50cb81263d52864c1e30525431e244859ca18b111427350c388121092860c6dd07661e9a85fcf2d0f6942f67d787a6a177072c0f850b9880a111a85bc71108d611e433950b5882e21cc03250b18dd2108c7a050a991b623ea84dc097019941be0ad8124a01f1b5c80747f98fae1fe282ac097019d4126282848509cd40fe07880d2a05f03ec0dd41f9845e07e2815c2370d35409e2f4852f0b39403e20a86489f5708f435544e98d7613a27c4c40508953d863ea87dc9c470c2c7114f5b8f42409a7acc04921613c9e31d909a9e3700748244f11a08e40aa787c7a11e21308601e8f8891f300e47ac48ed8f2e3c6a449c0e71125239e3be900e91cb013c78748e38c6a42a2470c19920dd237e3cd8f2691b3010c61048d58c6a4152157c04d055d234e11a903e91971e6c81748c38dfa3eaa094c039025123060ad8f5a917f03d47b043778f360dda324c6330c91199631a866483bb00d40ee41df806a077a0edc03503b5107601b841c883300dc20c4417806e105a20dc037083502be01880ae825f010c0974131808604c2096c0430259047e019811e818b010406240c980820322063c041018d07fe02281fe8403011410041fd808a07f2102c0450409107e01b841e83c300d40f04203808a080a21bc047086d10e60238438886b011c21a443d808e10f221dc04708751ed63cb87b48ccf18d4333482f91da20ba455c8ed11551fbe47c87ee916723e4459486f919621ba413c8cb104d2076465881c917b232c45f47fd91961ff243cc8cb10f11f6647087d890db238445e486791c221b2412c8e11049203e470880e906b219c41a46ab91aa1aaa456c8d511a5210647188409117238c44548a591c622b242dc85b114921ce42d88729147216c461489990b62262444c85b111121f642d887c90d7228c460483d914620f2414c8a31051207e451881e8faf239c3eb482191ce21aa3eac8e50fa91fc647288208e97237c3a547ef91b21d2a032c7f100c91fa63f780648fcf1fa403247dd8fce019200ac7dd00291f6e3ed80148fb31f6400a47d78fae00527e1c6f70c6a3f0a44ec8fb11da22742c943738f360dca1bac79b06e90de63cd83788f731e5c3dc45938f32164a325c6330c951936319864ca14f013c85350a580924292809c0492025417e31e905ea12f141c84b50818dc64202816c04f20590ace11482b2816f03d405b4fdb8c763f6a7cec04f1f393f261278fc89f7f1c147df4f998f423e627cac7a31f293df60278f7c9f0f089c7c342bb813a0aea7b7c03b1edd048601d81209ee703dc7b9420f809a083a225c04f0895113e027844e8893013c2244447809e111a226c04f08991f063cf87c083e700f40f945a18f4216822cfc7a10b3d0e4e3d183928b4b1e842d2459d8f4216722d1c7a10b4502f601c80bc817300e405c41cf8c82073a208c63f0821049e01d8126824700ec09140d18092034233bc63d0ced3d3601d8f4c8273012c09c40d38092034a066c0490199033e02480ce817700e405d40bf807202fa092c03b024942ce01d81288cb318ec32c465d8c76197233ac63d0ce919ce31e867283e300f40f841f9807a07e20fac03d03e907de01e81f6884f00fc2134425807e1092215c03f085510a601f8428885b00fc216438b8f460e2a1c6c7a307190e3e3d1838e87231e8c1c84f2f8f2a3cba32dc63b0cb5197e31d865e8f5b1e743d644cf8092133a32bc6e10cad41ae372906aa0231e848084fd9809a3f6278ec03f1e391f563ea8014a163033404c809b81361b22857c44b0c7e10343ae50ad8d82096c12c875d215714c4299802ea1531bfc33344cf81e2133c85250a7899a102c22450a58136033a851c25507b60b1a850c049009a0b127d1c63d041a3e8a84fca8b0bc62aa284ec6d903b2099a810c70d0c7a1a34810508ba116013c2b7509b8c821b040fa8294a1331de43bd8c2ea1230da48485093826a424a824c02709224122845c56f0ad610342244bb582c2070a5d4d08b175216cc5da50978e1a425624284eca127161c2b7509186ce020a847c19b033e36aa6e3cdc7034a385a846c01d003e05e2845c5c90b6e301a844c1b3157d421e12188f787b21c1c427c79511ed1f963f2884ea10b1d8436a87a78f2a1e9a841c63d1f45210e421883391aa20ca840c039007e145425b507f8316335a83ec61f038141ee01d803d0ee23d0a83cd065120d41de78c83fa9e4f090c7934fa38d1a417a77ac2730d9123de3d38fa311ed3bb67768ef490ff235443f507587ae0f544ac4eed8c8e3bb2839c5df0f6141c68378dc50316396a837c183032e36d2836c8f50fc60fe27f1c7951fc61e9a2abc5570eb920c60ec8830915f22bc46a8842a0d700e401e82e104960a52418c7690c661b64167823d0756192c13388ad11c620c2832c77120c91a461678690a0d320ec42a506787960a62832c03b007a0be4832483791f220da832c3650671418e1098d36a0c3)) (q (ReplayFast.packedGroup 6 0x1e0c3ae520381e612ca900c6c704b23fec2ce51ff891216827e8c75b1fa147f6363825904b63c3a8fdc0f9176947e685e87b091cf18d447351f782a604e28fac75b0b2e3c4c1c951f3a1823ef47e251f18be61f028f7cfc11e7147b673c8e9907d63a128f5c7170f813f462d284951fa147a62978568a3cf078c8e050738ef641ca8f2c5971e29478e105802e9eef18f47bb51e1882619228efc5e91f31477633d91db8dee3f128ecc5e9218d475e7da86a506e5475616b82669f8b1b4c7e251d3918a20b28e8c6f907aa1d228e7c68b0f25473682e83f8a3971e7c8af51c985ae0fe28e3c24106e540162829004a38b0ed484251c38b9628ca8e0c2fb1e860cd40ad8122a37f22ac46751bd82c240ba8ddcf171f6946e61b28f92a36f1d941d187a69f5705742c64afd8dd63eaa57ad1b715fa2bc42d58af495fb169c2de8afca36f2bcc57d85b115fd45968b28424a36b1e143ae51b38052008c099912ea3633e5c8cf51138896111c7c191128223044c088875ca35f023c0758f55017244f406691ad890a1c6c8c147ff90fa1ffa8d5c715058546a607681b8a2b7055c8ad51a78a824696080811ea3471ab435d84b0896f12dc35984aea3430c1c12c8390a33f0564091519d8cc607fa21dc66303fe10ec43e882a9eeb10a421286e91ee9466e3f881fd053a03328ccc03101c61f728cbc6b50d8e12ca8cac3290249464e43e8814a3231504200841689df046c188854106722d0a274c4e909dd20f638887c085b71fa441e82daa31f03f4292518d81ee148a8c5c08100fa16328c4d16f0a49442603e9108a30f04b400781fca12b1c5c84a51858d5a1aec25951838de243b28c0c08100f2148a8bfc67b08311fde04587f6a2fb041c091517b8d9e1d941d787a6a2f30be41a951778e2a083433a5175915a218a8b9c6b30d8e0a4a8b8c6ef0eea1eb28b7c4a509561b228b6c14902021534097516b8c4e14928b4c79106b1459e26a80d0a2cb16342828446a2c704543ae51618e2619d28afc2f90eb9072e0e581f4866308cc0148f970662457632981f4a2b7157c09c51598dd2455e3b78658a2ab0424091434386861d728a9c655085122863fe88a08d1311243448522a2a3024405c514f813a05e28a6c1df229708043f88816a293202c09751478dd61b2413c8658a28b0c1401740c9810e03228a1c5010ff544fe4148202a27b023c07580ce8f673c5c29087b2a277217c42e8f2b1e2e1eca3cdc75906ad1d263cd87430d56215447f87b28e871d0c3a491379f6a417e7968372a0af08bc0fa50399fca444a7eac23103e534ce01f8fd48023400c032881110fa04bc008843480ab1c3428386e300aa44ca443c52f0ad510fe3a3837280ab1c342838485087e13b4371805520ad10fe02a86e30a0e1c343c6873d20ae141c38686e30f1a1cf43df8055090a448c275804f0fa21e0c47288870f4644dc1f1843f05c64242443c04f046a121436482ab110e0cfc7b490ae91cb0d1482f488780f6119c1748275096121b6082812c8ac3022c0634501901e04b202ac78d0ac2141c371870d0e3e1cf431d863f090a44ec02a913c839311846c840558972121431e83452276072427688e51a6608d431d8641092e03d48948887008a3d4c02a8c9f1a16364469180dd029a118401a903880ab011423282190d0a21b4435888500aa341468e8c99029a00d406c87e880ab140402c8055227d221e6868d311a6e322c10f846101ba1a14280886b110d40e61099038a27f40e406e80e7190d34ce11a863b0c82125c6c68d331b2a08642318c9b01ba14044428825227e44a468f9141838a080289fc63b0c7e44f62588467085107263a9863d090a138c07781c8a277121489d84ea8ac3141c37184850e1a1584275878d0e7a44ee07782b5019a023c25951399b1234cc3318d94a0af03bc15a90571eb144de3d090570bfa13b289ac2b5019944ce3c6873ca2631b743b187a690b7216c40a512fa15615aa46ac7791fc222dc46a512d84860a9a0e4c2b503923e242589125811e03327c4c4671f11072611a804f090a448c220843f010605542b5874f0eb61d5c0e49125085212c2472c5ed11c944ae17083e283b707140ed512984fe07ca893ccbd0626348a892cf690d9213b413a91248393013c31d86591ed21b243ae81c909da026485545618f8e1e343c183690a0e1c34371873d046a013c2429123224e110421f808301de03d417184ed096215841f18f390c7610a2893c5070e1a1b8c39e8235009e1214891912705ce3dec84851278cc2121489288e509d942c67a090b11f11449615a80ef05d12b7e1d9839d075e2b7a891c03f007212c2890c7a305f61dc41c886c10eb93ce63d18f38a23f0574859511d849e0e3a872c16121ca1632883c301220d446e1848390a23303cc05f51178e2644561058676a2271c4c364511181d602fa887c11d062d2ec627a8bb0a21b0c041aa510b86020f741c650eb8dae43aa1bac2f5072e0dd2884c07705dd441e1ed8255072544168268578a207043c09c4b7586ca43da5b7cb7509ea2dba880c077024543fe38984450ce543f60ec87690c9543ee1d188dea1f31c1c7f950f785f23e1287ac303041d43ce17c8365066943c61258296a1df1ddc3ae50ed84961b22875c4150c9943a61c0875ca15b42b41c850c58e264312873c7771e81) (ReplayFast.packedGroup 6 0x44960759124a4f300f401c8298a4e71b043ac863b0c821d3414b8293080649ca93bd2771aa20fd469c527787e60fdc69e50578c76190482b527582460cda938d271066d49ce19b81f4a4e30d548bec15122f949be0ac81c2a4db054c3cd526ba4d632c41868ca6a4d70c3c1888d14a4d3400c4248362a4cf056407981c2a4cb01f40f490b2a4c733e467e83f119ed49866b486171ad9497e10f82191a19497601b80351a31496e231845f1afd491692d81992489496e658818319c549660ad9154a4af18ec31f842aa4ab037c0738c78a4a7008c09152518ff6031a926d2412499493e15a82eea48349046388197196149060cc9240a49b33f4925cca503463192924c01d00ce02e2923c329207949160c38ca2a487023c0685241833a317a6c9cd931a9a085469b4d9384460864692498588d62612306c60d1a0e34243058d048c1b364c6c6860d1b1d364e30b860f1b2548fe408812ea47b060c677523b9a02060c6735239996a1534650523796ae3292917c18919dd2f1e25f8549178d489e0ac90b2a44b04bc8268576a43f447c683521d8212049a0b5c7cf02d542a623789e4a07b18ec320922e9ec331b40cb8cac988f008c05c4c338c8e34025c3c13f025d2dee437881096b3011c0218ccc96af063c66b4b458c2633e25a1c7570c7a18fc2b6856b09a211225a0c7590c7a190410783e106a92cce30a86131b1927b631d8641046607d24f4c4d92279279631d863f08512766037807901ee03f47934981930233d24ebc86b0fd1261631e863f0ab6112a4c0c6631a0523560a9835482d71f340b548618eb240f2201c03b244905b66918cbd062235720b5c6ef02d61afc0b6803f007201bc03884b5038600fc03a863d0c7601cc34d8039007a06cc6808cf318ca128c4cb86471a1505b60b6816a82df056c859416d8dde0f141e187c302de100c0d9863d02da1e3c3c5911f19f2342c65288d519ee0fac4308ac91fc223ec79585bf16f6311c5a24861a23e329431d863f0e46341423a84291a02150c4c08b4310c20a2491649818c8e33cc144886091ab0a0c430416d9a0e184430285ad0b7e26040b683d514b905b637c8d051a0e0e543ac863b0c7e1d347f988d511fe0d7445687930cf2488423b816d0e4a42cc21482890d9a329468084ef19e5260631e8ac916f62d14602901707aa404447d81671e560dd246ad0771fe5100e0d985bf0c62100a322c46f01ee12a429246318c7618f46098c190cf63052201c5bf0d6e1b0431d863d080605b43c582831a0e33dc30886051a0a342423b80f70d36148c11684d919ea321c162829f163d100e6858189033627c46788cbd00d204820b5c3c3078a1bbc90e87cd080605aa0b7c9e902dd100e31d863d00ea01cc01c869b13d905ae32289e502d605bc0b6874d10c21e4c91090b306c3066c0cf8c5e82df1d3490f836082db342c63292210326069466b8121194905ae32289e505120a0c854816f080633dc67c83eb16ae05b40b5817b19ad100e3a680f306c32d640e181d5a4421e4a0b7d011037a342c3c592211a0e04849168ca50a7e2d020b5c6bf0eae059c2d1816a82db0f54531416b8c7a05b45c38b33130226145c48b830dfe23547f0876906c20d7c366816b02de23fc82c88ad0c92192c392872708b610040ea416d8f2e18c431e817102da05a461a89d713b22d4c61986f90d9a0bd43b4836106be1de47f088ff11fa416445688dd0c92192c39287270806116c0eac1d501d23d82854cb85244242cc0cd9226970b35741fb8d4c93cb1d3433c89e50f260f545ab8b5910c20a2414190a9033648a46268b8507ee057465552298c7618fc6765227970a32b2854c63b0c7e33cc3238d0119db11c42144b858312066c1fb8b84989b34443238d54970b32ac0908cdc96b3487c5da486190c231940c4819b18c6481c62f4861833e064c0d28cd7240e3292322c3950f1a1e3c32289e916b227941ea886096b3342c0cf8c7e93db1afc31d863d007e27ac4f189ef096a19ec4ca8c7f094636124f4d22902be01bc0e149e58c7618f45c38b850cf62e22430c35d0c7a279463283fb10be21747958f171fc22e1c5ac819306e919161ae83950c7a00e41448283245227b49138b5713ca33cc1fd864510c2217c42e88411e563c5c7f08b8716b20bd467649e596ae27941ae863d13d22e245ad8c4d05ea1da47f088fd11f621047958ced862e311e0c7837496af1afc3ab863b0c7a2e145ab8c471fc223ec795837502ce05c42d18c3093d31be4318863d0cf619fc3408b8713d22d6417a8769035a06bc8018895215206240cd8ced1ede32e2854c7970af615f43bd852921523ed2913cd0b124627c60c4922693db18ec31e83d5170e2e145c4867b1a160fbc6a649e58c7618f44f289ed0cf627c291ac0f70a3948ce1078356a4632a842f18a84a45f08c40fa4c1d8f5e2f6c60e522d99f233cc1888ca4a457362c6c9854d19a548a690f8f52a44f33c40cd819f197a31fc912c109244702447e052218c7618f403f807d0d35487e03c80f901e63c9a90ec7c31581486e07e8522a4331dcc3d64afd8eee2bf2882d105025d1fb63f68576a42f1ab435a82c6a42b1bac7a05213880a10a2908c86f1129483e24784eca41b15943ae520b838e07c2904c0f51ea90e2e183825907152c4e27d84f91625481e0ae8120a40b))) (q (q (ReplayFast.packedGroup 6 0x3b0c06a813d008600cc19880ff08c2400c402811f06221e34759429b9c4e080c26687871c9a04f4755833101fe057c7598311023e201c425836285230a4435a829a8f0f007c0878e650306062c73a8dd502a64ac2266c07b08a211b423b847908e63b047618ec51d7e052434484cd1c991a2623c8ec508e63afc2368ec1080211dc761845100f6008c2a6878710ea4ba4335c4b909824bca266c0330662008c69e8d3f021e39940c58dd5235e02e46f684970999080e71382031c9a194e0879302899b037485a42039c4e0cc4011802b027a200c760846d16f63afc329845d08b63b14761915d1cea459c4008813105213346f684d508920344330866f053a080c75844cd827a1174762845b1d8611b48ae8e7522ce200440887fd00ba008c0148d3d1a7e065c6ea8f730cd612e426684d30ac21b247328279022e04540f890ef03e519ae00c8f6308da00a401584470892160c33586890a3a07cc13c916ea2cf116c76180f7032e37528aec16101f64b3a329c8031d82389c09e804300660cc4329915d027a010c019833100323d8c0b08e75100220440d79002900303fc096465390063b045bd8ebf1c4e00a476288010ca607c48b6864f0c861504236813d008600cc19880ff004600ac69e8d3f2322107c434882110161f9c8b382790172444c2a3812ea2cf375414b80e301ae092c76191671bd9464601184970172128c6ea516d827a010c019833122bb03fc06a886fa5f21f72329c8010ca6190c71388031d822dec75f8541027a010c01983310046006418582ff03de469c19b880510de400c20f80d5092e3d8c05d815f1baa037c73a480196f63afc713813d01fe00a40fa830b1001200e401845316f63afa401ce2710061e2c7624f69a32610e25bdc02b22a5200e014802b261645b44068803027a2dec8d38643061607d23c3c13d00860cc4011847708e63b0c75f919923223752198c7871d660894764821d1d5634f469f83310f0e3acc1128ec9043a3aac10b8eb1042200a40158d3d1a7e389c8a98ebf260e07d48ae8643262a083c1828f69236a0a743c38eb3042e3ac49778e4d00be016c07f8d3d1a7e045c7cf8e65057a37b48a192929ed31e1c7598029060a089476492ef1c9a018c011801f003200ac69e8d3f1d8a2dec760930921563da42b54b7b8a8210048b68b7b08354c563c38eb3043a3aac1128ec900520844983868b03e94c4e21c887d102a04ba988c16125614c1e3c382ff1f094c160118f54a42348442bb47878046007c00c8029005634f469f8305260e3aac109821f1d623b24982866f261242ac3c3875ca60b4c1c755821f1d920c149778e4d00c6017c07f8d3d1a7e3b043c387911f2e3b14713854d220a150475f802b1a7a34fc23984290ca23e5c982875ca61f062c6ea530d88e610a2985d1531d7d4c26236844aa60f0c1410880291a7a34fc983831d0eba1dbc0fa5307821a4c1608b8e272607063c73253018f1e3b1290ac1f1242a07d2400d1a710024be6405812ca5eb060c73a52ef842234f469f92f51d660d24758821904263b249778eaaa5eb4bd469e8d3f042e08741128eb11d564be476452ff803e006423789dca5fb125c97dc0f301714be69568110a5ef03cc7aa52f59a7a34fc3b88110a5e7033c6f652f1892e127c05c8dd4a5df044c0148111063a4572976c40508ce1092450c4710b19179e06e84c30c0e164406388a10bcd4bae2fb91eaa5d3115421a52e78472020a972c0ed03814b8e04380d7018d4b860888138a5bf0d343ae52dda35e37b296dc08f01d602e296cc40125af153c21a52d5820e04e2969c2331ec524ee49d8939010523e604888f8a547042495152d18ee20bec7c752cf8032007c0414017802e007404152c7a58e048a195cf9702450c76195831d0eb94aae08892aaa59b11d407d851ca597101c21352c9824a4b1e7c88f96a16b011c20090b4a58b0c9c83752c3864e3dba049c093012a1b22960c55d25694afe23a81570aba163295ec4c3018d454e2399152a417089c90552bb8982031a95cc079010202ec0138424a56f10043318436815f021c24f80aea56b055c88152b381d63d52958c03901e6020a8b5c47522d54abe2298401086a105c4108876a2e30e5c1e988dea0970f5412087b298530f148b84ba9881210aa2d4cba90b52412c2de85c117492ea661485a889cb2ea42e585b90b9a2e9226fc4df09ca1b2215cc2ad05721b228c8c45100f621a48c884970171110e13080ae84df00b4221820e84cb099434f826ea55b194c19e52ab82ae157409c52a9808a116433187e9254f20a410052a58ac6044c09c52a382ba048a950c4e3088d3d2e03d8f4aa53f084c0e281dea53b138c82a400590f2400c0028434a537148c28e86e309694a6604c82ad01a14a5e23384e321713d3e07e8f4ea52b00dc22e9002a527022c0625291865a05ba470c8e11b3a061c6d1528f85260a6407a80b8a51b1b0431d864124d602e403c80f503ea0a4a945cf7f055e0d52944c36502dd4a1e0938123065205743c95283812e3f02911d249244549ae36092829aa3012403382cb05dd32b69358d111aa20c4c656528581b232620b5c6ef0e9a05ac3d652838532415c14b52818e46341293fc365207949f68be8cbea4bf04f4080812ca4b7496c6c2845b1b21418e92f90631a4549ee0a681451971) (ReplayFast.packedGroup 6 0x11a42244ec995562a342ee8ab68593411440580c7001204b2160c2c90d7a0b02760c6fd054d3ace34591769d631b9c90c4e658d6a1eb2726c9011fe534fe2d085a30a5e180269ec7a10956024480880928f0b1e142564ba782a62e9c09c85370b3930de86b84b2895f12bc25986e9242530367e08f1d080a1d74183802e980303b482a4ba782a64a9488185a296f714bc2f9859c90df05640919155021a168a425c027005614d40bb85a2903b03cc401c0911ea9194e2d686528f1330042e58c36814302cc12880a08f0f17342e58ba68f0b1bc47aa84b68cc3076475546538b7216cc606456188b6100425f92d6899b400c21dc8950af50cc62748f8925da3e0c38984ec84071094976840709cd078625480ba826344fc43d4007800e39340838652823f033c06684b9053a10ea003cd3d1a7e001c09e81410286389c75987891d89001e2668eb3000e047c762833101fe34f469f813104661e147558f971c4e0c441b192f9108904c60988547000e02040158ec90ac20ef41138eab03c2190c32384291d7d07860988547023e3b142668ec90ac2001c0158081077a089c101805d10063994755844b0cc23acc03c8331004634f469f8683117620643c38f971c4e0c440f0818b04be3d546ea480793ae1a0a101c02b000e020409885470ac23b2408f8ec500fa080c231845f1d86459475f4203800e00ac04081310a8e15841de82271d5600d410145618262151c003808100fa047c7628ec10a9e15847634787800e01f40958786900734f469f878106591e1e3a787510ee242cc08c45618c3a1632266c11f26010ef6223916108950cb608b9162823f04c42a38043000e020419880ff005615342a58ec11d8e111c08f84d11d8611841968e650212389c019886e865b04c42a58ec70a9a3b0401580070102151c22392a11bda12e408f80ff22861582098c131100639d431683bd000d04c676184cd027a389c0a08eb3100639d419680ff02610cb600382391d9208c4755822b1d6202040158813103e0cb475f8647253e0c2c913432da44e1094214832d0ab71ba432c44cd8086001c03c833101fe008c015855b1c4e042c08684cd0f0e04bc408880b2006466401a8dd51eaa4994755427984f21b22009c01303b9201625f92e88ab700cc0218007066200ac402881d0f0e156c8018ebf08c63b24116823304723ac47558eb3038a0c440ef86432619201640880ff025d200e0c48e650212066c7134801838a07f22adc03708b6400a00cc01f0032057423a8082800f001c0848e650ab6062473a466b88d6020a328c08b2575133622884631d9234f469f845b0999156e003810d0216007c0158d3d1a7e05643288ec30cd64b3c9588dd50ab6118c22d84cd1d91156e0848e65020e39340768ded011200c406a8043021a042c1988d3d1a7e156c76088012575156e0848e65020e39340188043066203fc015855b1d8a050c3ee90451016158409784b90a8e111a2adc031020e393402181091cca043408583311a7a34fc2ad8ec709861584400c7fb0fd6050475992910eb919ae03d800702b219ac0e147898f123e5a335c66b0c563b12335c4510ca23b0c00381071c9a010c19880ff0056050c3358ec108ce3afc01b88010a8e152c763811f10dd200601b81071c9a050c021833101fe04bc4088787200519ae00386511d86041c726854d0286114440088910c2215ea328c00702b2041c72680430662007c00c866b01f64bfc76280831d7e050c2288469006e3b042a68401100221a43ee853d0ca1200600381071c9a03fc8a446518046105c24b80b901563752003c653000d15e673292f51c4d06ee31181ba823f200c2348ec301c603746ea8ded09c644f2003ce4d000e3b1408f8ec10a9a200220fc4a90171047e72680230af201ec23484671d863afc9788787000e3b1471385410086047c76484650ca200cc198802920061f9c4028821234e107c18586430c8e07d475547879a7a34fc07187868af315e42a38e4d1003047c76480071d8a11943288e2701fe14fc88245799c9a20040158043023e3b240038ec508ca194471380330662204440a90031132200c763854b0a7e15e2401c44709a24a8476180dd1bd9200672686511001080e19880ff008621ba003ce27000e080a344c7810221001e0038ec70c3e06f2003c6891d82194c7268043023e3b243358ec308c605843288e2700660cc469e8d3f0a9e12fc00384711d7e100421a88750fba46643c3c0dd25ba3752003c4bf0a9e010c198801f00324ac40418dd501aa03b48cc80071bda411495d46898ca63934021811f1d9219ac761846302c21944198801f003211ac95880831baa035407691991bda4114043855b257a3b1a2adc46b02c2156c30f858c8ca7194c71346519c4e04f4726810f1cca1944987466b88ea4572328ce27027a39340a38eb302923b140a28e7500c204ec08f8ec90046007c07992b108d611c423a8ec11d7e3b0c200866b25fa194443b88210a86105a328d2b706923ac214dc4d5019d047e7138d3d1a7e047c101829b1baa062c732810f022e045472688030d1200ac69e8d3f0a82133675f84290ca21d7214dc01f053614fc762429b88f24c4208fce27023e080e0cd8e74823f389c26687871c9a080c7558d3d1a7e063c7328117022a0a6c967811f100746d4762411f81f6)) (q (ReplayFast.packedGroup 6 0xbc0f18334a1e71dc487953ab8a5e1d729d4c5e923d14e9e38d848f0d914e9621484b6a7470f4c52053a1841a0d5a9cfc3f107ee3a529cec24107320ddc16b88550a4220cc42e939ba66a067c1fe539987a63af2584c6fd107622b44618b091f894e5e3be88dca72b20ec45682a50e4e2c260fd8b08a727207c3ed53838e2219d29b6c471084947f624291fca5eb092c9b686f1049618ec86d81ef25e94db631d86eb21b64db49c1539185ae0ff29c7c4b708ce12ba9c6c03d00720a429c5c71907c21f029c4c4990e514e1e013802b02ed4e162888428a707436c57e847308494e0624284b2830300ac0c0537f865a06029beca6b26f70e645134f6b8dc63daa384c0ad0dbe09aa153c7091d960a9c2618ecc85d308d41745379959e0b5451f5377a43a2cb29bac3ad14a94dce12782fb077e0e42866c3bf21993fe637d8ff8a3fb14142764fd18762289a79bd1fd1fa20e423bbc7771e6d4dc638b8fe8a6df0f741c986bd1fd13b76884934e9d6b024c05c4e839dba3ad41fa8e82a51f4a3c0488298a37f46fc393536d880e1b229b5c0f5017d399635686bb09593696732839096172c2c0cd8da4a6d31bf439353678d1619d279bc6e91e823cdc32c42ed87b60bb29b2c2d714513f360138fcca6c7019444484fea6c301ec6e3c07f03713696585818f1cb12cb66e3819b033e3692585ce010312384256ecb2d15ba2c2a403c463100d4d7e0ae81248cc30eac330422b8456083a9aec6bb0b494d6e07b88029e1310cc784532f9f0e0b0c165822f265d4d668be8338a6af1b3433d91dd237e43f2459c8b311994d560fd82c305821c6c82a535382ae04e29a8cf0d269f03e40dc51ab841a46aa9a6c23705e12cb616b82cf16593a1e74383eb07da39ea98ad3150b394d2e04f809109654d261968178a68f4d043ae4e879d720fbc7435345a2fa3e4a9a1c0fd05e14d06207853891d723ac36385a095bb0b5456e533f8eb60e042d14ffb8f460e4c3ae832d02ea3fea99ec2c320260b2a99dc30725520e4a99cc20905893f6e7ed820ea66f3ca435e87c0a66b1b4c1355333896e12cc01f8fce91b700ac2ad47998f3214ac46d533185964cbe07782f09e6f079c79b532d8602441c29781750a6a3c44104802ea12f12143719097256612ca93ac09101793f567e288c511993d0e17d927502123d0c7ea8336a4eb0bec8e081f300fa08c493a50c9849a4322992c2f903c64c92995c20d26060d6c1a9802b2653055409c53278cf21c9a992c2530412073a991d177037e11b48168f7d0b454c8636a87610c954c7e0c283fc9f071bf47c1531d892a00ba98dc5350926167298cc6f109694c5e2448fb8a62b1d5c3644f518a2e3d428d0d2a923414c3e1d582cf047a427280ec71522ee083433c901ca5e323a435292f0a617093c794530784961b943645303837e45dc2368446a01b0b5480647038e0619ec7c148a78dca123c45351d98a5e4762968c30107214aa6012802902f1474e38382d510ca3fca6e9c2d1047a474c13543b7815a0edc6e943b9877208f41688f2f213a4a3641a88f4a17b42f47da50fba36e407c87d51c785ea0e7c8e3518981ee462281cc63d207100160218004a15b1e8c85643878f460e1a20bc45d082d480610c92a89aa301ac6a8425b84b64802939c6af24e5451e31d9146a15f013c85751cd872e473285ac6cf21693e0e3678f82a0970e6482551b38f464b422f3c08b0bcd42c6357928c9e4f01c48d947438dd242c2350c6a10e8530863578f26844f089c61052d782864b5a010c46f0041277602589dc8ca30374328444381c2110a95dc0dd25754af606e92bca56f117c95b40af81ba02ba980c5c50f0d4bfe31281bc9097124c42552238072488a8cec21923394bbe07a92eea07f136481f526588da49928dac2332369028624580a0a5ab054496a52bf8c364afa966c6292599076e10981da93b31abc4ec526b8d5e49aa8cac15b232945e61b2917891cf1c0447340c981ae0322894c22f2251238e3bc88e291b304f446c42af84520aba094c1590251230601d88c0917f08d445f401181d60042959c08f25654bf60ac9154a427119c909524381d6490a86dc77721b542e623390b8a14f11a48534f9d88ce3e727c3c03d1f0d4be61cb82d52399450e1d782d520da45ea17fc2ff22854bd68c184a7052947361e991cd22e14bce0fd8352a1e30b8487852f18a420dca34ec69d0d3e44da818c23520614bbe117827f05e14a460ad9290a1af184486b455b884a156c21452e988c203a43ee52dd81ee02fa948d29106554b5e2a68105025d0046047913d0e360332002c011000a000c91f52a18086050c3f550e783e2439c0f952998432191c949c1c503b9026e07780d12532026a8f1c04d23c549963378448a44f03c426c9054a43316042b752118e3613aa8dac65503e9469e372873ca323048c8598023259e07a47aa516d81ea200a8b3c0d7010e130c3078f1fa57a3c7c27f401982ba006409151658d5a1af41494021807e03dc25480830042109a8b1c4a925d9078607b81e09e9f08dc7a7515d813e0274364514981f6149220fc0f7083d450e17e802ea27f1b8c36451059e1e43be0b9802e93bb054c4ee50d788b614f424e8417a422105a7acc2b901de3d6285ac2d721823ef67de87289f070b543934f738c7e18f43ab85691e3b) (ReplayFast.packedGroup 6 0x8ce11981f2a0130c1c12c83929e4b024c05b489b8e0e4024792885d0e7e46ea351cf17113614b42ef86a320e53ea61308c648e031c047d4511b824e487488d5457812200ba9d5c7a127554bc61ea869d8d3a515c97887a6a96b1dc401e803b06712f865ed8be0a8071dc4a014a1785ae285aa59c60907f952c62448538a95f45d41fe4ef79c7a150c77b43fb876a06cc1fd4f25a1823c948044b678c662d9a878c6e521e152b635684e6a9571b8c28a94a9891212b2a53d3b7153952969db8c14a94706cc62754a182a615aa5b8c5db16e1527e54885df151d2d9e36c8b66a1f30f5c87c4faf9f5e3fca88bc44528be431488b81371fc910fe7f987b50d4a10fa776ceed1d5d51ce37c8ff29d830b44760542f8cf651ca465c8cb285d3fde3718ff6a93b1c142f087b096371bec37e8b1a9f0723c44568f82a9371ebc9db49d793ae1a12a4cc4e7292f11ac225549585aa3fe2a49c48f0bea1672973c47725cd524616b8ff8a91f1764a46c77b1191474e1eb91d2a91719e487e548985aa0ff28c3c2d5047a4cd2407c80f104a461aa43c08701895216141916ca9070564090548181ea0bc21fdc3fb2109370e6e181a51c25443e1d6910ea8ff121428384aca1a309548684ff78f463fda3bac79d0ee91c261d887088833117c20c4f6d8f423db299dc25926754dee1ce937aa74f1e849d34f6b8f423daa793c0691e4d4a6e840929aa1d71d9c87546698ef219a2443c5e9110d50163719404a1db1e74876500f8ece403a87ec6d921f951f631591fa89df0d742774c0d809e303208fc219023d423e8478e1d034a37329f3ca9f27ce2ac260fc5b3183d51ee2d98c44a7f31b9c9fc54798b9e1672a3bc7e506e551d637d84f90e4951ce37b87248fb721ac3ed547184860dca7fcc6d11ff151be1cb8314a8db0b8439e546b89f21ca2a34c4fb0da21ca2a33c6f90e4951963d0863d0e2a3db28f0c73d095a19e48f05225828648929c9c03527264a7aa31c293052e078c0178b5b0122168aa2ac48f0bd616925cec4f909f62e7259cc4fb1671227e3ce945490af124427647b990b2240442b889f0a5a177c3dc86a38d46164aa30c71b0585517e2228570a8bb09c414086c8a8b71be43828a88a8b31ba47e7802f084212b2a2bc69d2179515638d90eca8a71b343254269847a0b441345451824a01f40fa529b8dc600fc01c94052535513e3569185096a11bc291544d846a3e2a220c2fb067604248e0441188821042a25c48928861d3c2ce5449805205daa23d15d02fd51167c38356a5f7024497d48af83b243f44578318a8871bb43d6513787b21c1c1219136a88314bc79c543fa2ba05da8f8d1f10d762deaa1ec6bd052d50ee3728294a87308241a954378eb6451424985a4a63b4c6c98e859ca86b082499e46698dfe19a247bc3a704821b7447b54338bbe2a82a18c4b3173550be1d39130a85b1b34355542ba7f2020aa14c0ed019d2cf659e8b3aa28b0c0c8a2485187aa21425adc6c70926125493c802e8f5314bc3d087a921d23e6259ecb5b09ee2cf242dc0bd24ea02542d145e590b61792a13d04b1059232e80f88ca8dbf1b7ca0f5337863e1d725dec7870b922ef2885c3011fe2442c1ee91ef266d509678b882ca8471e1c8444ee19d8a0fdc7705421807a00ec19d541f8e0a11fc3a447758eea457aa0ec5f523d5506e29091c6a8330f5ca034aff87620ed457f4b8b876a0e6c5c54b5d876a0eb45ae46a18f2e1a82a03c7071f69095e80882570b454fbe28393ef280d505e37c86cf217950563d0870f1ed9475ea0a8a628ea31d4417987ad072a0dca3a5c85323ad1a86350874b11ba21648ebc8fd23ad1a8635386a0a82b0f54560541395822ab42f08a84a823130c5424ff78e1e3fda983c70f260d503e0ba81731f8150368ae93aea8171e7c38c8f6c87f73c941fd53eba7d60e4aa04c3830d91425e283909684af14d429b82570d914a6e03a803f007201bc94d9122a80f1b8c2839380a80b141c24284b095b70b5c16a8adaa6170f0c9855403866a4a4419d537fa2ba4dfaa00c1a31b614ffe3888672a1db1bbc0b590eca6d30b549b453fd88e210b29fdc2d50dfa1ca29fcc03f007a197a9fbd33d04123f4a850c2550e1e0b84850906b0f420f6c88382c302ea05cc1048fc11fa64c1a9fac1c705294fce24484b2a7e304dc2998118a7df4acc2754709847a0b3c384538589664e1425a53ed8d7e1d729f5c24f079d4fa63898672a7cf1d8c3ca93978a524e5a991d30326464c6a9f2c67927b94f8e24785a0910f160444353e1a2fa46e29efcf8706714f763b883650f2510663238418871f09541c9838f060e0c2499f86bb092a124c99e804d005d4f6e3a787928fd7118c3f551ef82e6165c8f753d98ee23ce29ebc71b09d94f5622e84cca7a72c0c33d8b068fef13fc3fb8880a7a31d443c953b78b964eda9e7c4f321694f3612082d706ee4c7c99a53cb8cf245da9e4c16706e94f1e0b383768cef01340278676a78b1b1c14a53c383fa209e4138810a78307440e753bf944a0b3c51e53bd8ec60ed43d351c9a1823c948e453bb910a219c20c536f86024dba8e4c3b323914ee60e890f2a76f1f243e78ad2a72f18d49cb53b59f2e049a9d9c8290fb54ec624785eb0b41095e12b8253005d4ebe1968176a37f1d9c36891bf201d4eb624a849305fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1e343c787d302d62b440de81b31a16341c5c282d719ee03f43088d048bd305b43c683670fa605ac56882f11ea64d946a68d5319ed16ee65585411a8515fe0ec8d2282db18f431d816d0f16360c2f4922110c22b4435f87590d5e1d345e6816b0f9e1eb45e188cf11ae3cac41787e3168a0d543cd83d1238a0f6c11691db0d3634cc62b8477095a0b5c2bf85bb15dd2d160b685e90c7a18ec5e687cf0d5e410c0b58bc311ae1f8c467882f1e561e2c6c192210cf2218456886bf24ee1a6c6998477095a4c1462b8b33168a2b749438cfea60b18ec31e8b011896313c6078bbf05ae1bdc8df4b459d0e315c1f58b44a50f1abc35f84ad0e9a1eb40b586b70d820f441a883db058a476c8888c571666319416b8d0109462bba93bc16d0bd22f343e786af0e9a1eb40b58bc311ae1f8c467882f1e561e2c9108ad10eb208b41a983d1238a0f6c8ed936518ad476e1ca816b16024f345c651c582da17a45e6816b0f9e1e2c9108add18ae2b02821cd832442070a6c1c63b0c7a35ee03d80790d35315e6a486130c2233dc8178d46978718ec33c8ad10c7e315c9868bc298af18ec31e8b0323b6315a5e1c6bf0d5e18f43668d7b178612b427987250e561bdc16b8b069af71b346bd8c4f160e13ec16b872a9af71b3437b91dd0e4a13ec5804bc3978647745774bff824603dc9824bcd82da1f4c5ff8bcd0c7a18ec33c8ad1276e2bdc6098c150ec21bdc8f94d5d8c7618fc9864bff8fa62f345688bff0dee1f4c31d816d0bd22b449db8c13276e1b3c33c86bf0d821abc3b08c09114a4c8432481d108260a4c1ca91bb11e222b439284f3095a12745d54c0991de47125ffc7d30c7a52925e6d3b7183517a631e863b02da2b4435b86bf0d5e08dc81594f500f611dc236847305e213ac0b587d3095a4edc5d58c1b182a2f3427b8d871932131c21985b51b1e2ffc2f48c088aff0b5c57b41f78c764edc609416d95a215fc3e7816d03ee354e31d863d108a19eca5148458366312a0fbcd530e9a1e4c0fb857f0f9e05b491488451e1a3e6c6798d010c8e34de31d8ac6908b2b446a9857f0f9e05b45c282d710892e1631d863d27a521160de8cf682db05b40de8d0a82db35740fb8d23043a354c3ac863d0c82052c5c283ed05d635ec14e82af06ae34dc0e281fd0fe221141b1830b1e9a05b22bfc6b70d7e1d5c3ac87530c7a1d342bf4d538d6e1afc3ab87590ea618f43a6816b0aff1e4c82187d30b12189c30e90af0b3a139c2bf8d531b2d15fe9db8bff179a177460441f78eb218ec320857f03ea0cf40fb808106ae05ac93b810f020e04dc3ac874d0ea618f485786b70d7e1d5c3c987d30c4e18742d18d82a4ef190431d857f03ee05ac3ac833d06ae07d403e813920871d343c985810fa515fe01e88610eb218ec320874d250e537419b9277045e07cc0b594eb02a2410c16f80830e9a4b543e9857f0f25410e3ac863d0c82083c82154f581de53b417754eb8d821d64357863d0c8253aaa76c759056a0ac41a952778eb21d34a6e8337250e1b0431d86af24ee0564a768f871eae0a5a93bd4dd24c749dc93154f38eae18943158568a9e318ec320827d29df08bc0f954ed8eb20d4c1ab81530d6e1b041f191a9058953763ac863b0c821d343c994ed02d61f3c0f98f8729ba0d5a940cd0b250233daa6ec07d01021afc3ab858d0aba1674a6e8a9ca9db1d343c9832f0d6e1afc3ab87590ea618f43e986270b12160430e90af0b3a360e4f284e71d92365c65d8d830a8618c2943c6bf0eae1d6431d86af0c821d3494383bf078207cc7c3808106a60df43e987930c4e168c4f284ad09c94a1e3a690e10eb21b041c88109250d53ae945879aa8ef090417a83f707da51dc84e54e98c562ed2421c2f50ed209040ec909d10860c52a73c6bf0c761abc31f846f085712cc2155283821e4a0a6a9d3b70c6135066a98d4107ee33faa72cc9f1af60a8469b54e3a76e1f4aa70c4750a45428e38790a2a9bf03e4174503588ea40d2334d017116e19a2603c5c50ca616fc60354dd8b6616fc61c4c199692305457b8c1926ae304a9f5d3eb07193cee038806f007600f403a897714023cec4e1495d859e0b5c4ae4af18b5a2bc2a6dd1450eb9536634b86990105535e28284e8a9ab14bc86354d18a5e533aa66c717090a13c2a57c06d00d21632969c46b08ea139a8f8c2d5295e4fea811c68d0ce53cc601e92d2913708f4811426b87661b741eb9407059e08f444d88ff1066067c135492fa3e229a4a65892f15a22b3c3e794cc925f2b44a688acf1e6205cc4968175125e3f0429794d38eda3ce2a68d4d1157a176c54454d1a3b229e42e48a98a99f012c0278570a78307ec9e054cd954e176455e54cb8b962a62a64c505096d1fe63fc80c6a98f1bc4802549b86061d728f8ca6907ba47c28f3cfc10f421dc43ae853523ce00ba8f8d1f1298e532455e949b153153262eb8aa6a98f2a242e791ea8cd7013c33554c5890a12a420284ea8fcb1bbc3d646a587aa471a154d1710fca4c3a151c2a90d4a0a8aa61c707109d1ee63bd87b8a9830eb470a54bf86fa0d52a5ecfe1116e238aa5dc469089552e63a087a68e031df438053ed8f424fb42d254b78a521dec35050d3a5aa51121d0c3a102e2434aa16c6332859417e12083a707aa213e42794b70e82417aa5bcfb50e7e213a8ddc6cf0f4d) (ReplayFast.packedGroup 6 0x14540fa82948a2b0154685873702d90fee82d82e58d821abc1fd861905ca145414a85e919f233dc4798a288bd30fec30c82e524c61b043578515052a0f3451485e911e60fb46358d4106fa06144e245158c320b941fd92630a2a00e443087590c8218fc3a6840301220ce401783cb021e52fa28ac61905ca498c1ca851502d9275e0d98ac0938b337466f83f719ad145635b86bf0eae18ec35785a3138a30fc62286d50ec242142e685c511e22edc61c90590a2a47824e2c5b928f6306a479c3f71f5233ca422c22d041d1f8666c8cdd04c2318a172c3fb00aa05b43cd82e50e9a1d6419a8f4d195a2da41da87e085cb1e6c30c83fb108a0a0c17283bf1e9a23cc52b4979a0fe3292479c36124590b960b6884507f60b92469c2291fb121163cd83fb0eb21d349ac83ce8fc31cdc6ba42c58c762c345b48b9507320b1468a461982da1f440de45e99a7234441308c6c87f7074402a863b15a62b1c99088a51811075e31491bc836b1d3439a879280ab05b435f87570c7a1d3433c8ad300aa1e4c2b987d11a6e0fec279873b108a06d42f48c4f237a33e467b83f1210a23cc3f0861928f2075a2f4c16d0e9a19e43c987d1036a00f423a886111a625e42f4832f051246f44c0cca5034a3192469c7590c7619040f98f8700f2234a4bcc4750eb218ec32081f5067a2764469c07d06ae18340e08980836b19e43a6879308ea05b439d87d10eb218ec0da833d06ae183431e8979294506d60e886790e9a1e4c23a816d0e761d8436a87d10eb218f418588d3066e0e5484288f120b2193401b845f036a0a24a51867d036627d40d781ad200621241b18f60836b05b438f87590c7618f432081f31f0e08441ab860d12f228343428c4f114606dc0da806492f325e41fb8d450cc634924bccd270cc6355a469c1ab065e498a422c8450cf201543a6879302da0fec3e891bc908b05b43a6867900aa0fec39d8d370f2648a462687ed07ee343c3238d428acf12a421343fb9a6e05b43a6867900aa1f443c988610d6e1abc39e879b02ae0fec30688452452159a422c63b0c8200f4117903703e5159e35b86af0cf205b439e88610e3e1afc3ac863d0c82159c114820f05c20b8ca768083242252d44bb912313e6255c4d581d9133e13d468e4567989a19e492d8f9b0acd183631e863f0abe112a1fdc67900aa1d343c986b70d5e05b439e879b02ae34dc3e8871f0c7a190403d808108a21614238846b07f60abc0e0860d0ace3132306c79b0eb21d3482b94f125aa0cda2b3c22524ba1fb40a58519008a159c68e8d1b01ce198c4eb45678c8e07146bf8d7d01ce480228ccd0d0c8e34ba1fdc6b70d5e19e40b6873d0eb218ec31e864106a6083c17081f307f6313223dc5bd0b822eaa1fdc47b0c8e0fec6bb447b9a2e0fee7cd83ed0fd90b963ac82e105ca0a0c7ec847b06a50c6e79791b715d5015635780550f1e0d9493f8ad31a6e1d8436a835d0d82146447888ef20b221041fd803912ee0a541d789571386076468f864d0a820c6a28cc7610d821abc8609085072a0ebc1498ae687f7159c33c86af02da1adc02a87d11a6e1cf41ae8ad307f6424428c930087f705b43e88759208e27dc1e883fa8acf19e4357816d0d6e01543e8873d15a6144c9804055859a0d74569816d06ca159c02a87d113e616f44e145678eb218ec4bc8a03208e0ebc1e8906d210901561b2927f02da19e411a8ad30e3e18ec3e8878f0e76234c03d8451138a097c1708fd920c6015434388bb103221147a98cf3252633d202ac23502da2b4c1b287d10f1e1cec469807b138a0b847ec835d0c7a1b543b08567158206cc02a8acc8acf05b417082cd0ace2d7c5c691cd1649159e166860d166e0ebc2b3460d859a0e742b3c7a711ea1f8c1ff83cb24c101563c787d106d249fc36087591ea6183402a8cf506b60e4c331810f0272159c68149c5859a0d744e287611602430484283af15cd2c0647a87e316022d7c57383b3160e0ffa580c8f50fc61d841d783ff16062c04583c3cf24c12c0e477884111e220cc0ec8265032e0c6a4e2c63b1605234e0b6873b0fa20d9411a82cd06ba2b4c31d909111a60b8c17380f51fb22714581cb6116060ebc3b290c111ea1f8c42283fe938b0d94569863d0ec227145b28b0716562d16860928d261d27163c7816d0fa20da41b2927f15a61b043ac905b138a0e447948055024249024e2c7610daa2b7c6b687a71ad233f447486170a422d7c5c6917116491e6e3ac863d0c820d54157879a8fdb30cc67945e9a7ba0d943a687590c76190419b833502ba17a411781f329d60b9c041858525a918c69308cfc8bd31adc357873d237a498a23dc6c10d5e44ac14a43178d821abc14a82e105ca3f6202ac63b0c7a18fc6798cf50c8e198c6808d0308ce3e7402a8426858b31640ec8b0c83ef1df433341d7989e16ac621416d82da1e340b6836924fe0d941b385e90c060d7456881f70f1e1f3c9db86cd0d6e1b0431d86af0c7a18c460d8c191386271c5a489c5182a27046918d95075e1d848bd86f703ae23c44779059117222b442086490e061c94393841308ba2c7c27982cd05b20a5418b86670cca07ec21782c508f603ac04143178e8e1df418b81490fd92bbe1ed83c6862b0bd41d183148bd305b41b287d302d62b4431d863d0bd2312c6278b5f26ae2c022f4c5e902da)) (q (ReplayFast.packedGroup 6 0x16e45cc4b018b6e17345ef45678c7618fc2378566800b030402a86b70d7e18f40028b010122107c2768f9d02362c0443087570c7a015435b86bf0182024420f84ed1f3a15c4582863d00aa3e749148978960b1adc35f80c109da2a02580c0551407539c4f249a5979e307208dc11b1b1e13046c54979a45625e42a4854b199925e66c4854f19a123ce0a9910290c3012c0878b60800b015485492ff00aa48a406080550d6e1afc31d8005242613aa002cd051a0e11844308ca5029223cc06e80550eae18ec31e8f9d1a0613044bc8b61021e15b465f854d17a62f546ae8d0b0cfa00124bcc98110c3218402a48f39a0a341c06086b70d7e012c02788f3197e13ac4d28d0290c304244f2807f0245046e26184c71b0d015602a811b196625e4430810919ce06243168d0090c3046c659919f1a02280c08d8cb3233e2184680497992f2340443089791a02280e0c48ce692f31abc35f84ad023632cc43792fd233e1394673802302d602f458648f38eae012c027856c8a27012480c405580aa046c65986bf0eae144c2d18b0510c3046c65981a1033e358c63a92c310c2100a289c51300aa046c65986bf0eae1abc2d184ad033e04249118c7480ab015447987c30ca517a60838fc080ab01543e6865311e501563e9816b12f2361458080550a2706f46804055999605ac0d78a031a861e6c02a8d19043e4974175829d0f1e08d46c085e905e24a843fd85129407046c65983f507ee358c1728d5492f3360c91089790f1a070c6a18a031aa92c1e1858f4c91e7046c6598b0702d606f46808189033e339c4798c74960f1e24603811b196605ac0de8d010c2618546c08d7f02ba2c1c5ff8c749653494c7aa4b07837a2c1a586c19318e92c1e0cf8d00960b34040ac902e938b01244e24b038c7a18fca5d4b01823645f4659411b960e355408d8d43140606f40d28c7501e61afc357862d095a2c3208dcb05160e355401c80f516022c0c697804d0452046c3cd8b2b02a635fc041862d1fdd2c06680923b033252146b1411b96522c1c6aa811b066e34641888b65028e00cc3cd8b0124d12ca6022804116512d965838d550236088410e8d43066e34625b0c6410c7e00e4a2b4b2b960e355406a80e901ba038c0738d43192a31d46808b03011e34bc15880cc965332546978b2584520ac47ec4b07960e066c6804b0f856a426a586c18f034a339c8a88c74960f3d9c0798b05834a31d2289c63d0c7e01ec07780fd01ea32546bf8c75019212e42608512960707ec9a7835d24d92c0631d863d08a22c045068d84960311442f484590c1a35f219bc7590e9a53c419b905695bf0a0c1754a15811e02da506c2370e6e1a6a0fec21703f9280e1fb8d0090cb21947f049f781b2039464649f58df21bfc58249d9998a041c65549798e6e25e24e3c07d0371271601d86410c7e025c084802e92f3360c9a64961998633543318ccc91e7100c03388028d2f1a5c6c345f18be2340a0e4c1c908ca118c6c641c98392365234bcd910cc634c22f8ccf50cc6342a2f4c45f08ca36022ddc63d0c7e112c2f884488aff145460785cb18a514562e285bf1835144e2248d7c88f735f43238d1a862f31d463d854118bd0ba611a934285cb0c9c0b742c58fda342a0b6c5bb1a91008601087cd02d90a6600b8f5484c725e40cb81851945015631d864129dd0086172878d058a0b941b28b6906d20d9c93f826300aa05b435b863b0d5e0c5c65e91271aea0ba439e80210f1e361414c8d94862f0b14172836516d20da41b38a1504c601540b686b70d5e100c18b92c505d2008c39e847b01ee4b3a23dc07b0a2602e218bc6c10eb235d41c8839717290b161729289062e098c172816d0c7618fc1b3836506d200841e482e9261a0b121e4c6b70d5e44ca18bc26300720b9402a816d0d6e1abc18b8cbd1b0a0b141b282e90e7a1e3c3e880f71b2a15044e38c0f2122144c23d42e981ea0a0ca4282e907910c5e3c682e485d3441c17442e386ca0f2a162c055076a35d214cc5411835098e13182e500aa49fc1b282c504c60b941b286af0d8249fc83382e506ca01541e48b0d15be0a62162c25f07920b141d982998f1a35d2131c2e504c60d9418b82e502da0a6493f85e905ce28a214cc2e305320b9412f82e900aa05b431d927f06ca0da428a895f12c22ca458794d90afd14561728055059e1e346a6431784be1b043ac83cf07223dbc920429984c605b414c81b30fa227ca14cca2904c60b9436086af062e0efc14c832924810c5e172826305c60c5c02a816d0d821abc81e926b052a0df411a85150d2e0da449d451598fe0614678431785ca01540b686c10eb21abc8238393219a426c81e8295062e08d41ad815501061a5ca728a4085c70b940b686c10d5e0bb41718a2905c20efc81e829487f741ac4ab42e384be0fec176426385ca01540b6826305c63d9c17280550a290b8e17190a301da14563c68d0a84c70b9402a816d0a2a097c131878d0d6e1abc68594df01f61cf2131c25f05d2098c1e783251ece18666328cf704c233ca131cf6718ca33f41318cf68a2b0b9436086af0a2a0e541da83ad161a2da414c829706521864925451585ca1b0431d86af0c82145430c85e9207a08c40f98325052d18660af934e8bd31b0435782951451145617280550d8218ec35786411a1633f411c83fb077e) (ReplayFast.packedGroup 6 0x13be0e2805b254d06c606c80d109aa0154320863b2252322401c86b70d7e13c40d892bf0072034432080550c7644a406c8c8909aa06c402584b9192e00142158c9f0c8e017406a87590e9a326c28485e5191608a41a48083191e05442778c808bcb00142008647256e21dc40c8821253e106c18585411e9a3202284c03901a2190402a863b2252036464484d50362218425c8c97000a10ac64f86470d821d6431e850b0a120d2445f8c8b19260e4495b866310ee299c40c929f073e4a62284c0550856047a0d8c4b901b2325c00280550856327c32387570c76320c2f284750a12326c2b6854d0362308a2f2c0d91906001420080550856327c323805d01aa18ec31e85e519362d0c2a684351856273c43b86631042322c20d82290a821e6c041815b1901179606c800500aa016c06a85b519164adc331887b105245022dac04d08f5146602c805d025513560028055085603640688c9f0c8218ec8948c890c8e035458184690262134464e804f000a18ec79a84d510c218346428c9b0b2214f460144d580721d5c2b5847ba0621e6a068c0d10267135409840d180aa0344002804908061d5c913886100722c9421586410c7644a431e857113e2066c6508cbb194e32a465a86470cc6153c61540d1811e01540689012826318f431f8f1c81a3034401c808f00aa10ac0988cd519e217a40c18cbc8263190402a863b2252023c25c84d909aa03540988b25000a1adc36087590c7a336c66c8ce9256e071489a866310f61f041c98ce514ce20a401083d9233904c632080550c7644a4215808f01a212e426c84d50b6a1d643a6875727da2c9402d80d5000a104c35b85e5226a1f0401080cd053a04cc28c847b256e198c098413389aa13640248039011e3f043ab863b155e177c2ea8aa3157215a40998505206a0b7488845e5800a18ec31e8cc112c2191c2c88c3a8b6b015459280050c7618f469a8d211b16365c3238663158510ae23b826281a3023c02480391f82035421580d10972136426a85b4825704ac09745b581fe0164096805d102221e40c4800519de4b646744567880210d2215c08f009200e47e0842b01fe0164096442b80aa0ad414e808f016e2c94320863b2252016c409882908560fa468b88011a5910ae69588011a290c9e9e1812c8257204443c843480ab03944fb8a0d01ce351c02a80490072023c7e080ff00b2001409585431956100c66e83270972136426a8d4b1a8a18242c8854f0bca04ba193ca0d227a27da0dbc19b031232ac2018cdc825703944fb8a0d01ce351c02a812b000a104c3ab86af036e2a4c89e8f33200a136426a8a91222229c46a58d450ae216d40b5854f17f901563ab87590e9a331443089e919ba4fb46a580550b222a4202ac0490072023c7e089d90a86001602a922900090c9631d86411b2644a4831400580aa42a400241c9847234ca002c0550c7618fc35780050d7e10aa002c00500aa159c0e480e701ca206c6a3808f016e06846b441c980aa0c9c4f2807b00da18ec90983250ace001401f89f1039219f60c4819b19450726586927b0eae0724599863b0c7a2184401856d16b205ac5b48b010b9630b461789d30cfa13325b4cb0d033648e25abc19b196d2c360cd8cb8960318ec31e8bf917ee2fd433d87d117f50c9e5809155160242cc5868005064e2c160c48b048bd3012c2f44b0d864a047a582c1a119c52c065868054941b039406f8c6a9037039c94242bd8eb218f4320820f057a0d5208fc74d0f25001602a811f160a00123fbc75906a9001602a8005023e206c3fb8b0d0386495c64086b70c7618b431586251932326c64e91fd0a7e484c64b94f3178d22162e58c1e903705640dc87f78c7618fc03d8b00864b357402a411f800a015431d863f190e4c3408f42358c7618f4506411fa152342c1928cf3043e00d4024803f1a0a118c3fb92291a0e047c67b928116d203a411a881b254232fc0838fc1011e18641a48cf5160e076a11ac0e9110a48a468386110a06125c25092db18c9047e3fb8d05009200fc320863f16ae038c632808f005e041c3cd87f7009218fc320803f1a0a2d5c0718c65011e00bc0838cbf2452341c1928cf3164a33d40e280ef1a16118c11a8f8b08ce340c2a6811e96af0c9459287f719ea01146858d0508c633cc10f803516ae1fa44148cf51a16087c31d92130be245025abd2291a0e050c93e47f7930232943fb814917091fde024803f194a34143fb80e919ee449415a889525062d5a44acb250eb20d6a3fbcd0b064a33cc10f80351a0a118c3fb9003112a48a465284631a0e184429f857c8fef18ec02387f6970b48a46834b698e9a15cc3c94325864a1d349148792864b40f4923832519fa069c6524b6584723e2a4f6c32f13d92c065808426960b2c348d44b018d7e1abc07d9202940712e42ed9412910306ec63e47f7a426340a131c63b0c7a1ce481540c181e653a2002c0550d7e1d5c0028a0319ae098c2b38d0501ba168c9148d070c22118406084970fee340c26084ff1102411432847f781ba18f47ce84b90fed03062b38d0501821adc35f863b0c7e109c03d8467017e13ac681816b1601098e66b863b0c7e1d346328263032248a467e82e5261a1e4a501c055160a280a580c4c116012c1658280549657187c5da4b0d80fe2792582c0f31b8e2792580cb01173e))) (q (q (ReplayFast.packedGroup 6 0xbac178829d045233d40968827100106c631d8ac48257034402a8cd7001e035400284130d7e1d5c0118f5502d6168c0d8831702561e2c1624317800a341c0dd853d16062ff42a68d028363015401180d51eaa05b61448131832a33f2095c63b187a16b42c88c490c363422068c055001e1d5c3ac863b0c8202ae68280dd01d2321c67b808f00ba4acc894811904be02ac02a8cf3164a33d40e2805b01aa0c2c0d881da815705bc3cd405d8072190431f8512801f0344070812b02620c5c0dd8b03001e351466280e11a92153402a8cf701aa49bc07080d7191a03540028413195605b40c580ab19ba4abc25c9054801f1e6c09580d101ae015406a800f164a3d4c643400f8f360c5c215813103762c0c095805500b2017402d80d5000a105c7a98d0719ea17c468184010a9a10e4989887b001e4a9a20bc79b0256015406a8f53197d06ee3ab81bb0ad90c5e09580d101c2038c02a80d51a0a351c7a9879a8263034409880e300aa3414070947d1a8d04c609580d5176a11d409580d101c2035c02a80d5190e33dc09884d90e76148a098c13300aa10ac59285f11a16340c0248cbf08ea035400284130eae18ec31e8d090ae2153c61589d10fda40c4117833702ba40d2095c0d101c2035c0718055000a104c35f86af0c7a04ac18b81310c522c0c30d8cbf190e33dc6818d0908562c942a784a30be212d45d7413181c60154098431782621d5c314861b190e04cc2b841318c563412095c0d101c601543ab812b0ada15ac2f681310c4a3412095c0d101c2035c02a80050256105c284851909aa32fc3118979062d1466002863d1a0e326c6a4862308562c944bc913909462eba284c0050826138e35f86af0969135630180e101ae015402c805d000a18ec31e862d190e33dc681842b164a10042a685f108722ebc6158875082a22442bb441782560344071800508261afc35784b1199e361c6c6854d1b1a001418bc4a30a7a2e8a095c60301a2035c071805d000a104c35f86af0c7a18fc5819309089e12c46678c991b1a36442718d8f0a96142467589c5196e150458040d180aa31940688c770256105c63c80dd062e317220bc629082d0c5e0688c7702561354301805518ca0174315800508261afc3578133096231f463087570c7a18fc63d856b0a964c2463f850918c6271418b8b008a13152c002863b020a4894551841514e5135602a8c65000a104c35f86af130a188c63d84b518f2127429e8a70882f2c0c0ddc469168504ae0688c770c7a18fc0958c7d082e2c0c0dd844e882f034463b812b18fa261402a8c650c7a18fc7f78449168606ee2718c7901ba3172095c0d118ee015463280d50eae173c0958bb50ad504ae3ac87530c7a1d347f790ae81a331840028757085e10040688c5f020206ec2e7854f0ae2105c26a812b18ba131c28c412b8a9e0014200805900ba035482a84b9025513562a785cf000a10043ab87590e9a4fb428c8aa10ba62a7a20bc05518ca18ac2a7800508260c5c54741bb81a200142008c6100aa319402c841318fa135463c80e918d614240dd86030c3e0c5c63d849d0a9a105a284c15f0f3506ee02a81bb18c9135663e805518ca188c0de40d198c2015463280d10a9e153463e8c7b0c3e01546328159037703540e040d1800a100463080d118f2037462e89c518c604140dd8c7d097e14620ddc05518ca056402c80d5000a435c83e8c7a81a30154632815901aa034462e80db18d622042158c7f18ba10bc35b86bf0eae18ec31e85cf098e15c42788bd317aa19ec39d8bd681a301546328005080210bc63080d50eae1d643a689c518c6041428c84b901a231f42b893ed000a104c35f86af096a4b342c88c7b0a7a2fca068c1590375015602e800501be036402a80d124aa31742158b2518fe31a40998c770802198c26a8c610bca318c08285090bd210e48c98b868bd304cc63b85470a9e153463e8c7b0c3611d47d5450981a2037c26a8c6100ba495406c8c5d00aa2c94634842b18fe04cc63b86630a120014200804901aa317c2da854d18f611d423d45e5800a04cc63b8401138a489c62f8c7d0a9e16d67b488d889ab037c068805524aa10ac63f80d918ba2c94634813318ee198c284804925061352284c0050c7618f401e85e513f1135606880df00aa036462e8b2518d249542158c7f026631dc3318049000a1d5c36087590c7618f463184d5007605442da8c710722299c1b88c73056a4b5481f8569206a08bc28445e58c8e319a2dac0d101be015406c8c5d164a31a492a842b18fe04cc63b8663000a18ec31e94f10a13319c3238ac289ab037c0688c630306317a068c05501ce0354068881b142a023c6b4913507d235e20d8d19b102d034632080550c7644a406c80050e9a10ac0688c9f1912191c26a81b10a1216d41a487928b6b326c64b87570c76320c2b6854d1545142606c80d10362135464b800500aa10ac64f86410c7644a4644864700ba016c6458663023e1a0c45d873b10320ba412f92988363036406884d5192e001402a842b193e190431d91291912191c01c80d50c7a11d40d885b51916198c4fd847a836311d40d8800501b2034426a8c97080201542158c9f0c8218ec8948c890c8e00e402e80d50c7a012c0ab80830452322c3318beb09de21c420c8497246a147c95f87cb10f6327401085e30871) (ReplayFast.packedGroup 6 0x1dbc32e865f0d161354365895112aa27d43bc83af0d2502b61fd803d007e142428688cd1e2e02b40fe876f0cba1a2c50387790ca502b628489ff015a1f3c4f140ad8a1227fc3118997057a180c038806f007600e40e1811d015a06cc6cf450d8a121434492462380e201d4039806f0bba276c15e87cf0b4e278a286c3fb007a00fc0fe876f0cba188c33c86d68a1300f401f8f2f11e222b428685090ede197c37486e08a13143479788e91e2e23c445683fb00e201bc039807513fa1b5c33c85088dc31e9412f82bd07f600f401f86f30ede19742e386790dae266a286cf2f11d23c5c1fd807100de00fc03980750cae006c7d1850c8daf1be47e24693803647e226ac03d007e1352331c25f079d194e039807100de01d400d83fb202e1ec450386f91f46283a15ec2bd20ca01cc038806f00ea006c1fd8969137e194c4a38f2f11e223a482c8f17202e26e47599177291626da329c2bd137e194c83289690eca01cc038806f00ea006c1fd824b20d626f437c86cf0f4e47e447888e90ef222b478b89b90bcb17947f94653a0ca25a41ca83a305da25f215ec07300e201bc03a801b07f600e401e86530cc6264436b8693128e092c83586ef03b60a544de897d059a1be41ea8ff311fe22b439386790cf60af2349c65320ca25a41fd869313723e8c8bb89bd0cf21be487e88a511a23f12349c65320ca25a4039807100de01d400d83fb202e23fc82c90fd0cf61f344de46638bba1f3c4d985ad1361194e0fe89b68c4700fc4ff8657141d186e8bb89508c1b006c8bb9017140917a637c86cf23f117961e8901c8bbb1bb401c803f091212d22c8d177133115de12586ef052915464c481db12a514ae79787a7074e258a28cd10706023fb41068f108a2726a483589428a13006c284450da02e27e2284d01722ee27e223dc47b09690c4e73583131d010fee1fd89110f9216fc48f43fb93860fec3e785bf13e513563b790d887f7419401f807309aa41ac1fd8657079e3cea26ad4e3138511ee242852288330f0483d44179b4638540c28e02862f175c78442f388661542169c98703fa262a15ed1771371076e1e1816c82672c3468341318c662314416909c81a345dc10691688187275401c803f280a030c4d189c90bb652ac4e540c38186177c2ee89aa818727542f089a28037034404185cf2716005c96780c312761e5c15e871b091e244479a8139122a17643bd8529123e04cc48582d3124a105400d813120f1006e4928915003600fc2e7844b1252139c286892d0d36076a098c633026245dc1068679201e22a43f782f305ea0d6c1ed890885a707f42e38932857b243448885e3122a173c15e89331f3205dc2f189150a5e173c2ce86bf0f520bb215ec5db123e178c48a91d90b8e242a131c77105f24eaa0edc67b1e0e153c72b4133807200fca6440c38b9e4e2c06880831232030c49d85e1121a034404192cf002e076c48c85cf1fda4e2c49d89111252242429581310c6a1de4099890705ea1e6447d83d51fc107f63b993f8826706c41ca83d50265076e0bc910683631dc417c942082db092c377927882671de435082f520f104c63b5907881a3173c9c580d1127504ae02680490d8e1aec16540d181a204ac48b85e3121d04ae027804b0b9e15c4297890f0bc2246a068c04f0092012c2e78f49091e034448d85d52432248a068c9170bbe246a061c93b1232177c48a40ab8ee234cc86d82f10dc21a4ca1540138c8e004c20c405da23e1dc4195405180fa020485981230ee2236a00ac79d0f460f2a007c015001e01540de8cbe801f015400a8cbf001e001420986bf0d5e18b466780dd190612b496d4015802a014431681bd0029016660386530f11014600a800f01aa001420986bf0eae1abc256911922a205ac2d184e4802b003c02a87570eb218ec32080d1015601540688cd7020a016400780d50eae1d6400a801f004604647aa805119ee05b402e847716ca0b4c02a800f00b2034466b8105002a1d5c3ac811901aa008c7aa805119ee036c643816d19e6007c02e80c319ea07140998d0304be016c67c81fd233620a440b881303b64b5c185921e80bb01540028413058a0172061c477045a3e2c15e405d8eae1afc2d1863b0b9616e460140518046335c05b8130802b015466b800f0072035431d864100ba321c06d808b19ee44a42158cf300a200540278b0308d211ec0dd40518c8218ec8948005082610ac1628cd700721adc31f804d11a600bc8838a65075205c467e8aaf050634f496e4015800a015468184011a16014402d803719ea17c40e280150fae21f441192b7018607fa068c00f00aa0014209863b0c7a19040688d0502562d8402e804d009e321c06d8cf7225210ac16285f113f504ae02a800f021206c464380db025633da0d8c00500aa03446828109194a150c3ab80590d7e04cc9138d031a1216742b8854f0b722fca095cca5290a069c67e40d180aa0354095405980aa035402c80d11a0a04ae06e80e9190e33dc587889481a3003c06a8059100605ac02a800508261d6431d874d01a204246528543062e30440d38cfd05120b143c88339245a2d1a068c0550c7a2d8402e806d009a013c5058c870be2036c1318cf680b3003c02a805900b6035400284130c76190466b810501a204ac02e8c8701b633dc894842b19e60b140d8816b0e76)) (q (ReplayFast.packedGroup 6 0x1bc039851305de14243838797007200f401f84191d56375475f8d3b0aa207643238fd508fa126c4b286ed0969154628481fd124910661fd816d05aa0f5c00d806f00e6144c17785090186177420c855105a517761fd816d05aa0f5c00d806f00e6144c177850912c61546038806f007600e43e781c3165a0df4585441982da1b4c1fd823d05aa0f5c00d806f00e6144c17785090e0e1e5c01c803d007e4c3c0ec8131105a20cc6e88ead08fa1eac3e78f1710c6126c25a8995296651ca0b6c01b00de01cc28982ef0a1207f41fd87070f2e00e401e803f13fa05b44c484191f9225cc4a983ab047a1b640ec895d1ba23ab475581310f56126c23e84b5133505b628481fd0a2627f43b683fb0e0e41944b9876922e20e5c17a885510a6216429d9059111621044808745137a1544887831906ba05b4807899b0bba1f3c4ef87b713dd164636683d70e0e40347dd8fe08aef0b541fd454589423b4229dc2f5226d14ae1fd823d0e0e25944bd909d07b21ecc41645138f9a142606189328773006c0378073078a0bbc9c6416d8cf2191c3c985730a89030e289816d01861be41dc8039007e4f3c25b43b981861c7c28983b90a76240a1dcc51302da030c36783b907f641942958509127d14ae1fd851301861b3c2bb852b12fa164424485b112fd164628986f1007200fc25a4577a0ca172c4b4452b874613521dcc0c30d9e1be400d83b912b20e9c1209075109d0ee6289816d01861b3c37c803d007e23dc168906512c614ac1dc88f1130e22b437493270cb505b63af87630ec205b44db453b803601bc01c803d00e61bc412782ef0529144e48585c7122113561ec84d48a1340ec84344dd8e16408a26ac2432985030e488892d20ca0af44748f1701860fee00d8904857b00fc32b87d1057a0ebc84285bd13c50af62de896c81871c1c3d782bd07ae50647f9877b0186171c4c942bd857a1de4a0c42bd8e0e24a41eb90211fe624342ed87d1123d076e4aa81fd129d006e832801a82db00f401f86e90cbd02b68198ff28037135415e816d0036171c29d401b815a13540b6801b0a26076c4a9867b0c35076e056816d0daa135415e876707f600e401e803f049615dc0ed8509075e1bc425b87a7052a12d427988f1059a122445684dd0df21ca226ec4dd057915de0b685c70579154608e89728a13006c289899b0cf6164200dc5130daa0af43b383fb00e201bc03980750b8e076c1d787a711e223a44568f170a76154428486f1003645dc80b89988aa300e401f894112a612dc27994668a770af4835894121024a6c4a684890b4e252a289c6d5057a1d9c32183fb007200fc33c85c703b60ebc3d388f111d222b478b8513128212dc27994670e6a254a289c67907f601c4037807300ea092c835869b0a121bc44cd86f900361792284d06b04960af41fd8039007a0a54166850d0a12266a286c6f90e4d142601c803f096e12d424484f30e5613762d889de83b70af401c803f127a259437884b5091216c44b5416d857a05b44ba87cf0b7e25b20b6c9330a1a1c5426a8509015a01c40378039007a14ec33c855104961bbc87681db02da0a541ca87cf059a070c1fd807100de00ec01c807300ea006c0df85770c1a188c37c87050a26137484746239fe624043f181b307f918361fd83d5121115de15e83fb00de00ec01c803f13de1be48df908f132a3d9425b45518a7619e428684d50a120af4056876700de01cc17889530d9a15443e7894c8aa30af41fd807100de01cc03a801b0c1a24fc1ea839705ea51cca5b88ff129222b47f69475128514ee8bb850d857a143450387cf0b7e27aa286c4d507f600e401e850d127a25d412586ef03b605b414a8963072a1f3c16683d512da06cc432450d875a14341fd877909aa142415e80ad0ece1544507898b0d9a19ec1ea82f50d421d2c452853b0c9115461fd86ff0ef2135405682bd00e201bc01c803d007e01cc03a801b202e23fc47d9059115a1544366867b201e1c9439384f3059a12dc2bb89408aa30af43b386330aa20bd43cc89df0b9217744cd450d89aa142412a83fb0dfe1de405682bd00e201bc01c803f00e601d400d83db202e23fc82c88b9115a143450786cd0cf63f0c3938725201e07ec16684f3133a468c161450d87f601cc038806f00ea006c80b88ff11720f6c883825506de1de426a80ad03b6154417893551f85142683587cd12a9135605684d5075614240ec825f057a1f34711450989aa02b40ec850904be01c4037807300ea0bc400d82bd075614348988a0f03b20fec3118a05202e23fc82c90eb133617743e789df0b4e27ba311c3fb22ee19e487e88a90a421a944c4860d84aa0f6c8d5450d87f601c4037807300ea23c447490591e2e43f433c860c8a13097c15e806f007600f401f80730e3e0b5c1788ead0a86388226ac25f015a0af4037807309aa25d428482f112e60b5c28689650bba1f3c4b585a712d914364b982bd00de00fc03a8497082a1f3c4b6852509f63b42284c4d50f9a25d226ac0ad057a1d9c86088e91e2e13544b983fb00e201bc039807500363e8c80b897089ab0af43b390c111e222b41fd86f923ba47cc9e58970815b0af41fd803d007e02b44b781fd0cae1dbc32e84d512ea25cc33c893d0ec61be48f940ad815a249415e876b07f601c4037803d007e01cc03a81fd0cae) (ReplayFast.packedGroup 6 0xc401a826505ae1f444dd426b8ede10cc3be8037000a00c4019826b128a239c9da8da7051238e23b0c037000a172c2e689af1342263c32689b50dd21d824a6c7cf1261239e1b282f903de0d5c8be8338916f239c45b8fbe92973e5c9af47618a0a1e848ec94a91f1214142f593f3235e535a326c6d5210a414401a80370ec21932134c031006a09a200dc01b2069252600d94d8928f006c8f3466b803619aa4a1c01b29b5250600d9116927f006ca31493d8036516249dc01b1e6d24e600d91449267006c98e492d803650da12bc01b04ad24a600d910a871f006c1c74925803647ba48fc01b27591dde00d87769237006c996491980363d4248bc01b1ff5245600d89dc9223006c8f142ff80360bfa487c01b2209243600d90309217006c606425b8036096a484c01b1e9d241e00d89f0920b006c8fa49038036479247bc01b2071236e00d90ac91a7006c89748c5803642aa1c3c01b070d22c600d8c20915f006c7e548a98036424244ac01b2081224600d8f129117006c7ad488180363c52429c01b1fc9213e00d8fd29087006c7e7482780363f0240dc01b1e1d200600d8f708ffb006c7b1402f803600ba041c01b010515163fe84a30a891ff66ec849d1bad1fbe1be83ca8fdb3ebc8dd41ed8e321c4410741eb803611d4812412d828204b2040c08109524ae40f5842c80a3014403e8081024642cc01581ed08511d163b887448e4b1bf439243fb84360fea009c21f00251f2e1cc94768f8b180c5f041c5808a071237fc70d0dfd096604e82588f6f1d5402e41c189ee07023d8c7a321a10e7e1cf8842862b1d9418a479b8f5e280a3ccc64129350a6e078829a8acf114c2b3451987b61462208c53108211e2637c8b1a8ee7035ca434305860a4fc23a5c77121c10cd63b8833486771dc419d43a5874a4f323a2c2f924e11cae3b88f428e4b1b4c6e941c5838a4e4a385c6bb289d1bfe24293ee8de727947ba46e185ea51ba220c77108811b663598b5a8d971b4c8ea46a58f424c52350c04d1aa11a6e3b891c08d27006c23c823720811976204930c8cb719bc85746538ee24ab2324c27f22d9190e09e81010a9e003491f4623a6fa0e741d98a1a8c373ce49d7460d8fbe3cac17a91b70d3e0dca2f2c77b25e117761ad835302264ca22d3c3c105d915de3768f768aa3006c0ba86bb091e4fda295c01b281e4042289c513124514763b687ac8a2716fc48945098c223a92267d0c723fe12248ec90b9205a11a42358f7b096e18bc378881c8993141482484e90022461224dd1af09d5096600d825921dd0ce63b883388933298c52c85c114d5110e0aa92a50685034e00d8f9f1fe9026626780d3019e148c28e80990e1e44fa21ac4b91406504c2e98ab68833006c97343fb84c2110c00581dc801b1ff443c80c7001a10d21bcc03101c61fa218dc03101ae1f7218cc35921ea0d5215eca910b962ad2157c5e3153d0aa63c1832c80bb057402e426d86ca1dc418091b922f2433496a93de83b7006ca0793aa838311fc37d84c88363025c78d41818da608f4168826682db304c0ec87690db20bd4120839f02da43f445788a91162148441a8379031609b20b6cc1304be19e40b682a9163e0c2c8bb87cd183105b660986d904be306c1b7831b073e090417a81d90ed21b6447888ef11d220cc420852104da0c640c583788187009c0c040758de20944059829480e7050c097407189f613dc5b9406f86aa0abc1ab403d8036012c827401ba0ca006a01dcf8322f500e62638ed48037076c03a857702da24cc483807522f623d43f187c9075e006c037807300720bbc038803b007a070448f81b31c2239a418883fe80eb00e4496403f862239a201cc90702da030c01c87c7142500e601f86570186006c038806f007201cc03a87c70042257c50089c30b8e267c37187d1057a27cc0d888e90b4e255c29089e122e212244c68f790e5e12c20d8c765168905b63e180c302da27cc038806f007600e401e81c303660fec0d88e0d034a36f21fdc0c302da27cc0d9807100de070c00d895f007600e44ab9061059e0ee670882d3834a37020d8c0c305a625dc1e281b085a7030c0b689f3036601c403781c30036257c01d803d00e61f3450882ef05aa3f24708898d06224be20fec7712395076e061893882db030c3e293b7138504c636c81308187006c03780730a260bbc28481fd07f61c1c038807507ae05b416a82d30486030c9c6839522760ff40ed81b30f9e279a0edc3fb05a6090c1eb8707003601bc039851305de030c01c803d0a121bbc14a86bd077205b416a85910d9a076c47f88fb272a3cac8b8897083b714241fd816d05aa006c03780730a260bbc169824307ae1c1c061938d072a1ecc46686cd26d21f3c33c93fb23a2164489d83fd283251cc3bd84bb0c1e269c4f590ff1395030e1fd82d3048605b416a83d70a121c1c06190650832076c49e86cd22e20e5c42a885922760ff43e788ad120225349fd860f28e510661fd82d304860dbc0b682d50a1207f438386d30732412c8e8882d119a11f499a93fb093213cc20c852b132d106601c803f0dda12c2169d06507f605b416a83d7003601bc039851305de142438380c3007200f420c86ef271a3f2414a839505a608ec35e85910d9a299c9ca886307fa06cc3e789828833240c1d8816d0da60fec11e82d50036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b543218e4e95ef066c4ec4ae3a7d60f2a56ccd6907e6356256acb750396414a1b8c30f06e12b0e196837d288d29be8dc8a17851a0f2a50acb9d17c62e7427b8bb894271abc360829694231e1405c4a0f9c76060c7334a0d941a06840cd8e40941b3a540d38e1e94171acc5714a078d5a50f2502ca07140a069c0d48d9e940f06840cd819f1b4528166e281a51c2927264e4819b0312382a4e4c9cf031e398a18dd0b7063526f64de89c894071e7ca064a0193fa387c6e7818b1cc51136235844c93cf09dc86e49bf9cbe062c6e549b382ae26ca338c9e7137d0c6e3cf938327fe0c6c33849ff8de212ca4fec19b033e36b24fdc2f9067127e63918dba93971c8c58542d3939e47b44e583eb05a527de6e781a51c3d0a361ee910c84f30a3413c49f58d664f124f7c2d50889276e18791ec87d30b541cb9398861f27bc77183e91dbd0c361878e0d1c260c3470a49d993b6276201fce11007e39ca4f9c22f26620baa4f8c27d05d5274e90a81cb13a527be1f683f31ddd01060238040939327246fb81411c2527ae4e08a7493d31c7c59e84f91671279e1f783f71dc9191e23a847a8c330b1430c8a22838b3a7c6f58e491d0a397c7478ea71cde3a84738808b020a0c3432384010389209e30a8a75149e298c51c8abf0da243ea1b8ce5f1d1e3a641b884988233046441349e385ae28824f0c723273e272a205c40b1dbe0fd475b49df85aa285a4eece791d0a0fc474749cf939e386215cc2b905d5276e1fb83ef1c6126f60a289bc93b338a41f68e2493ab38640c78e5e93a31e7c1bd875c937327444dc49d38c821d724e8c45b08c63b4a4e7ce110e46387a4e5ce730e463a22205c3f307ee3b0a18dc40b088d032618d904501910c4e40c81de809b01341148082861f0c4c18783111cd927260a38145027a39124e1c45b083525a6024896893733b6422f8ed081af26e46f380d71b81270627d84f914dd179e70c8de31c3a179c6ff49bf9d760fb476749bd829604fc6fc49bb809203ac041401788de005a4dcc0df01b2366a4dbc2d705aa2b6200bc0f7002d11ee23d8524935f05144d749678e3e2c4c4b38b14936b013c233808293671e7c97049b184c2288a020c0411bc9038606d80e11b3126be0a4813d1c95078609f814d1bf9005e00b81e0935b1904357875921ce0ce2344c689027126ae07b852493531b8ca3f49a78dd625ae3b78f408ba325ac2e848a182c222824d2c79f0d721ac43ce87d30f161cf24d1ccd7194a063467e47ff8f3e1e842fe46518d5e1afc2584567898219443ff856686471dc4191875c8fd708943f548e1882e06744704191831a06446cf4417a0e2105a005c29f001526860d98a4e933f06cc510499b9bba37d47758ee91dce266c719499d9bf6063c721499b88a6190e2638642874f0e9c12086dd29720dca4ccc2d715a9265e3b8863d22bd26564218fb88833057c07d841893271dc499b464381ae190a4c8c22f04fa0bc2266c465044a1332275c6bf0d6e13aa066c0230199263e26086510ffe10da4c6c097013a0b1a063c0430592031c00087dc8e73116c9dd84fe8a3f03f439c84770a3d026e158809a9317071c159804d08e619547c3945d10864b2a4c4c11123ed261e0b0858c8bcb0bd41cb87650bc9260e3b890d4888b0f4c1cb844492ff125449c497d8e2a4d9a4bdc2cd0a1925de74f84a31b9525a607780828cef19dc4b48ac092eb25d46d5818f1b7125d60c981a51c1125ce025804d06b125c62ac835492df01341168082876f07e41db479b8c061e6a4b6c1a3033a38724b5c96b0baa17645a5496b96a6177c5a645d196be2d542e88b5092d350cc5564967964613dc58c49659bc238fc0cb8e9292c701c45b78b8880e301c45b684f916d505b65a48af702da2dfa33bc9630cee2ada4b1c5d90baa2a7a4b0d2310bb6176454047c597b61f123cdc79b0baa2a0a3e2c9a50f8a30e24afc77105f60f046d2495da2f23e1c4ab495b85f20d9487990d316e925668d0872a92af0be41b2833892ab200c25849538df2090416b83d50732412c3b48749119a4e224a8c76b05ea52da28cc71504aa0f6c10691070a324cf404b82ca929f01fc871494d87aa3ed47968374928312a4212492b8062038480146ab8da222b49c486aa91bf050c2bd904d00e518361d1860c8aa3095488383db0256154241fc63b0ede1d720edc77911be1de40ed877b154a20fc55885b3152d20fe3b690112881076e3bd8779154a24ac180883f15961db40ed8ab10f9e16b455d48df959620fe2e58a96901f1bac8ab432785f20cd2005c215101e1fec062800900160c9a3e5c15d11411da612086f905ae509c99a4741a4261322370c741237519de2e88aaa8ad3024c05d444587fa417446f401b8e2619dc7ef844521fe082c116801b118a124486284f108ee03c48498082803743fc7ef822d041611143898677128215a4a2f813702ae214c00d84f0873f1da40ec87cb073e1b841f7941b107d251605e80bf00464402134c6d304d109ae4a685b904d51d86018803505ae09923a1c36b1f15196607b851e8c9b02440bb426b929a0ed44a687610b9617344d7898f04d61f244e0426b8c9a26d4374876f124e47644d684330f4200dc00285e3116e3efc334867911fe23ec0fd86590e8620cc3ef826b12b6253c4a28afd282a259c8bd89ba929f) (ReplayFast.packedGroup 6 0x1e043cf91470f1e0c3418c40c3890a1e149149213093502e60f680950f92462c3c0878f00321c7c0e2833301721ef4061841703eb52bc8c586f10f3e49cc19681f522e63de432641f58de209e40fa90c91085030e0f683330e3e1f248c5841703da1c7c04a80b50f9253845da878f0f160064506840a817307b419981c50e3e025405a87c929c2462c3c7878b00321f0435e86bb0e323e9c8b280b90f0a11c4214802d26362bdc06140b9a3161c7c7d380b529c22ed405c89cb08150cce0f680950f921f0c3c0878f00321efc3dd871f231652bc19986f100b212244454333816a4b0482a83330d822d0493982cb1f4d0cce378879f14060cb41c58994861b092c56a8292850f49144d141f583ea072c13c802d005252c43ae41c583da02543e494af0f021e3c3c580b30f3e18ec4d3880f0842129c0f29147005e1ef47cf40b993b619c44f08e7e812b07b400c879f0e3e1e2c3e4878f0f021f0c7a5918b22d652bc05c815d0f9645543358bb5061a0ccc3de8095227a0fa496a92ef04ea0a1c7e384b1038a2b644a58f970d92247c2d4409582ba19ac3c084e709d21acc35f8095091a493c4a58f97219200ba199c7c90f86455481485a8861b1f243e1830d003202e40ae91550f7e44743e487c31e962ed438f916b0f1e12c41b840b9803207b43e4878f0f861c7c7a5916b01720ccc3de90e52316190c42b924f0f923d2c3de88570f3e1e3c93191ae8c8700640f687c90f1e1c7c7a5916b017243948c583e9082f4e2c7d343e98962102a199d18b1e961c7c3e091eb0d761c647d390e513b616a44b391510e3e44742d289630eb60fa47c289e881731c7c3e48f4b22d61f0c3c781ed00321efc3dd8f4b22a202e4186c5f50b5102e63cf8f4b21ca16a489e911d0172404404a8093066609e41439217061a209c4ed43339f0a0ccc3ac827883db1f247a584170e3e462c0f6938b05dd07b600c81ed0f3e2802258c9c113d613dc542441780321c7c30e87bf0f76462c3c787c3082e1abc3ac86c10d7e48a4509926b0d423e140ae81eb096205748aa844c882f1e7c02e861d03db3d2c5da8a0500331f240f6841724521afc7a5918b0c860574091801900462842321c1ed0c861e3c20b82890eb20ce40b587570e9a274402c464383da105c914861d0f7e3d2c3c786470c864d1488f46478f7e1d6495f83548c870a240b586bf0eb22b8c0488a10882f1f2420b45e7920e342a20bc1ed02d6105c3c7918b0c7a48a435f87590d5e19042f384b108ea16340ab831a8bcf1adc35f86c10d5e1a942d4444da02216a220bc1ed02d648a435f86af082e4afc96084b106b1105e0f6878f0f7e1fda1acd01109c907b63e481ec8083010c020431ba71648ca139d2a902f60efc0fa41ed8e3e3d2c3c5878104e607b4144827b051e454418d83590d761c5ca708a170f0a102623884090ab50d663cf87c10d921224561431b8f3e0cb43dd8a030d924c5c1c0934683db09cc3c0831b03da0f7c1ac87190f3e1bc4a05937e86b30c6c0f682730e321f043c0879f065a0f7c02e918b0f16105c4d3844d06b20a14a1f43598f861e3c4fa87ef02f616743ad833883db0c6c3cf82731e961e2c38f81ed0de20d6438b84852136279ca66880f2426191a1acc1ed0e3e3d2c18d82730f0253848c287c106fa1bc450141eda3161e7c139805d0f861e043c581ed0f7a105c1ac4595a636030a226c28b13ce23842cd937e86b3269c3f789570516279c470859b158507b67a5871f23160bbc18d879f0f021e3c3c587c1107a1ab435e829503da11c49fe858d03ca3f6c0ab8358863709cc3c792c10f862c3a139c78104e61c643de87111366462c3c7831884e709cc13d879f051e1b2404987c30636122402c431b9e9602e2139d18b0f021e3c3c58f4b0f3e1c7c13986ad0d7a1c643de82ef052a0c6c0f6c9a711c21d6c1a981c703d90b4e38f8f4b29c21e3c3c5805d05a50c6e38f918b1e961c64177871729c21ef43c7878b11421f2c16942739e961c7c458827322d62c4ca704273916212dc2ca918b0f861e3c7a5879f00ba0c6c38f844d050a09cc17783df20ce0ce43ad859f0b5111364fa85a10b510c6e3cf87c30b2a22c4145827704fa279c18d848f0b510c6e7a58bb50f3e01743c089b30f1e1e2c3d7831b13724294226899d0c86266c1fb8b190bcd16564588f4b0e3e165437886478c8e12da57ec2851de9209e38f8967104e0f4c4b1459591621e7c3c5878f0f021f0c3df859500ba2b8c3ad8a178f022c022cac9a72316279c470859509c923864c989d29163462c3e187810f1e1e2c7a5879f0e3e1f2c23884170b1a055c470855b090e460c17787c312ae22c2470c79f13ce101c2148afd142d105e23893fd084a203c20389e68323238420b8191280237fa58fc39b076a29aa586c1b314c50c3618689e9161927461e589d10eb21adc9f6837d0f8127463cf875d13a20e049ae87c091630f2c4588fb89637067c0c48db492d308dc4b4485790ae02e258cc1a51b9526fe4df89ce962b33f40ca8cd6930b26142754b13890a4c62587c7bf14dd2bde7ca81f493bb067c6d442d395ee0b4c596440b88162772187c30f161b3a1474c83e51d1d1e1605980b50f0928364e58a0c96031f0c0fe8f3907952b8e19c8ae29403284c02e49b996161c8c500464393723b5c7158df31bb2)) (q (ReplayFast.packedGroup 6 0xdf497587d3078606f448f81ec8017268c00a871f0f022654196800b12ba025c79a8178801726544d1878100160f2c3f788e1070225c2005c995134606f43d5800b1e6a12140bd83c30f62277c0f6400b8f5626544d1871f0f021e2c2c285232302019c005899b02f64aa447083c3115e07c420484b480171f0c3d581bd01ae1e0400a8995065a059c2aa855d0bfe3e3c4708599109605dc25a8ced22ba1bd40f6800b165a0fbc1f58dc280170d2c1f1897d001626844eb8b0d036625343bc8aba934706f415d499b9e6a535428d41a79336069c1868944933b057488f83c5165106560ca928093371e7402e46b18f02057488f8123065e00ac2ad84e300ba1ac436184b4932b48a4271497799da484c2988570840711c4101495d81e25382178c79d07860bc24aac2f9078d155e27489070aad247e48f82d715e61724576491f8b5a170c2df8ba4920f1afc35b84ec85e30bc40bf48e18f4643a2458c71f15b62b742ea89b68cfb4d6c0b5879d065a024440183c302fd046615d81192196462433e923685a70b4c7aa44e789ce27d4a5648a18d8e073c42945c7893629ec2e48a9a882f171c2e585b91791002e4de8417034a37dc707800b1bc5215e89e912525b64acc242889e907b3edc7dd850c89cf27d414a86bd09cd209e31f863d0d7e1adca4c47f7977e2ecc2ef8bac8f974b6ca6392b287d30fa44bb41958312067c0ca8db68f771eec0c4819f1b711eee73081931b991c4616a82d715ad1bce16f82dd0105069e3ce816b00b906564fc8db2817f1bcc0d380bf032a37fa379c1a7017e3852352c6a51cc2063c70e46a58312066c70446a1a45e3422338c64d1409197e8b68a0485770aec32f8db1034a37fa32fc193031e367a328c65116323862085c1ed0b2a1c8c085865183362772085c1ed0b2a1c8c58c89ce817302e408541a9831e06a2323cc47233d0af615e85b30b722a6a321c3cd07960a2419c45ef83ca197a2e3cbcb0b662f7a2cac9fd13ed03863678fbd2375035e07080d6894f28fc51785c71465126e2e685cb14e1105e6cc8daf001636fa205d06922590fa6250849d1b910ee6038824312cd0cee17f833a86e31bc47bc817a82c7058c2c64333977a2a4a190c091070205da178c16b0659069e0d380bf031e396a08cc0b302320b4e378827b0d9106de0db8cf68577066c0c4819f1b39038607280e084f301248d7808f023106a60d281a71b6906863788296832305749b6842d218600ac41f83210249042e08589d4821b0a0c9b5410b8336062470340c983de255a05fc19b034206247014095863e42ea00cc01902ba0bc404a82d30e2e00640ae879f2166048c3b8802b021a042c7af949709ce1afc02e40bd9bd23a3474a845f0191006605e809506e209e404a871705a6064431380bd06e21f0438f84750352149424280190f861e2c4c385950f3e13c458183bd0576462405f4191817a0b4c04a8371032209e604b817b02ee045ca4941918e2e483c0bd40bd817a189c00c81a9012a0b4c3e18bb504f24dc49c59125032109e604a82d30e2e1c7c05e862708ea00640d485250f3e53345818fe9066606a43e18bb5032102f63e480950e2e0b4c3e180190f3e0ee405e827887734f8c2d44371812a0b4c9b84359879e0e42199d0cb23110a36146817a85a702542f787c30bea01620d4c7c91e95068e0d181a1035237020d1ce75033e37520cec1a305a636840ce8e26834739d46e081a31c2102f6959871709da425424880bc85e311d4313858c84f312dc8cb848508e21bcc20284e6812b1f2404a40bf879a281205dd31b1f99025604a815d22aa3d2c04a815d00322ca48c594af1e9602540ae87cb0e3e538400c82f104f21f0c3cf92c70246190435f8651004612c440d83331a8d02567a58019017e200c7a580bf01762ed43e1801901290b4e0cb81991ba902ee05d80bf0e3e3d2ca70918b295e09e400c87c10d5a1aec1ac8157010611c44aa40bb80323d2c3e180bf05a602ec5da8095812a2812169c0190f861e043c582790f821ab41ac81570b1a11c47a0895d05a502ee04880ba86b309e43e0878f0e32462c41e8318861b48a40e240bf803209e43e180bf061a3d2c7aa848b0b420162199c2d715e90c3600c82790f1643947a5871f23160bc4a70908f161602e44f18609137d030e25b8027091630da05fc0191e961f0c13c8bb5017e030c50242d39e962ed405f83cf140909e613c92a30c3a1f0c13c80190f1e1efc7a592c1176a200c5378a0484f318743c0878f0f7e0b4c13c4191879a0642169c79f0bf63cfc808875b25560d5213cc61d1e96006405f87c3176a1c7c8c582f10f7e1e7c1ac82d283eb068458d41ed8772067c0cd8da0807300e46f941c58d5e1afc25640c3a6de0f3205ccb0b0e46272204ac37d079900660f68095016a00643cf87c90f1e2ed405c911f00ba1d6419a827f24c502e60f68095016a1f24a57918b0f861e043c7878b00321e7c38f80b90e2e121406187bf25a616340ab81c503ea09e49398b03249e533213ccfdd065a19320fac7170f3e12148a3918b016a425492781f4838b1c5c3cf84850de202cc08c86c9049a206c02c41198eb21d5c08c40c38e2e1e043c5879f090a451c05a878f0de21c7c3e080c3257e13640e2879f04ea3e9c8b78b41059507163c5871f0f821f247b293ff257e) (ReplayFast.packedGroup 6 0x67c6314055800a104c92d80371b22356463c8d051b0e08940a584a300aa1492038c04b00ce1afc0bc806b16f616a2035c00508260712033c0670f86002c07e847500961d5c38f921b00ce17dca67890d000a104ca7887590d5e161c23d828316520ce41e740678e3e002c23a921b009603f4002841329e21adc35f86c10eb21abc0bc816b0c8a0ba4175804d08f62674959833915de0b2a025c0711e6a002c8fd809f0f3a1db402e8067021a012c2aa81188097019c04f876d00e21e74035800b0e3e025438d820303ae042c02480ef055a0ac406589910f563d6402584df0ae21d6c29988a082171c6c2ab84e909da1d6c0278491128502560058067021a027c3ce805d00e247ec38f82eb07863cd40bd82ba80e3027c3e180950aaa027c3ce806b001601748fd810b050a0a0c1e1827d02fe1e047c785850b0e144c0f3807082ff12cc25b87810f16101c238855a8217002c04f879d012a1c7c786858505d61db47c785550216144c0f3817f071e25520f3c775056905fe4708954821717fc04ac09f0f86027c3ce805d0eda002c8fd806b072a019c08687ab0f1602541e283c3021601c6596865101260f54038410b821614bca68859d263625fc9d5410b87a2165432882bb211e1c844f4937f056e01c4049878912ce0ee44f787490c1e12ec5ee85b71735025604f800b23f61e7402e8067021a1e2c3d5876d0b0a02541e0810b045e0c7c4c993ab0a66430c873802502fe0aea085c09f012a1e7402e8956812b027c035800b23f61e7402e8067021a0f1c3d48651211e042c04940678b0a027c035800b0dda1e2c033828304fa203c0504067813e1e2c37685850f3a01ac005871f05de3ec411792ef13220254061806704aa079c462883e84ab01ac38f800b013e1e2c3ce85850dda0bbc7d892ef230a0ae41e3825524160f6c4f942ef81424824792802719da399215cc9f105d6203c14180a0856b0dec30c83c681430284259409f8e3e0ad43e985f3013d0ad638f87d30f1e0ad42ae8b0e856b16a438f87d30f3e017400591fb00d60ae415a87c085731c6456f9184856b437c15d828307be2b7a049c5b5012613e45d040d784c60f2a050c487274901ae005871f08ea463c90d848501421e74376806b09b62bf415c406b8e3e002c23a921b231e121405086ed0eda1e7403584d71f1e2bf4364837f01ae0f1a035c71f001611d490d918f090a0ad405086ed0c8a1e7407e806b121207ac1178fb112ee12d41418f2509a6191a035c06b009e3d2417742ab85560adc36446459e1a227c88440a18e3e002c23a921b01421c7c0058475231e486c24287d30bee191417583df87be0f3215ac71f001611d48c7921b090a15642ae855f056a1e74376876d237a191c141805d1e6a046608c82ba8c8f0bac15c8f48856b0ad438f800b08ea028490d42b58abe157438f800b08ea463c90d8485056a0bac3e986458f3e1ef457e42b5856a3d2230cc6f307c516d627d809288ab11542da45dd88aa263a200c40108a610e22d2c5a5092a24b2292c0470fce0194410887d080245fc21c44f7820a2e1a255c00508264634271851a894b14bc79f448d92720d5221ac43528261e6c54644118e462d5a204c6f90fd90d2e3ad85dc86431b444a942af8bc20aba186c21322810bc609e91a485a703cc3234299822a0c82146c985120d07860a281e084e711bc4a0425784264a4a0f8c5812751075e246841081a725cc06941a78dfa4e520cac3db123502ae11b80aa83231e8412b40c182ea249205cc7a31215024e5f484f7177d002e3c7800b037a4a8c38f80930fa602e429785f30b3d02e60de80590127002c04989a500ba069c3c592a30329024e38f80930a363cd42c2800b0f16075c4d5852500f216a4951879d00ba1eac0c886410c7605ac8738619133e06243f0409380161c7c2c2809301ee46344ce8f3500b1024e005878b0b0a1ac2005c0b90126002c3c089a5018202440f8927504e6027c02c427381220bc40b5852f04e507c618694d526910306005878b03e2024a05cc71f01721f4c2f980588173002c4d287810f16155404980c1017209cc186816b24e909ce3ae832d064107c606080b8813f14bc98d94d10b3a167c04f86bf0f421e044a141798e3e1f4a08cc8e102f5042e3cd941281271e2c00581bd0215002e38f87810b0a002c07b918d1e6a024c33e90df01434bac3e940938e3e1614005918d1e6a016404986b70ea6161c38f8585001646344d584a501ee06f442b816b053201ac05084f10abe0462050c6b70ea6161438f855d0231024e38f8585001626ac255918d094a03dc05087d30f3e1c5c04940a181421c7c2c2800b231a26ac25584a501ee1e741e087c302f2024c38d84d309ae07c2050c71f0b0a002c8c68f350c8a26ac2528411095603dc00a80930e36134c26b80a10e2e1f4a050c015235e1e040de87c316161a9445883c3014207c4025c04b0ab2250a0f8c3e31f59024e04982d280171e2c2c2871f0016268c0f886af0c761d6491484e3067211ec28d80791e6a09cc4d641f19346002c38f87810f1616140f883c1069605ec79a851a83e3268c38f800b0fa607c4204899b051910262f991b302f50d2e0be87ab07824e1c0bd852f0912264c2ad84b483e315640fe41798ab21dd206bc5550ee9002e38f89a30016146c79a817b0e3e))) (q (q (ReplayFast.packedGroup 6 0x18fc93983c9127e0db4285850f259d05b6858809124d50106020816d056e147437682e902e21f3428e86ed0d6a0ab475881d7060e25644af4307863a1be416b92d102ce49d4183431d986a2eec2d78c0a860f0c7418385b717590c1e2ef8306863b30c45a98bb303b20edc0d143078a5a1a8c839882d11f63f5c2c986a909022ee459d83ab213905c6156851d0f9a1bb40b882e99872303c2d78bbe82e3075c1748193060e0ec40b8876918690ba60eb82e9060f2e0c2db8b6c85d30f541bb885912020ba419087f728e50ba661387b918690ade0b680411d620ab428e87cd0d661bb415b85a30a6e2ea405f8945024607d44a78f0d07d2068c57682d717750ade15b80411d620ab428e86ed24ea28148be82b8856f0104156851d0dda1acc15b85a3017e14dc09342ad8eda1f920b6c0411d621e740b682e9055a147435a86ef0dda17f412a894f060e257c220872b22aa00b4014874b0a720c72183d2dd22362812174c04105d20bbe376851c85d305b444080411d621474377895b0a3a1bbc15bd27503f34874502416d80820ab40b68aab0a3a1bb43778a5f154e29cc1908a1e82db14743778eb1056e256c0b6857503f229b45638a57073e28a20fcc1f905d23a4215bc79d1d62147437786ed0ef617643b682b716ea3ac496a82b8856f0adc0b393b5017d0ae617c8365288a43ca15bc2b905de0f5485f82b685df2974532841514b107e65c88b3715d62e4c0ec83ab05ae39b40fc8e7485d30e5c1cc8ae685730ae446487b505970f5453442b991fe23ec82c8f2b056e290c5328f2314350ade1ea837706ea2862156c7cd008109d61d583991661010602087d2829b172c54940bd8d9e1be482f40b981263142020c041055a2bfc55f80b90c022b044b085cd0b96053455040b980b2010405e8881055a2afc0b9817504ea240c3c389a901721bfa156c059017a22040b9817500821e8412788a70c024c6c01782ad16ba2b044b08e931e0242242e685cb056e29d2156c307128d097636e905e817b0104531825d017a010402c8a2115822afc36e83d520be1c1454293e302ce232c5494275a12e1e1a12ec04114c6173c05e8041157e28845608aa107aa080e7fe88fb1e561f7c1d340bd8406010402c86e504ba2afc05e82ef063e059c560896104ea2c3474940bd849a0dac05e8a6315820f544b08ef2817b09341f1870f05c202f4878427592c2214212ec203008201642e78601157e298c372848f0e1a222c0b388511581080e0208b8a817b44f499c409f86da027a020c20300b21e84020888102e6097405e825504b61cbc0858f6b0b360ae212ec059008222040b982030b321804386825d04fa141c285850f0e761ccc93a838704ea0dfc73a83eb1d020ab4502425d80b2080c02088810c021c342cc890304ba0ae43718ff71ed612b49f99125298a096215cd3d90762170c1d68ae084bb016402088810c021c342cc890304b90ab63a1906e84bb1e8439d873302160e1c1c4920506f50106101804107e202f212ac2e9059502f615682548083080c02c87a10c0212e4247870d07e609f439d87350e66042c283850b09a2136402085a3017e4a449ed404190961e8413e82b922ba50fc0148109021e0aa412e8425008226f41fa829d1b8a3e3405e43f58c263b821f9c20307e34dec1d885c515d109f613e86130c2a3bf2101c0590406229c12783f10912171a1f8c6010f42042c2bf896105950f9e1ea83d7076a2c421f2c24d005d0dfe74582758c2618547788efd07de1cec762420386fe0ab412a86e500b21e84300848f0e1a080c983888b07c6059c1f2850704e90f963d082ad04aa18042479307093214547a284a687bf4f449ee905287730d0c3c9437f8b7e0dfa1c7c109287d0dfe2e2839b16f90dee1bd837f07ce0f94739437f9d060fc473b437b8c260fd41f98eb884eb1af437293f304ea469c3c6830f0c2a18447438e9a85970b2c2848ea886d71e84800431f8b3e34fc29b86d885df1e8424793e30e1a167408b943e85d3181430486071d450b2e30986151e150b160f19402857303dc2b4414d8e3e3a4c780814d11263bfc39d87351d8e3c0c1f7822308ca3ff42be88fb112e1f7c43590850d0d0ade38f849711263bfc39d872f021645bc50542b589062274a4e42ad8c0a1824748427d9d22184474742559d26184c780410b8e5e042a101c6e51fcd079e84788030d49075e57d85b715d906161eb9077283105e60bc8e1d1b9a062c730417f978a13d45f8417982f238240c28daa82f3065c0c18db8813303c404c410b8e661b22035c47908ea1cf200ec513003a01ac0b5858513ca1afc3ac863b0d5e18f431f800b021606f43e690110a563cd43c5878f15924a8c1e3844909560ce42568f8724ea0d842f8401d80d61d6402c901102f2007400f817706fa411a0bcc06b00b24044951858513ca1d64295878f0c86138c2e3411990b2393206bcab30ba62a22035c06b0f9a035a086c3d507ae28b206bc10b01ae1e04a2040d781ae042e03587cd00b1032e1e99470813f0dac04140718b7e2a62035c00b153216fc55e4067823a2a6202ac0252891012e53c84f51511002e005804b00ce16142c3807100d6043438f816b05d618ec31e902b23f653c42a3878f00aa53b41464055800a104c31d863d0c7e112402a8a15058a06241b09155012b) (ReplayFast.packedGroup 6 0x1b44f681bb080604240c986c10d5e190431f801f024600bc03f9221046a1f3414a83cd02ea0162115c06d24b206ee04a81bb023e01b40c9901100b205ac3e68d8324422ca2111c3352252498a0f0c7bf1f2506ee03681930d5e4044172851d00b101b603681b7832606f2036c1930d7e1d5c03682370b3a06a42b7816b00b104ce35b86af28d901b60c981a9046e15bc0b58059026606a411b8861244e15bc0b58091032618fc0db87c70bea1efc255806d0a5606eca4286490676137c67e819b196106ee35b86c10eb218f432082c6836f21840dd817f0ade05ac002819308261f4c4d48600826706a411b856f02d6024443080050326104c35f8757142201ec099856d0b760162099c1a9046e15bc002841301221afc5088785249203d40db807b24464b6c12f886103c2003c099845d006e1d643a9863d0c821d3485784eb16b20b8c3c985e70446104403282db1112228c14e8685045617c434b8b33093a1402171c0f500f205ac0c987590f1a360c93987c70c8605cc2fc4237826606a40c980050e9a404414385690a7a05ac3e6823709b614fc16b8af115e5060e6428c8703063202149c6c10eb21efc1c9864283270a4c0c9800508261afc35784b50eae16743e784e485270a4c17140139032208400942938d7e1d5c0c9859d000a104c3e7862705250b8e17183610807007c201436185c6024400284130d7e0d84079862d14210d8617186bf0eae064c2ce8861001e15ac3018005006e078431780f702fe2c0c2888b5912f2423409993d504222464454816485c7064c00284130eae1d643a693ed0f9e0b8c316829285c71f2401087cf0eb21d343ab819327da0b8c350862f22fa15ac581949f12f22212171c7c900421f3c3ac874d0eae064c9f6800508261abc352862f09ca40147b982af082d088e111821b24fe348a0c9c1930c4a1f3c3e8861d0c420b8c0d4836101290b8e0028413038a492429584e48327064c808800508261f3c3108293838a13920c9c193000a104c35f86c10d5e1d34048856f02d61f4430e8621142203d46c1879305c649fc149441188224a020c9c6250afa025604a8c650326335a2bec62503521f4430e8361a2aa4964910811e80d3140c3d6401f803e01a409142c7858e0d8204ac189012905062be8cf9028232fa2bec13f0296331a2b1c1710ac63e4a2bccf3f10b512c64ef93be8097012c25843e98ffe0fa21c7c6bd0d8a1ad41c7456f800a104c93a935b038915a680880588ab717fc25286008aaf1e8c9da43e98bfa3ffc300436187d20d52199d21d03530d844c041998666170c2e28a7a831b06a46d181931c05061e2bc818d030e066470044b189622af22a4cf7b089114fe6558cf70306337229cc37d078d14b63a787550eae4ed20e6c1cd27e91456337884486ff15ac28a875b11b50db63d1940883c307841b6428f8d7e0dfa13dc27b051e1b22292c56f009e234a291c4b71cca1f2c8fe45158e9e15aa049c96307aa024a11bc283117e08dca4044db8a2a16fc26d4515981616cc61a450b9cba063c70b45038dde1bb493a436d935e0db40a18df68a031c8c281418d831a396227ac50109e912fe26184bf1be11426345896a8a0f0ed457244f5941e3a3a0c6c18d1c2107560b790b3223e07549da424d82d613d205cc24d1189024e04980b88a0314040c381991c0d140672f818d1c31137e1d684de89f742cc093911f1e4d13d612786ef140e282c36444f19e02153472a44e382b24b2226fc39b076a2cd2098c47d0261136e2d68c0489b30f5c2408f19280d0bce3be82f289ab13545cb84fb17ad135627c8bb087b3487409385371e7d04661ec811928e1134e2a4854f1ca50e1e1c38e2c859f0b3c57c42bb85760df459644ad87ae501c7d086908947430c41f449991663f12248c2cf047a099a246d3e112ad12061eb900688f71dec85e447381c64d8a220c707059e1a449e08266840f1a3c10344338e26069a20ac1fb22f10fd64748f17202e23c445688b90ef2199425f946687e73bec77c854b1ca10fc6106917887530ea436784d523850fa6115835a82571254249812b005d0f9e46788d71e5620bc3f183a487930d941e28744876f10cc33443a78ede473a1cfd4250e110e5e4b2896d1b9a06646d543898d6e2c0c2784207840e45821c3c1a51bb50c7618e8ebc86ff1e8435986bb09123ad21bdc9730919075e30281d686db07844d78e1a86d724142d1431f80fe01dc2914237846e1e4a025c9c100950c767768eaf1362377a183c8010779023e0479125041200ba174c47312dd0b8628e87d285931e0c0aa92e0856f1bac2f742ad8eee1ba448484b2818f3bdc29e853f1c6d000e16480c70fba1fec001850083af3b6c3098e7c836b1dfc3ae417f81ee4542049c09302fd027e04f86110c263a620b8c77122bd027e78286151d35010604f80410e9a1abc3d68058813f027c020874d0d5e1eb435f87570b3a18043e9852b000a104c3a686af0f5a26a40b88623284633f20b8d011000a104c4d4816d02e21cdc9ee409f80821d3435787ad0fa6016402086bf0eae1674300852b036a1d3435787ad013e188a0dacd6d0c2633f204fd011000a104c4d4816d0a5600840b882e705c20f8c0eb850b013e06d20ebc74d0d5e1eb43188b3307ce33fa0b8c005082626a480886c10d5e4a3c0b681e90eae)) (q (ReplayFast.packedGroup 6 0x6760888a63076216d416b825f037a1c7c9c58a3905d61f0c1e983cd1cea06249ce41878b6a1bdc531824107622b048eb913b1fc23cb41bb4111876216d436982d70e3e1e8c2db8ac1056a28e41eb87d30eda0c04291818703b623b405b883d06ba07ec33c83570f2604442ac9352830f16dc15a85b50e3e0b5c12f82eb0fa62b0451c83d70f4606f415c8187033a0aec58592b324ea4d6c1c185391bde15dc76594111d99067612f85b50e3e16dc15a87d305720c043b68a3915821e8c27d917d050e41bc55083570ef607ec05b41878eda14fc0ce8069030d0ae629183c106ca1d2c8be8411074e0ae215ac2b50a322aea15ac5b50b6e1c7c3e98ac10b6a1db43bc892302360f6c88385a70a4e007c99d8167149e2ab4457935715721b9c20b8a8528260ad22dbc14d0f862afa2dacabd0f9a0fc60a68abe86ef0f541bb435b87c20fc216dc2db06b50c8e32a865d064516be27090b88b33003c7a545958652482a27bd19309ed164e0a992e48b0f11dc4b744d189a242e2266d153005a46d21cbc2390ff90b460a784cc834f08f416881a682f305e486f83968b0b003c3c945698e361c547ce40198b020062205c6dd0ad24a3413340cb87a6102c065457f80ba3e122aac55500310dde1cc806d05ae4c7c1bb457d8df215e616b86d307aa0904825913b119a4e4430a87288ae73cac3ef86e1019515c62cb81708adf45e40e3848c8ad31b743d341218f76048484745638766430416b8fea87cb09441f2400d81ba1304006452594820b5456842f38bbe292a157c88f05e50a563b884db2371072e76482af0ac502c649c81cb01620a52157cec9055e177c5404305805e1494083830489e30b544cc44d3823a53021f9c3f309a613c22b1c2af1505155e2f08a8a8007000c2b1453f8006155a1f4c00307d10e3e001838e86db000c1b6427b800609ea271c00309c50b2600182c88647000c19141b5800606d2162c0030589042e001810a82e3000c0b8452b80064812291c00329a51406001943e89d7000c47044db80064b821b8c00306e112b600189e68957000c344449d8006262204dc00301351136001898a8887000c4a5442b8006110a154c0030551105e00187b081a7000c06944158006517204cc00301310d0e00183428827000c30d441180061eda131c00304c50176001805c8807000c4a143b980064eaa1c4c00328050dae00193b486c3000c7b6433b8006502a19bc003122d0cd600191ac8667000c9d3432d80064c1a195c003114d0c9600193d88637000c96442e580060cb2171c00306550b7600192c685b7000c906411180060442163c003235d0aae00191b08527000c889428d8006460a0fec00303f90a1e0018f96850b000c7cf423780061b2211ac0030eb908ce09b852482c719e40b1422b81ce4d8a111c8e91e2e23c445c93e51fc2238c1e8841483cf22f421d41e1804e00b4249881a83af043c8f48138838b000c1318b3e83770ed47e841b79562146451b406f805201ba0d4c3d514c1066635d8495122219d20cac5e31495064e24793d68307000c1dc416d8f92529a0b5c003050a0aaa0b1c1fb297905063b194168267000c96f411f8006510208dc0031e7104661da937481d7141429140d78e0e046205bc7070959023e2b981d680930124047409586d623aa009c6fd002501b61cc876880430bec4a3401f8a6e065200ec65f017d004e1e98fa4801f160400e40058e6e1f4a001c1b70006001400f92a3160a2c52001c01f000a05740018475032600742c64005800601b4926801f08ea064c00286af0a3a016479a918d0f1e1cec931400580da4934001828726b6097c07b9151092e2184007801f08ea064c00280370d821d64357863d0c8218fca4b94af231616340b18b59004249cc09d8453066e10ac94585e7064a1cec3f38065231a004c43e84b9256e3432036c003003e064c35f8757003a06a407b80950b3a01b40b587c32566079c1c487c4812b007c0c98003003a06a43ab806d02d61f0c9ad822a80db064c02c801f0326000c23a801d02c61d640d494af0a56190a010cd03033632d2001c01f0326001420986af0006008400e92a3038a147422640218042007c00192a303261d643a6875727da1a840028413038a209c0cc87c30869008600f80030042447c96a878f032602544e2828d03c21802010c01f0f1e000c0ae811f03261d6431d864100da048c7a580231652088c0b592d50d6e1abc05b873d03c21f4a001c01f03261d5c360863d0c7e04cc001801d0b0a161c926828710c215c4224828d224a03ac95989bb05ba23e41189262800706a400f8133104e18f431f9497023e064c89e878f01ae2184001802123161d6431e86410635000e5ac8141001e0014209925b12c2363c6ad8d8b1b2e327466984c1044a000a06bc01f0266209c89e863d0c7e525c0c987570eb21d349f68183023605b433b87c70032035c5f3416d9a1248f465d4133803e064c00284130eb21e3c0d48133003a0a1c7c281c502da15ba099c01f0326001420986bf026602440dd413383261d5c099816b0f8608ae2bc85fc82670a1c00f878f023e064c1498601051a449495981330fa506ee7a58a10823f1e2c00f406da23e007e0db806d0376100c115811f046e04243ac863b0c820ccc00f8123066a01fc03e8233046a49ca11bc22b023e) (ReplayFast.packedGroup 6 0x4522029c6390c6a017c0298cfb028a052c09f8caf1a9e33241a48f4d1a52452c31c863300ad014e02f86390c6a18cc0298d6b0292050c0a78caf1992353c1a48d290402208c40c8f4d00af0c2c1948056821f1f5c066c08b011232441638c6e80a7014c664813d195e018662d805c80af077c689405380ae014c02f86390c6e18d40668c9100c203fc087810719c232bc04581470fae353c4118349019f0804694406180c2017c62d86390c6e18d48fb915b0a8e15646b28171087221ec4148201019d0336030805f18b618dc31a80ed019a47dc8ad85470ab235940b8843910f620a41ed80cf9a520d246a78f4d028e32ba066c06100be04ec31c86370c6a00ac0118137019a041c067829d195e12e40a38d4f069234a40ff882b10fa10dc6b2846b072e0c1a1edc6390c6a0802001c36500050f262fa9370874314bc8f4842b0ad90c7e29b802e85e70f5412083990dbd00867f8802084cf0fac13342efa42619ca170c521074105ee0bd82998b5a2a420c1c485082d05ee3e78a9282430bcc526411182221f0c53541118b820f6a058c1b307624e4203ac1750b6d002e3e7812126161c7c24b8111038230a4377879d037a05ec2ff86010eda1224425852f094a0ee4a2182e508060a64005850107ca4d2c25a870b23020c7c07e80b1024a01d432a863d030604342b4856c82f7125c08881c1185206f4090930b05c205ec244859d29aa0f6429b89610c9a423a170c497022206f48ff84350d4a1c7c24b8111185206f43ce80130636017417041218e3e125c08881c105de048461481bd086a17fc0bd86a5223e42cc00982e1863e0952090cc2907c606f4377879d091251941b0851d1a7e1db4172864d27e61c2c18f859905c218044b0812085df0f0c17742e18912212c2978549026615b2088c62307921e7419a87cf0e3e275c3778c2902220f0c170463b8b9e006c33b43c9833a188c3e7879d066a0f8c08683c9037a1db438f879d0c760f6431ec84b165a02cc2ef82350a6e05dc285d00b0a1518ee0de876d0f3a0cd40ea817b0c76063c0c4810d1c2d18ee7028e5c8c630b9432646238c46189e2df8a708c471f3c009433384960cca30ac77109b515ce9d083e28933160431743d38ef602da0fbc6f7093207da1cec6cf073a0f4c16a857310be233c1fe861527f515ce1ce85728c431d9436d83af217917b62f6801a8c3706d4236877f0cde159485744aba6a64ad429b9454801f003c0ab84aa8c334f845ba460f84c61802075c74101d51826376850123fd1816143906e86db45c451942a786da0a9a05cc36d01710ad61b682b487cb0db41f2430586da0c12058c36d016116961b685a483c30db40f0441986da10621bfc36d06fd02561b68094855b0db415645f986da5132020c36d008117de1b6933283930db40e4425986da09620f5c36d03d517ce1b693108be30db434940ab86da02aa2f7c36d129100861b6802088070db420145e786da24f22f0c36d1275177e1b689388ba70db436c45cd86da24ca0c8c36d032117261b6892881830db4060401f86da007a2ddc36d12310cde1b683368b6f0db448745b386da4ac212dc36d04b5169e1b689088aef0db4482455b86da240a29fc36d1a65149e1b688f68a4b0db4457451386da22a2265c36d112911fe1b68890889f0db4440444586da214a218c36d109d10461b6884287e30db47c5402f86da00ba041c36d01050e961d28a3e87b71f2400943a58f9205321b6c5130f9e0db449b414d8b8a05321b6c5cb12250bfe366942e85b31beca3542cf8a5e1e8441f42b9859e2c82047c08f1db6182473d4251890a0942153c77105fe08d2128c6f1046d02e6378823704a202e2027c04f03c2113a124c76b272d091e3bd8b4e8487194c11a41c18f9e004c2df8a9c835b170c53e41878442089439341698366004a088c5251482295c2228a6c81530db428040138b6a16dc56086f907e2061c05485cf0e3e248448e8923048629d43688013053a0a9c15a81ad11fe23ec531887f115a3cac190839b14421bbc1258333150a1804025847f03823fe4a0f8263099610bc16c8249048e293c0df80c506ea2aec3fd816908621f62009c24314ea0fc42db8ac1030e02a42da892314720f5c08888ff11f620cc41d8f2b0e12288415c8a6307c6004c8b881fb22f2293a15cc3c31206148a121c3f1037a1db40c387a1015216d438f89230dda510c15c8a3905aa090c1e180c113060bac1b58b0a848716dc56083f1057228e41eb811111f63cac47f883b0eda510c1ca80a90b9e16d437c82d5015a0d743768a6307c6090c009875125e50ae60c383f1091216dc05485b512460a9c15a81ad11fe23ec4808a6310663cac3f183a51442227c614855b2792293a15ac01f0a4506b62db83f1030e02a449181ac854f16dc1f881870152248c08881ad8eda475c0609106822316dc56080a90b9e51cc2da40a9822202a451083f1033b1bbc1e1851c830f2ab42d98a9282232a4c08885b3155904461f8876d015228843ce8a930b6e2b048eb8a630736248c088805505ca30a45278951154214bc4994111952647fc2e48a74815306740888a6304820ec42da86d305ae097c38f8921123a2b048eb81870df20c8403683e722762aec05486d70e520ddc1fc83fd0cf20894279846310aa06b48bb883b26c628e417583e3054d)))) (q (q (q (ReplayFast.packedGroup 6 0x66c65740098c6a005c664886910ea017c6b2803710e6011c67d804d19c2202c822887110d6207c021805300ae01dc0ad8d4f009235cc02d8065043a085c1108d131a5234ec0e38515053a0ac4648812d0012031202fc54d0801016e31c863300b6039406f8d3b18de200c324825f03ba344a02bc869009a4554670404d9016005c664805310d9011e4388829006e026c02b804d1ad61504657815922aa011c670404d90e220a404d88670fea21cc4348037002e332402180530c7218dc0428d67009a035407c80ed01e6019469d8c9118de017c110821b015e021c6948d4f1a26097c3ea8595020232ba026c0851ace05844388829013621a443a8037002e33240268d650ac22cac6b7404d90e621c400b8cc90086014c31a846b0cd6084403280e91a7601341178d2909de344a042c16110e220a404d886910ea21ac31a863301f611d43148083130e08442a38683080235cc6b2896f0109026e31a845d08b6117c2298d6b1ace35cc6b2816101f6161c042cf311a520c3468940579042220c4348875006e005c66480430c7218dc31a8057195e04043ea8085013633840668c6f010e029c0528c91180203b425c84371aca4a7414d8d6f1ace13fc301860b176a35aa066c05710e6202400b8cc9195e18dc01b8869008618e408087d505e2026c670805318b60b1c40e8c911eae057c6a783111a2609fc69d822101b6019204dccaf002e316c0b3818b011631bc13c8c9080af21a401b80171992010c62d86390c6e467c07f81090faa0334670404790d2005c664804318b618e431b8105019a1f5201ec46503ce012200bc0471a52039c0aa809b1ac203bc65780170422086410a8d731a7614fc07c80f519f6065c637401781de32bc019809b1ac2039c0aa80471a52011402b8d6b00a618e431b8635040220ac3f8882910fa005c11881031a7600f46b3846123321fa463780d501ba26d46488d65227a12e421b403d88de03f401e410381ce005c11886390c6a011c69482010fe203bc6578033013635841a38d5f008a015c6b5805325d2359c237891507de33ea00bc6390c6a011c69482011046206404d8d6101ce055402b8d6b0c66344c12b825f020611842328d671ae6169c11c8d3b002e098463741038c7218d40238d29040218cc07380ef1056228c4148caf0066026c6b08155008a014c3f480d503921a0c6b940ef81ce011c69486390c6a18cc0838f4d232a0c2c68982132299026e04d917d195d026e02b8d6b08ba039c1a38d5f02aa011c69486390c6e18d404d887110d220a443a8201040a086410a829d054235cc69d8c9112d203bc236909b1aca338421b818b0972490c63740e7808e34a402b8d6b0c7218d46a782170402208c410917d195e039c6b0845d0135039e6a780471a52085c31c86350402208c02b8d6b1056228c0248d7322fa32bc87b881901c6133468940e38c7218cc18881de81a70c8c19340498c6a18cc11284650d05011e1a88d5f0692353c1a780571ad6014c31a8633009235cc11284650d0622ec451886b104221341b183ed07d60c2c67d8d3b1e9a054c07c8229195e020c1888d13044e09fc637809b1ac2119c2378d651ace011c1bc409b8c6e18cc2a0841a80930d446af83491a9e01240a240998626211a024c0d3026e04d42d38d67013215942988d65013603740718c91009231ba04cc0571ad6034c09a85a71ace11842a38099045a0d446af83491a9e0d3c62d86390c6e18d43198171046a3d343298caf1a260c440ef881710ea10e46b283ed0ffa03e467d40d381320d246a7834f00a6316c31c863301a608d40b886531e9a344c657831103be2064423836281a70d3c62d874f0226034c04d8d6508da196a069cc5b01a6359c073849d19f5034e1168477122a33ec06f80d918de324415891248137015c6b58457008e02641a48d4f00a6316c31c86330136358422683271a263d3401a8caf0fce0c44189409b80ae35ac22b804700a618dc3198037252a01944248873083615041b18b07195d02661a48d4f043a344c09e811318b6088469d844d1ac2071c159874f00b60d441a780571ad6186c6b28099050209c420a810301a61494222854719c2147c04d8d670ace324204cc1c7045a089c0f981510d2a0262081c4150ba64d0204cc6370c66169c4b480831ace324407c80f5098233ec6378617093e1ce202bcc5b02ae45f402b80991a520d246a790f7027a089410e82210e9e044c6b98d131a7611e44b7833d2416071c22682df0c9e14247ed409980ae085c10c8d4f0f2235ca02bd17d195e015c0cd8cfa80af18e431a80571a520804415887d18b618dc08185470aba157c09d8d6f1aca35cc402843d08f2359c25c84c70c52026464841038c7218d402b8d290402208c022917d195e00cc62d863711e63384081810e80af0d241a88d4f1abe04fc67d805711e633840ab86370c6a0fac69d80f9045218ac33581eb0b2635946b385dd1921015e09f8cfb06a2357c1a48d4f22fa32bc31b86350a8e157c6b281431ac2114c21c88771042150c02b414388e2050c0a2c3eb1a75050e11484ca827f0d446af834907da353a09ecc5b042e089410e8d291ae6344c1a78242827718dc31a85470abe359422c843880bf085410c8d3b0be235ca02bc1570c6e18cc20d841d1386114422f84971ace35cc31480fb0bde) (ReplayFast.packedGroup 6 0xe448fe86b3080e0f3c0e580a113ea07941824089894610b2043d19713fe0d62039c1bd0102477c180844f079e18943d081e10b42167c35984950e9e14dc24e802f039a0d5a00bd3a314d9005697f8043037203ec0769361001a16cc03984e31f2213ec00b879d0f461ae4361879f002a137c27681cb1ae101ce0de87cf00e647fc2e34073837a25d43e7808106024fac1a3834526de1e8c9b0878f0f1a14ac043837f079e01cc8458675230a1392039c07309c9021e0e584e922c2103422540818796137c0c64043801a010c04081b901f64d842d98087255206f4029838102fa4d843e7852b079e14944ff90c2810f020400681b901f64d842d981bd0f9e021625b84e48103010c0de800d00a60df41c08383072a05f40dc80fb26c216cc1ae81ab0f921e0c3e7852b066e047c1e7801f0b363c444ff820b094e529c0ed818480a71f3c1e5404382fa00340dc80fb26c216cc0de804305520202021d34f001a4d842d981b90f1a0bb407d8085067e0d141a3948302fa06f43e8936125fe1e3c3e7852b008602ec2838087077a0fcc0298dd5034a389a043c88724324aa42728525095d02160de80851e5205f4154862504b6453a042c783037a4d840be82e5010305dc3e780c30b8d01e61dd80c70936305a008c2c100220b0a021c24f0342010c2e340759e8e4c6c2db4029804600a41194073890a27fc05a851280cb3a6c723854d1d2d018e1f18b2c80c30f8c285405f8ffe15c42fe405b8f420e8202bc63b0869014e38882b880a30e642be404d85762812024c43100e9011e3aa80b880871e8c126403d8eb6169201bc3d7088100d6148831c80671c141fa403182fa104a016c5d516e1005e3d082aa801b01e44e3400988d61632000c00118de00340d28cae800300246b0800104e6009c0008009083e3582006c0611ad6005c0068c6e802f00c400080091ac2005c66484a922c60b4c0bf8d6519f6338422b84f7009900360198d13006a00cc68980091ac2316c6a7800d006e35cc8a98655005a034ca2840378062014c01e8613233e33ea006c00d0012358400b8cc9008618e431b802b01fe04248a98ce11ae602243ed8048806b0ca40b7403380123584000846f0066086c10e8d3b1a9e03f42fc4033806a184c67d92fd0066338201ac03100a600d46b98465007a353c21d800d00123584000846f002e33240218053200624ac06a85f91a7500d600680010012358400b8cc9008618e431b8635033e33ec07d815925fa0ba46708d29020a02249d9830c806700c400680171992010c31c8637020a02243eb880d00e500c62a380010012358400b8cc90a9615346b784d11ac900360048d61000200cc65780351a2600c4637800d01ee12a431a892708de020421683f1074d003607b846f02ba02040414001808e003467d803700024a8c6b54047801a33ec0c48ce0801b00046b58c5b001a0174657400d801a063c670400d801235840008d6b08e2005c6648c5b001a151c4c3861f1ade153c6b2921325da42e43748331058e4e02006c017199200246b092fd195e04040198d67008618e431b88d9101a20443eb800d1aca484c97686e9008e01446379381010e30046484051801235840008d6b25fa32bc01984711ace005c664804300a6316c2f982c70422324406e9002808f00246b080171992359c0008d6b25fa32bc0068d6525da125c20288d9101a1fcc409881f0c7218cc03184631ae617c48a98d3b1a2607741fd825f103a31ba006c6370c6a1152000c04719f6359c02d8caf002e3324000810500bd00066b3804719f6016c657815908c200246b080171992010c029800d192203b402b807300ca2044405800110f24bf40268ce11aca02244da921318de084409492e900a202ac69d4057802e33242a580571add01960ac80091ac2005c66480430c7218dc039880d10221f5c43c803500620134689809b18dd00366b3804719f6016c657815908c200246b080171992021403280350062344c63780f3011601cc408800d013746442338d648117011c67d803118de005c664854b24ce18946b7406581ba00246b080171992010c02986390c6e1f5c032880d097213040978d650a8e42e2042c05b195e022c02fd2fd19c1016e0048d61002e332402180330202016c6b7805f0a8e153402b8d651922119c85c85af1efa037425c8065010e022c6378ce125f6207430883710bd6004a032c6390c6e1fe202fc0171992118446c881511321844029857a80b7005c664810108c2152c30588de808f011c01b40578012358400b8cc90a8e153494b8d64809b18dc31a854d0871011e0cf818918de3384084921d24b2353c326869b0c92011a004c6370c6600240268d6b08ba14f420d404d801218dc3198061195e01342a1841a809b01346b3847500ae33ec0b080fb010608440308caf08be114c04d8d731aca208c20c8f311032353c0718d1280af018401b404d801218dc31989c300c2150c657404787ee34ea004c87110d220a4822800908a2018c22e845b08be114c6b58d671ae635940238d3b009a32bc02b80f101ee3244637877325c60a7414f84b91a524994016851480af18e431a815d12de033a023c00908be35cc22d8d6708ba35ac0238cfb0b4e057401b400980ae32bc00480611ad5015e434804d9016005c92f8cc88013011c67d8009006f)) (q (ReplayFast.packedGroup 6 0xf5c16b802d016a3edc3a3877b01aa45843898f87161243cc3308855166209d41b940d58f9e2f44a2184d4816b1f3c02983d70da623fc47d8901034e3cac3f1871306ee02c45b9402d87ae1b4c016809991fe069c356851c805b006c36b8679053a1c7c3d787cf0002097c17583d705ae51cc2e7809922c24fa41038f8704de082c87986610ba217840ba848f0b6d006e3e7800100a616441eb86d30df2234446788cd11ae22944178f17106e412c3f1930f1f6e51cc461873f0ef6173c0fd802d0166006c8b086790c96074487980b1169900b63b687cf013200b4059c1db14cd02663e78960805b1ebc02b8b73165e098c0164057823e015a00ec00100a6007414e87af0e3e097c17583d705ae0dbc1cc83e31d79014e11e83d70c661b4c37c879700a64fec46788cd118e3c5c41b9473098a3b02029c23d07ae18cc36986f90f2e014c47f94730976130c46388391135014e11e883b16ce12f4760401d803a0a7438f87af0fa6097c175800107ae0b5c37c8b770f460c04054805317b21dec7da88ff10660264987878f0b162cfc30a835681531c7c3d787d3047a0f5c16b86f90f2e160404c88ff28e602d40e29027075604c204cc833115a4c3c36b93e5167d007638f87af0fa600042c8801d0bda2b2a00ec29d0e3e097c17580010b220f5c16b86d30df2014c00e86790a1a20c441e88d10e7e1dec4528b4f2772192a00ed1610039014e12f81fb1f0e02dc8798661048d00761eb8a6721321e8c1808fb511fe20cc9878b63014a4f72000c05301aa0004190801d01c60f5c04c86d7292219e45f680a918aa0e7c7f040a9a2c243fc0fd83d31859026606a805300020c8400e80e3119e20bc384401d80020c84029801d07ae02a451d401d81aa1c7c1d987af0fa6000416b86f9003a1cfc3bc877b237603848f985632392102447884f309fa06ac0a582250b9e20cc24c8761139a201a00ec3b305ae1b4c37c86211f6a42f447f890101b220cc45687e3047e3ecc1fc83fd0942061c0a5836301320992000c05301b602a400e80d50f5e1c7c02983b10fa6180c00082d704be0bac6ea92b31bda02cc59385cb163902ce37c8797230e1c944168833106a023478b886311ae43e424086d701663eca00ec3b1003a235c3f180df033e120206fc8cf0fbe036c06a80530da6038c9de91c305da2de200ec0a301b6035402983b105ae1be436b8fb30cf213cc00e80df07a20f5c53282ed1e52465c58b40e3971e0bb459340df8df20ff4432885f10ba1f7c78b8fb50e7e46ec5e08c55230a0bbc25b401d81461c7c02982d704be06ac0fa81a3003a0424786812281b7035437c825d1589035616b86f90f9e03541ea8241073244ec0b483fc81ab1f3c02982d704be1c7c1d88169037a39d417580a985da2992029c053158a02a41ca82d70da61be405e80d50616036c07091f30816118c10f80df23923f8c2b186830296228c426836281bf19e43b883d114ca0d942c2826c81b71d8c54a40d98e7e0b5c37c8fb511fe240441987e3273503563d28662815308f451d8053158a014c12f83cd079e1dc42dc8081155d014e02987cf02d20e540098a870b5a176c55791d3147602a415a8a6481531f3c00987af00a2170c511800b14ed014e0298a23078a0f0c37787cf02d2004c5288a6513de16b451d8333155d014e3e783950df2004c029857914c9014e3e7816900260b5c1ca879d07821db408d80d5016212041ff83d114760d7414291070e36014c29287ab015103561808a510eda046c3e78013037a1be438f886310ba22b478b9469291e29dc55186ed077214b40c1817b0f9e097c1758169023a12c470840d383b2416441990fd030219e48bb8a2c819f0eac16b83fe819b1f3c0b440c787aa1be489d87b323a20ff41fc88cd0906061c0a587270e5219fc11540c587aa290a061c01f0aa2167205dc2f9132e06fc10682db069502e63e785bf002502d655a855715a500e625f80388167036426184631e3d02be24486f101664e12055c75b060604542e640a7802616fc2e28a9a814b1e3c2bf40a18b86189a04dc0571561022e24a802e81131cb43988236810f06f4020408582ba0102040c01f023500560af801480f347642f5848f0f421ba48ff90c7200a132428284b32636024408b84230526179c1988253224901ce39d899080a70c0ca1c4029a02a0f8a006c1bd0f9206f43e790b3269e00540dc9361001a16cc039808101f606f431586250fa202ec01483a709ca109402984491e6a112a029c1d703e201e402984df018e0fcc54740798ede02ec1808049221a0d5c15b82090fde141c063807914e213c42a2402980e606e49b0800d0b660204272934f002a06e49b0800d0b6601cc0408087037a03b407d862b0c4a1f4404280bb084e05f404493d127b6167401488f3088e0f7c1aa89f50fde141c06383f309362ff2014c02923d2066422440898efe35ec17280890a5e1e642e6408991e6111c9819115009217341f1875b06a9021e0de86250fa218ac35d84e5204e2e9c2ce875b27b60d5c3368d7a810b02ec27480850e26112c79a84e4810b483c272408181f602040be876f0dd20b949f992a90bed02060de80fb26c2189425b80bb085101ce0dc80fb01da4d8400685b3002a4d3c03981bd26c24bfc315897501020c043d180850112465c8c280c3010e) (ReplayFast.packedGroup 6 0x8dc03b828f2681015e00587a100b100261b282f90672057400484dd00ae048c8be806e80af0d9417c833902ba017435c86e500d6163202ac46b1f55014e8fc83d70ef206da028c00b079d012e00582bc808b00342c194a0807f1f4c005c00b00ad00b638b8250803b0bf4162400b8f86007400587cf00261db4a2181ac803b002c3e78169037a004c016801d0eda1f34a21851b00963a3c74c839b075a00fc75285db12c2296c523852f008a0e14890403f8f9e0074009879d0c0214bc0b885c31489002e3e78169037a00b400e800b038200fc244933f1a7e0df4022860112c23a72022c76d0771002e3e687cf002600b400e800b078a011452d8a6914361bec27c80b122ea3eca022c00b078a1f3c009802d003a01145688a8d14521bec27c83e71f65011600583c5008a1f3c00985bf00a22872022c7cf002600b400e8a89144a1c142ed82f31fe629e447d84891e564f1c69f400b8f9e004c1e38071001600fe3e780a1002500b600e87cf0f3a0f44022802d0f86005c02a876d007e004c1e3832d00a60f54165800b0b862962029c7cf00262b4400581ac805b0f44029802c808b0f4430c804480ab00b400e87cf0c1d011600e80451e7a1f3c3e6851b037a015402584f480ab1db43ce836a808b1f3c0de876d00d207e2016c7cd0f9e01143e1801d005a512c049851b037a017c02a87cf010d017e3e781bd008a0074016944b0f86024c28d83d10f3a14bc02a830f0ad61e0c1a1405587a21e3c1874045805a17841e8838b086201d2016c79d003a0f443b687cf0f8600b400b803f002601141ea8a5b0bb616743ad852f06964cac52f81fb076e299a022c7cf00261db43ce83d10f8600b400e8017007e2a742ce8a8d0eb614bc1a5932b155607ec56685d70aea0abc380403f8d8e1aec24a8493286a177c0958537046900b61e888eb005a166c291402d8eda0f44475838107720e0c3e1801d0f3a148c19b87cd06960ad4105871d0f5608da00dd1b9003500a60ab84da803b3cd424787cf0f3a1f0c01f884b0f9a00742d0859d00aa14dc017864d013a025c016889f0e36064c7a48609203611a44c68029036100b63e78169037a0f8c00b937718520bac2588e76803b00b4247805f0b461d6c01f801d0f861f3c0de8f35002e006c02287ab00c10116247871b032100b6247805f0b4614dc3e187cf007e06f403283e300c6123c02f85a30eb61f0c3e781bd1e6a1e74022802c80cb142c8be91b9024d018e38d87ab0321017e3e18f350f9e017c01f801d0f861f3c0b481bd1e6a123c3ce801b005a0f1c3d5889f07c6018c27084d700ce3d349038065013e2d32033c7cf037a1db43ce86311659018e11b827b071e2cb2030c7cf0f3a011201fc7cf037a1f0c79a803f0f9e1e741e082fb008b0294020403f803a1f3c018c0130b7e292200ec7cd0f860074568801d0f9e06f4185848f007e0b2c0188045243a00b42ce83c70a6e227c3268062806300c4022c7cf003a00fc165876d037a0c2c247879d005a0f1c44f81d500c100c600e803f05961db43e781bd0616123c3ce80550b2e00b43d583c7113e0f8c01882e5013a02442938b2d1e9a04947b7807d063100fe01f80450b2e148a022c03f008a156c29140538aee148a022c3c30f9e06f43b6830b0f3a0ad417581d509622c2a01fc01d06de24bc3e78169037a123c2d0830b243a019c70e401d8f861f3c00e800b0c46170c0094017821a005a00ec01d0f9e06f43e1830b078e00b63b687cf0f3a3cd428e80410886281428180be803b1db4040819d0f9e1db40b481bd06161e741b5802d003a1c7c17583ad061613c473a8539161500b6185876d0f3a0dac08d811f0e3e1f3c1758169037a15dc1a5920b003a2a4c278808f0f1e00fa00ec71f0f9e0bac08e8e110b7e2b6a00dc0c514ad000636987af0e3e0f5c00d83950002180c3e980cd23e2181c8e940018036000400e804500da00041ca802d0ef6014c2c887cf17ca309479a8057817205ea022c00100360e5400e80450f9e1eac02b8863019a120202bc053047a0f5c36986f90f2e20cc456942d034e461c7d9847d0e26028c2799430808b000400d8395003a015c016c3d70df23ed405b88ff008a20cc134802c80af1dec000871f0f5e1f4c029825f07ae015c5ec8a730e2614142428b0911fe51cc2e791fd20924acc9c7406d8e3e1ebc3e9839500a608f42c882d70da609ac5048bef005a426479a8c41018e02ca016c05307ae0b5c36986f91f6a20f426c88ed11fe1a0433f814b106622b48c384731f65007638f87af00021644029801b06420e543cb86f905ae18cc00e8863090223fc1eb8fb70ef603343e9802d03b600041eb87970df20b5c319801b072a007447f8fb70ef6218c24080cd1552015e3d7871f0fa6014c2f680a8805b2ddc53385ed1701007611e88330d56461a00dc01d0002006c36b867f0d021be47d98053047a16441eb8797005a015c47f8833107650b44618ec101ba023403681d304022094928406d847a0ec43654057847a0f5c16b86f91f6e51cc3a3806d016500b6000801b0dae19fc33c86f91f660f5c369802d21fe026438f87af0f9e1db411e83d705ae1be47db94730e8e015c05a806d80da0c841cc913b0196459c24040b58f9e510c4b1402d853a1c7c00d86d70cf21be47d9876d0002014c12f82eb047a))) (q (q (ReplayFast.packedGroup 6 0x441c1c9807107a2019c8ef807b0ef65064031890106ba1f8c05b808907f1018e02591df011a3d3405b808900e2012c3d0806d00f61deca0c88ff115a018c3a784db01762c2a031d4551e7e01147fc8062811b01b40388707009601bc032876b0f421e5c042808306ae221c0fd807b0ef614a4a0c88ff11fa240441d88ad111a1f8c046831b137a02dc044948907f20a8c15281af06be1a7c353824526d24fec46e84630fd60bdc80187fb10224af495d812d0aa50236038806d0096221c03d877b283223fc456858b02ca4ec41ec804500c6525405b40678602093c021839307a2441c038804d077e0e540668013009601b40d5800d02a6221c03d877b283224043f19489016d010e02683bf06020df4033800d00862352033c04d077e012c180921d06fa01bc032811d019a004c3d0806d011a0f5c03885190aa20204033806903b6409c3b7807b1e2201040fd867b1f8622dc45a804511560cd48078062811b385c00a8b2d05062762026c0cd0026012c180824f00de0bb4867839107a205cc0108065011a446c08e80b7002a018404486f123b2389c05d80cb027201341ab8f7f018903362df806e81971c7c76e40c78e3e4d42047c71f011d031638f8fa680cf428403340c38e3e4cba044c71f011102fe196806681771c7c884403f8e3e00fa05cc7c700cd02de3e88066816b1c7c17540b38e3e3c32057d1c300e1009e01380ae804b094c01240b1876a3f8a010c3bf004102ae3b880ba805b1e7c016403d815600f2021c15f008501ce07e8072815b0ed48dd4037847a00da012c0252869019e0338a9880f301e407540678b96019a036c05b00d9027e04f805e8143173c06140078dd21dbc8ab8f4104e212b40458421000e0f9203ac5ad0025011653f8045002616f403a404580ea0ed43e88a890d9e01143e48a8d28b602841eb8a310a32076c53f80530ec647e42e780c3039502863e887c9151a01d41da8a8900a602b2022c0450f922a32022ca5b00ea0f540508a830162291c2f28045150102c63e88a8900ea0ed413180ad95021dec0a08a7e814316e403a4053808a163c0254045809614bc005826323b2014c05085cf110e07c43e88f4d006a011424c84691e6a196450240a1801602b400583b5152206a43b184090165014e00580a101622a443b1805301671f445594053876a1be43678053081102c600580ada3b20182050c00b0096098c2e7852f008a0c043d1888703e2126409b90272636028485340a98356033a053ca350a322a92051c1ab0c5d014603f832500a102860da8198813f172c50e409d8daa0b54381843314cd011e2998411008d00763d0801d071202540f780ae80573cbc47888ef11d220cc42085210056471a04cc60d11f60e8c21f901f1e41025e00a87928057090436e83af04ce0c52002c005007d008e0158023026e0dea010c2fb004102563d0831f054d00561b280148017002c05340938016427a048c00b0375023e00594e2811b002c08c408b80162c7a044c00b26f1021e00585a8810b002c49a4083801624c203fc00b079901ee0058aa880eb002c5454071801628fa037c00b153501b60058ad280d7002c535406980162b2a033c00b159d01960058a5480c7002c53d405f8016289a020c00b158900d600583ca802b002c01a83cb0f421e0c00a811f0591005601a87a10f061e3c02084eb0706166c2cb801500b6017c00a862f00c2145c288851280c3002c2e3405f8016004c3e9810b04a9016e00587c9014d0106883800b006a0e540208a33147e1d8c02d805f0e3e1f442de85b480bf002c5208a3f0fa628f444393b1009e1e243678a3507a211ea02dc00b00820e9202cc5bd00250106005836f006a0d7402080130f921f44a53888707ae4ec402c892f213e450c0ca8a4680b3002c1eb8707072a02b416a94cb26f1013e23f9009012a0e4c2498495061200ba020c783023e00d43c18041009e0164475857702350166005860307ba1f4a027c6030f1e1e341ae87c70c0223ac472804f00b22a745558a8d159a15d418b40598c060e540ed8169030901060058603006a010419583ce8083002c1e487d2806b00543d0878300820b9401a86050ce101063c187a10c0a005405f40358016010411880350f061e3c22788c106d2172406087d3002a18bc2dd817f140901063c18301023601047f885370a6a0d14227802f04b2073a020c30102363ca41c6853504b100d600587830f8e1f4401a878f0082004c58f81bd0f1e09f2020c11f010d00d600580590e761f1c3d087830f1e1e341b3851301ee03c428780410772016c297811f06820cfc58f908305823e7400b865713a600d2020c0590a2603ec3e887c70f1e010202cc7830fa21f1c3c7846900b61e3c03d807f0386010202bc2f921ee4b542b98f9280130d1c96a90f6800b0d9400281e3001243dc1df82770512015c0b881bd00be1f1c37283e900b1017e0b883650ee246e414280290f26022402a934080b30f8c19680550cee05e202ac40f0a6e022a004c005065e1f1c0f486e50ee2002417180550d8a01ec1738f4b052e16cc020405585f20d948be8357000a0cbc0f181e90dca1dc417185ef01061ae4362879300aa01ac26e928a801305640424005801600241b287710f261cb434c868d0f8e001417c83390dca45f41ab8f812876015c0b882dd050e) (ReplayFast.packedGroup 6 0x2bc02580a10005001e37c80010d9e00141da8007217a002e3b18a48800f19e4001800500020f5c057917700a6294c090867b01021dbc5284003801600fc00180070222296451687190f3e002c9c583e1001a027c19d801c801b000c005801300020014521917b11e222b436782d705b201142fa800c800f002c0098001000a000c521917b11e222b441986cf076a00ec37e82d50cf251a452c8007013e12440ec81d122b22992003c00300020014521917b11e222b437e800b00260b54a348a590d9e0b6402284850e2e00ec33c879f005a08ec0038a65013a0f44a0e800d8b562982005c001000a000c521917b11d23c5c3b283b50016162400c858114ba29b452f85b10ef63efca468a61282e01142e793e3007a4c6c1e880170e363ccc25581171e22034410481b1005d002e00080050006290c8bd88f50fc623a478b88f1115a1b3c1da87c914da002c1eb90f927f652242e784f30145002e00187c914da1be40008005148645ec4748f1711e222b445c87650d9e28b40058a650ede3acc5338779202e02c42e783d10022027c125800d0cf214343338033059a07eca308044801b1dbc0008003012e2984839800c80231be48bd88f50fc623c445687650dae42d433c84f30f2618bc1ae80a8801700040028003148645ec47888ad076a002c04f91dd01a6299a005c003145a1f245368001000a290c8bd88f1115a1b3c12580110cf625ec0054011800628b43e48a6d0df200040028a4322f623a478b88f1115a1b3c533901d07a23edc3bd800c8017092c37c800122f623a478b88f1115a22e482c87650d9e1de480b867b05fe3f0c05886650b9e192c01984f303f60f4421781d1008a0044273400580060014005805b14d9002e0018005001e297c3bd87af00160c2c00083b514ba1d8c2de85b12376505c2f4801314c20f4400b85e30f42006c05580450956088c533400f80a60002005c005001500360298a5e8017000405b8013000616f452e4009a02e52340534005809600040a68005013e4dcc0b98020800b000405b8061002a05b43d18771076a097c16b800502ea002c004874b05c601dc05988030345002e24492f70c4a21bc31680c700f2133c1c38045285200e2002c0150912168430e800480130bec05b806104c60054004833905ae097c24487a302ea05cc1be838300163d7403b8294801707b405a80b300e60ab48c280c28013000405b82d700c2098c00a816d0f460ed496a805d000a0df48dc40058d9e12240278f3f0b420f449ed85cf0cf2102439f883c800700042dc8003001e002c00083b5156e0f540048a91153e1d8c3bd9417016d000e00780130016000400185ab156d000e007800b0006027c000800d00a60012007c00b0006027c000879f0f92004c00780b9073a28dc1f0938b0e32021c00ec335051a00942fd848b090e104402385df0a56008a007c7c900e900360098001076a0f542d58a4d0eca0bd404c869d0ef2026a005c001029a02dc0058001075205b2005c06106de212c001809f06c2476400587a102da0f5400682f9003a4c940148095057e239c013400d8002172c524400b8002002c3e4800f003e45ec4748521001a059c1ba83d502d900369d891df2646003200fc0b70015003e000814d0002172c1b680010eca216447a80ad016d0036000917b11de1b3c17a8765001a00043ca8acd1556092454e400d87aa17940588aa48007000c000800d0026003c02985bd1539003e0018001001a004c2de8001153a2a3c1ea85d90405000e00f800f00020034009802b146602e40fe938b0aaa1e7c17c93dd06ca0f849c5835b0cf20d4c0018a9703f607dc547402b873a02e200fc001001a0162007c00d0062000400680130dba3cbc01582f503b223c447788e9115a14848e3917107a202e416b82d9008a4baca0e8299003e28dc5578eb3001d007e00082411e5e0b84474400fa7ce0002006c001016e02f40b640098002014c0b6400180020dbc02587a1010a020c036808b07aa00240328035002a003c8be806f12a2047403d8e351c5e14bc09a834d026600340da878109a6390471e81b3035e0b42007c00106de022c004806500da0f54025806f12a201ec443800a801301b400083d506de016c02587a104c60d9417c800f0e8a0294004805727ba0d5c0b18068801f01b4025826300f6000417c877b0f4205c41b2801f07aa0dbc03f932500aa02fc7db88ff117200a40b5800f06ae4e840fd82bf00d24bd47e18040801f01b400083d50096098c03d877b06de01fc3d0801f02e24c9402a80bf1f6e23fc82c806f06ca45f400780c913f64f7402081d10cf21d9ca2940298ee246e4246917d093a0a24596401f80020dbc02587a100b60f8c00f877104c605c430c91b9052a45e4014807f00fa4f742b7848d04ee083c3368055051608da00fc05b00020dbc1f1807100da0f540458065006a0bd429d80d70ef6173c03d84fb1c6a0474037400180d6002c05b804300960004176801f00a10006021804b009a02440b9805f0da60c043d0806d00e200043b782cf107e030403d853504b61dec024941911fe20cc41d8036809b010c02f86d305ae0c0402587a100da113c883839500e202d41eb8001002a0b3c9d8807b01261dec8e9883d035619e40318b0b00ba4f72021c04b060201b412780cd002601341ca83bf0086)) (q (ReplayFast.packedGroup 2 0x23a44568f1726d200340044007800600041da8007001e0f5c00887650bd21dec3bc8053014d004600783d7000e000c0008005076a28ac28c81db0bd21d7c04085b91499003e003800500020ed4204800b8eca002a003c005001e004400980070ef6292a009c001076a1d94a0b877b0b962a3a008c3d7001b) (ReplayFast.packedGroup 1 0x8003016e0532001c05b0006023c54e4003800a000c00580008007000c0008053000e1b3c1da91bb11e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29425 : (runProg 6 (evenMask 217) (s29425,get4 s29425 0) p29425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),Z4690,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u1 Z1663 1),(R Z5761 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u79 79),Z7056,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u68 Z173 68),Z3689,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z5003 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u53 Z1879 53),Z6030,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2679,Z7434,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5177,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2053,Z6318,Z2053,Z2053⟩,⟨(R u53 Z2818 53),Z7760,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4393,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1479,Z5557,Z1479,Z1479⟩,⟨(R u124 Z2274 124),Z6610,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4914 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,Z5795,Z1744,Z1744⟩,⟨(R u128 Z2488 128),Z7083,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z225,Z3754,Z225,Z225⟩,⟨Z1146,(R (R Z5022 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u46 Z1939 46),Z6102,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2726 53),Z7468,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4095 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,Z5281,Z1320,Z1320⟩,⟨Z2080,Z6390,Z2080,Z2080⟩,Z2871⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4513 u106 106),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u14 Z1506 14),Z5662,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2345 u110 110),Z6736,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4936 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z5830,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7135,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨Z1176,(R (R Z5041 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1984,Z6178,Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z7645,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4142,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1369 91),(R Z5375 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2151,Z6458,Z2151,Z2151⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4585 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1533,Z5696,Z1533,Z1533⟩,⟨(R u46 Z2362 46),Z6781,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3616,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z4971 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u4 Z1836 4),Z5962,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7304,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3854,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,Z5076,Z1212,Z1212⟩,⟨Z2020,Z6253,Z2020,Z2020⟩,⟨(R u117 Z2780 117),Z7692,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4252,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),Z5407,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2226,Z6537,Z2226,Z2226⟩,(R u57 Z2951 57)⟩,⟨⟨Z890,Z4646,Z890,Z890⟩,⟨(R u91 Z1597 91),Z5731,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z6845,Z2415,Z2415⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),Z4703,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1694 65),(R Z5767 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2458 46),Z7065,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3696,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R (R Z5008 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u117 Z1905 117),Z6046,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2693,Z7442,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4066 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5188,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,Z6338,Z2061,Z2061⟩,⟨(R u53 Z2822 53),Z7824,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4406,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1490,Z5568,Z1490,Z1490⟩,⟨(R u124 Z2285 124),Z6634,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z4920 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z5801,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,Z7109,Z2498,Z2498⟩⟩,⟨⟨(R u14 Z242 14),Z3775,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1154,(R (R Z5027 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1963,Z6118,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z7480,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4102 u15 15) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,Z5302,Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6409,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4538,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u14 Z1510 14),(R Z5670 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2350 46),Z6742,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨Z2581,Z7196,Z2581,Z2581⟩⟩,⟨⟨Z304,Z3806,Z304,Z304⟩,⟨Z1180,(R (R Z5047 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1998,Z6193,Z1998,Z1998⟩,⟨(R u117 Z2752 117),Z7650,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4154,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1375 91),(R Z5381 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2194,Z6474,Z2194,Z2194⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),(R Z5709 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6785,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3632,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R (R Z4975 u15 15) u79 79),Z1099,Z1099⟩,⟨(R u68 Z1851 68),Z5978,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z7399,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),Z5113,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2025,Z6266,Z2025,Z2025⟩,⟨(R u117 Z2785 117),Z7712,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4274 u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5417,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2236 u123 123),Z6546,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u57 Z2955 57)⟩,⟨⟨Z901,Z4653,Z901,Z901⟩,⟨(R u32 Z1609 32),Z5737,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2428,Z6936,Z2428,Z2428⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨Z1706,(R Z5777 u106 106),Z1706,Z1706⟩,⟨(R u46 Z2465 46),Z7070,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3725,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1123,Z1123⟩,⟨(R u117 Z1913 117),Z6061,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2703 124),Z7448,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,Z5233,Z1302,Z1302⟩,⟨Z2067,Z6358,Z2067,Z2067⟩,(R u117 Z2843 117)⟩,⟨⟨(R u14 Z660 14),(R Z4474 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1498,Z5576,Z1498,Z1498⟩,⟨(R u46 Z2299 46),Z6666,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4926 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1777,Z5817,Z1777,Z1777⟩,⟨Z2507,Z7119,Z2507,Z2507⟩⟩,⟨⟨Z257,Z3783,Z257,Z257⟩,⟨Z1161,(R (R Z5031 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨(R u117 Z2739 117),Z7568,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4113 u15 15) u79 79),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1334,Z5331,Z1334,Z1334⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z2896 128)⟩,⟨⟨(R u14 Z773 14),(R Z4558 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5676,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u46 Z2354 46),Z6764,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R Z4946 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨Z2600,Z7250,Z2600,Z2600⟩⟩,⟨⟨Z330,Z3828,Z330,Z330⟩,⟨Z1186,(R (R Z5053 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2008,Z6214,Z2008,Z2008⟩,⟨(R u53 Z2756 53),Z7661,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4170,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),Z5389,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2210,Z6494,Z2210,Z2210⟩,(R u121 Z2934 121)⟩,⟨⟨Z864,Z4602,Z864,Z864⟩,⟨Z1553,Z5718,Z1553,Z1553⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3639,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1103,Z1103⟩,⟨(R u68 Z1859 68),Z5990,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,Z7417,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1234 u96 96),(R Z5149 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨(R u117 Z2789 117),Z7736,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4294,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1450,Z5534,Z1450,Z1450⟩,⟨(R Z2241 u123 123),Z6560,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z911,Z4659,Z911,Z911⟩,⟨(R u32 Z1617 32),Z5749,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2438,Z6975,Z2438,Z2438⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4905 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,(R Z5785 u106 106),Z1735,Z1735⟩,⟨(R Z2479 u64 64),Z7076,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨(R u124 Z2710 124),Z7455,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z436,(R (R Z4090 u15 15) u79 79),Z436,Z436⟩,⟨Z1313,Z5261,Z1313,Z1313⟩,⟨Z2072,Z6370,Z2072,Z2072⟩,(R u117 Z2847 117)⟩,⟨⟨(R u14 Z664 14),Z4494,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 Z1502 32),Z5655,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3538,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4930 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,Z5822,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7130,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R (R Z5036 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u117 Z2743 117),Z7638,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4118 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1338,Z5352,Z1338,Z1338⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2904⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4570 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1518,Z5687,Z1518,Z1518⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6776,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5862,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2608,Z7295,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3833,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),Z5065,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2012,Z6238,Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z7676,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5398,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2219,Z6510,Z2219,Z2219⟩,(R u121 Z2943 121)⟩,⟨⟨Z882,Z4623,Z882,Z882⟩,⟨Z1568,Z5723,Z1568,Z1568⟩,⟨Z2407,Z6823,Z2407,Z2407⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4998 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z6006,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z7428,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5161,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨(R u53 Z2808 53),Z7749,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4312,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,(R Z5545 u106 106),Z1472,Z1472⟩,⟨(R Z2266 u60 60),Z6578,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u57 Z3010 57)⟩,⟨⟨Z916,Z4674,Z916,Z916⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5756 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2448,Z7042,Z2448,Z2448⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),Z4692,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u1 Z1668 1),(R Z5762 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z7058,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z174 68),Z3690,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,(R (R Z5004 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2690 u60 60),Z7435,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4050 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5182,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2056,Z6322,Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z7766,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z653 14),Z4394,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1481,Z5559,Z1481,Z1481⟩,⟨Z2275,Z6618,Z2275,Z2275⟩,(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4915 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,Z5796,Z1750,Z1750⟩,⟨Z2489,Z7085,Z2489,Z2489⟩⟩,⟨⟨Z228,Z3756,Z228,Z228⟩,⟨Z1150,(R (R Z5023 u15 15) u79 79),Z1150,Z1150⟩,⟨(R u46 Z1942 46),Z6106,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2728 53),Z7474,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4096 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨Z2081,Z6394,Z2081,Z2081⟩,Z2878⟩,⟨⟨(R u14 Z669 14),Z4518,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1507,(R Z5663 u106 106),Z1507,Z1507⟩,⟨(R Z2346 u110 110),Z6738,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4938 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1803,Z5831,Z1803,Z1803⟩,⟨Z2560,Z7182,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨Z1177,(R (R Z5042 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1986,Z6182,Z1986,Z1986⟩,⟨(R u117 Z2749 117),Z7646,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4146,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1370 91),(R Z5376 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2154 46),Z6462,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4586 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1535,Z5701,Z1535,Z1535⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6782,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3617,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R Z4972 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u4 Z1837 4),Z5966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z7305,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1218,Z5084,Z1218,Z1218⟩,⟨Z2021,Z6254,Z2021,Z2021⟩,⟨(R u117 Z2782 117),Z7699,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4258,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5410,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2228,Z6538,Z2228,Z2228⟩,(R u57 Z2952 57)⟩,⟨⟨Z895,Z4650,Z895,Z895⟩,⟨(R (R Z1603 u79 79) u96 96),Z5732,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2418,Z6886,Z2418,Z2418⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),Z4704,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),(R Z5770 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z7066,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z186 1),Z3710,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1120,(R (R Z5010 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u117 Z1907 117),Z6050,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2694 124),Z7444,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4074 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,⟨Z2062,Z6342,Z2062,Z2062⟩,⟨(R u117 Z2833 117),Z7834,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4414,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1495,Z5570,Z1495,Z1495⟩,⟨(R u124 Z2287 124),Z6642,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4921 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),Z5802,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2499 128),Z7112,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u14 Z243 14),Z3776,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1157,(R (R Z5028 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1966,Z6122,Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z7502,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,(R (R Z4104 u15 15) u79 79),Z493,Z493⟩,⟨Z1329,Z5306,Z1329,Z1329⟩,⟨(R u57 Z2089 57),Z6410,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2885 u64 64)⟩,⟨⟨Z758,Z4550,Z758,Z758⟩,⟨(R u32 Z1511 32),(R Z5671 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2351 46),Z6745,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4943 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z5842,Z1815,Z1815⟩,⟨Z2582,Z7197,Z2582,Z2582⟩⟩,⟨⟨Z323,Z3823,Z323,Z323⟩,⟨Z1181,(R (R Z5049 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨Z2753,Z7654,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z563 4),Z4158,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1378 91),Z5382,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2196,Z6482,Z2196,Z2196⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z845 65),Z4594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5715 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6787,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R (R Z4977 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,Z7400,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),Z5114,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2026,Z6270,Z2026,Z2026⟩,⟨(R u117 Z2786 117),Z7720,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z606 14),Z4282,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u124 Z1435 124),Z5521,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2238 u123 123),Z6549,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u57 Z2956 57)⟩,⟨⟨Z903,Z4654,Z903,Z903⟩,⟨(R u32 Z1611 32),Z5738,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2429,Z6940,Z2429,Z2429⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z5778 u106 106),Z1712,Z1712⟩,⟨(R u46 Z2467 46),Z7071,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3727,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1124,Z1124⟩,⟨(R u117 Z1914 117),Z6062,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z7450,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5247,Z1305,Z1305⟩,⟨Z2068,Z6361,Z2068,Z2068⟩,(R u117 Z2844 117)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4478,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨Z2321,Z6678,Z2321,Z2321⟩,(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,Z5818,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3784,Z264,Z264⟩,⟨Z1162,(R (R Z5032 u15 15) u79 79),Z1162,Z1162⟩,⟨(R Z1974 u110 110),Z6138,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2740 117),Z7633,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,(R (R Z4114 u15 15) u79 79),Z523,Z523⟩,⟨Z1335,Z5333,Z1335,Z1335⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4562 u106 106),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1515 32),Z5680,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6767,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3593,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R Z4947 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5852,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z7252,Z2601,Z2601⟩⟩,⟨⟨(R Z332 u79 79),Z3829,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1190 32),(R (R Z5056 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,Z6222,Z2009,Z2009⟩,⟨(R u53 Z2757 53),Z7665,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4174,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5390,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2215,Z6498,Z2215,Z2215⟩,(R u121 Z2939 121)⟩,⟨⟨Z871,Z4613,Z871,Z871⟩,⟨(R u32 Z1555 32),Z5719,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2403,Z6796,Z2403,Z2403⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,(R (R Z4993 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u68 Z1860 68),Z5994,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2660 u123 123),Z7423,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R Z5150 u106 106),Z1235,Z1235⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨Z2805,Z7738,Z2805,Z2805⟩⟩,⟨⟨Z644,Z4298,Z644,Z644⟩,⟨Z1469,Z5535,Z1469,Z1469⟩,⟨Z2242,Z6561,Z2242,Z2242⟩,(R u121 Z2977 121)⟩,⟨⟨Z913,Z4670,Z913,Z913⟩,⟨(R u32 Z1618 32),(R Z5753 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2439,Z6976,Z2439,Z2439⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4907 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,(R Z5788 u106 106),Z1736,Z1736⟩,⟨Z2485,Z7077,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1128,Z1128⟩,⟨Z1931,Z6082,Z1931,Z1931⟩,⟨Z2715,Z7456,Z2715,Z2715⟩⟩,⟨⟨Z440,(R (R Z4092 u15 15) u79 79),Z440,Z440⟩,⟨Z1314,Z5267,Z1314,Z1314⟩,⟨Z2077,Z6374,Z2077,Z2077⟩,(R u117 Z2848 117)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4498,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5656,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2339,Z6719,Z2339,Z2339⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4931 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1790,Z5823,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7131,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨Z1166,(R (R Z5037 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1979,Z6158,Z1979,Z1979⟩,⟨(R u117 Z2744 117),Z7641,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,(R (R Z4120 u15 15) u79 79),Z546,Z546⟩,⟨Z1339,Z5356,Z1339,Z1339⟩,⟨(R u46 Z2141 46),Z6453,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u128 Z2905 128)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4573 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),Z5689,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2359 46),Z6777,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3613,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4968 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5914,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2609,Z7297,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3835,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,Z5066,Z1205,Z1205⟩,⟨Z2013,Z6242,Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z7679,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4213 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5399,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2220,Z6522,Z2220,Z2220⟩,(R u121 Z2944 121)⟩,⟨⟨Z885,Z4626,Z885,Z885⟩,⟨(R u91 Z1590 91),Z5724,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,Z6826,Z2409,Z2409⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3649,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,(R (R Z5000 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1865,Z6010,Z1865,Z1865⟩,⟨Z2667,Z7429,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z5165,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,Z6309,Z2044,Z2044⟩,⟨(R u53 Z2809 53),Z7751,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4374,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1474,(R Z5547 u106 106),Z1474,Z1474⟩,⟨(R Z2267 u60 60),Z6594,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u57 Z3011 57)⟩,⟨⟨Z917,Z4676,Z917,Z917⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5757 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2449 u79 79),Z7047,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),Z4694,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1689 65),(R Z5764 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2455 46),Z7059,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z175,Z3691,Z175,Z175⟩,⟨Z1117,(R (R Z5005 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u117 Z1900 117),Z6038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2691 u60 60),Z7438,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4054 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5183,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨(R u53 Z2820 53),Z7782,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z654 14),Z4395,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1485,Z5566,Z1485,Z1485⟩,⟨(R u124 Z2276 124),Z6622,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4917 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z5797,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2490 128),Z7107,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u14 Z230 14),Z3757,(R u14 Z230 14),(R u14 Z230 14)⟩,⟨Z1151,(R (R Z5024 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1954,Z6110,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z7476,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4098 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,Z5297,Z1325,Z1325⟩,⟨Z2082,Z6402,Z2082,Z2082⟩,(R Z2880 u64 64)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4520,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u14 Z1508 14),(R Z5664 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2347,Z6739,Z2347,Z2347⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3581,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4940 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨Z2575,Z7191,Z2575,Z2575⟩⟩,⟨⟨(R Z302 u15 15),Z3801,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1178,(R (R Z5045 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1992,Z6186,Z1992,Z1992⟩,⟨(R u117 Z2750 117),Z7647,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4149 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1372 91),(R Z5378 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2160,Z6466,Z2160,Z2160⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z814 1),(R Z4587 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z5704,Z1544,Z1544⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6783,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3619,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R (R Z4973 u15 15) u79 79),Z1097,Z1097⟩,⟨(R u4 Z1838 4),Z5970,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z7333,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,Z5086,Z1221,Z1221⟩,⟨Z2022,Z6258,Z2022,Z2022⟩,⟨(R u117 Z2783 117),Z7703,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z595,Z4266,Z595,Z595⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5411,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2230,Z6541,Z2230,Z2230⟩,(R u57 Z2953 57)⟩,⟨⟨Z897,Z4651,Z897,Z897⟩,⟨(R u32 Z1607 32),Z5733,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2423 u15 15),Z6910,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),Z4707,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),(R Z5772 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z7068,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z188 1),Z3719,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1121,(R (R Z5011 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z6054,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2697 124),Z7445,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4078 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨Z2064,Z6350,Z2064,Z2064⟩,(R u117 Z2835 117)⟩,⟨⟨(R u14 Z658 14),Z4418,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1496,Z5571,Z1496,Z1496⟩,⟨(R Z2290 u106 106),Z6654,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4923 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),Z5805,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 Z2500 128),Z7115,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u14 Z248 14),Z3778,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1158,(R (R Z5029 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1971 u110 110),Z6126,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2737 117),Z7504,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4106 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1330,Z5309,Z1330,Z1330⟩,⟨(R u57 Z2095 57),Z6414,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z2890 128)⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z4553 u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5673,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6746,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4944 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,Z5843,Z1816,Z1816⟩,⟨Z2585,Z7228,Z2585,Z2585⟩⟩,⟨⟨(R Z328 u79 79),Z3826,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R (R Z5050 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2004,Z6206,Z2004,Z2004⟩,⟨(R u53 Z2754 53),Z7657,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4162,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1379 91),Z5383,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z849 65),Z4599,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5716 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6790,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3635,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R (R Z4978 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5986,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,Z7401,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1232 u96 96),Z5131,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2027,Z6274,Z2027,Z2027⟩,⟨(R u117 Z2787 117),Z7733,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z607 14),Z4286,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u124 Z1436 124),Z5525,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2239 u123 123),Z6550,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z905,Z4655,Z905,Z905⟩,⟨(R u32 Z1612 32),Z5741,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2432,Z6972,Z2432,Z2432⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,(R Z5782 u106 106),Z1729,Z1729⟩,⟨(R u46 Z2469 46),Z7072,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3729,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1125,Z1125⟩,⟨(R u117 Z1917 117),Z6070,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2706 124),Z7451,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4086 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,Z5251,Z1310,Z1310⟩,⟨Z2070,Z6362,Z2070,Z2070⟩,(R u117 Z2845 117)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4486,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1500,Z5586,Z1500,Z1500⟩,⟨Z2332,Z6682,Z2332,Z2332⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4928 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,Z5819,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7128,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨Z1163,(R (R Z5034 u15 15) u79 79),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2741 117),Z7634,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4115 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1336,Z5338,Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z6438,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z2902 128)⟩,⟨⟨(R u32 Z777 32),(R Z4565 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5685,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 Z2356 46),Z6769,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3594,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),(R (R Z4950 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5855,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z7254,Z2602,Z2602⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u32 Z1191 32),(R Z5063 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,Z6226,Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z7667,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5396,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2216,Z6502,Z2216,Z2216⟩,(R u121 Z2940 121)⟩,⟨⟨Z873,Z4618,Z873,Z873⟩,⟨(R u32 Z1557 32),Z5720,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2404,Z6819,Z2404,Z2404⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z4995 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u68 Z1862 68),Z5998,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2661 u123 123),Z7424,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5155 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨Z2806,Z7739,Z2806,Z2806⟩⟩,⟨⟨Z645,Z4306,Z645,Z645⟩,⟨Z1470,Z5538,Z1470,Z1470⟩,⟨Z2243,Z6562,Z2243,Z2243⟩,(R u121 Z2979 121)⟩,⟨⟨Z914,Z4671,Z914,Z914⟩,⟨(R u32 Z1620 32),(R Z5754 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2441,Z6986,Z2441,Z2441⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1737,Z5789,Z1737,Z1737⟩,⟨(R u128 Z2486 128),Z7079,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3735,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1129,Z1129⟩,⟨(R u46 Z1935 46),Z6090,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2721 53),Z7458,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4093 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1316,(R Z5271 u106 106),Z1316,Z1316⟩,⟨Z2078,Z6378,Z2078,Z2078⟩,Z2857⟩,⟨⟨(R u14 Z666 14),Z4506,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 Z1504 32),Z5657,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2342 u110 110),Z6732,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4933 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1791,Z5826,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7132,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3795,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1172,(R (R Z5038 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1981,Z6162,Z1981,Z1981⟩,⟨(R u117 Z2745 117),Z7643,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4126,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5366,Z1340,Z1340⟩,⟨(R u46 Z2147 46),Z6454,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z2908⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4574 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1520 14),Z5691,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2360 46),Z6779,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3614,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2610,Z7298,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z341 4),Z3837,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,Z5072,Z1209,Z1209⟩,⟨Z2014,Z6246,Z2014,Z2014⟩,⟨(R u53 Z2762 53),Z7688,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4238,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z5401,Z1394,Z1394⟩,⟨Z2222,Z6526,Z2222,Z2222⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z887,Z4628,Z887,Z887⟩,⟨(R u91 Z1592 91),Z5725,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2412,Z6833,Z2412,Z2412⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3651,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R (R Z5001 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨Z2670,Z7431,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z5170,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,Z6310,Z2046,Z2046⟩,⟨(R u53 Z2810 53),Z7754,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4382 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1476,(R Z5549 u106 106),Z1476,Z1476⟩,⟨(R Z2268 u60 60),Z6602,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z938 u27 27),Z4678,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5759 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2450 u79 79),Z7048,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z952 91),Z4702,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1692 65),(R Z5766 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2456 46),Z7062,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3694,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R (R Z5006 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u117 Z1903 117),Z6042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2692 u60 60),Z7439,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4058 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z6330,Z2059,Z2059⟩,⟨(R u53 Z2821 53),Z7801,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z655 14),Z4398,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1487,Z5567,Z1487,Z1487⟩,⟨(R u124 Z2278 124),Z6630,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4919 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z5798,Z1761,Z1761⟩,⟨(R u128 Z2497 128),Z7108,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u14 Z237 14),Z3762,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1153,(R (R Z5025 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z7477,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4101 u15 15) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,(R Z2881 u64 64)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4526,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1509,(R Z5665 u106 106),Z1509,Z1509⟩,⟨(R u46 Z2349 46),Z6741,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4941 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,Z5838,Z1813,Z1813⟩,⟨Z2576,Z7193,Z2576,Z2576⟩⟩,⟨⟨(R Z303 u15 15),Z3803,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1179,(R (R Z5046 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1995,Z6190,Z1995,Z1995⟩,⟨(R u117 Z2751 117),Z7649,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4150 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1373 91),(R Z5380 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z840 65),(R Z4588 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5708 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2365 46),Z6784,(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4974 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z5974,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z7356,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,Z5087,Z1224,Z1224⟩,⟨Z2024,Z6262,Z2024,Z2024⟩,⟨(R u117 Z2784 117),Z7706,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,(R Z4273 u106 106),Z599,Z599⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5413,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2233,Z6545,Z2233,Z2233⟩,(R u57 Z2954 57)⟩,⟨⟨Z899,Z4652,Z899,Z899⟩,⟨(R u32 Z1608 32),Z5734,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2425 u15 15),Z6934,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z4714,Z966,Z966⟩,⟨(R u65 Z1703 65),(R Z5773 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z7069,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z202 65),Z3721,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1122,Z1122⟩,⟨(R u117 Z1911 117),Z6058,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2701 124),Z7447,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4080 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z5207,Z1300,Z1300⟩,⟨Z2066,Z6354,Z2066,Z2066⟩,(R u117 Z2836 117)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4473 u106 106),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1497,Z5575,Z1497,Z1497⟩,⟨Z2295,Z6662,Z2295,Z2295⟩,(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z4925 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨(R Z2502 u110 110),Z7118,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z251,Z3780,Z251,Z251⟩,⟨Z1160,(R (R Z5030 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1972 u110 110),Z6129,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2738 117),Z7522,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4108 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1331,Z5329,Z1331,Z1331⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4557 u106 106),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1513 32),Z5675,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2353 46),Z6749,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4945 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,Z5846,Z1817,Z1817⟩,⟨Z2599,Z7232,Z2599,Z2599⟩⟩,⟨⟨(R Z329 u79 79),Z3827,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1184 32),(R (R Z5052 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,Z6210,Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z7658,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4166,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z6493,Z2207,Z2207⟩,(R u121 Z2933 121)⟩,⟨⟨Z859,Z4600,Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),Z5717,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3637,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R (R Z4991 u15 15) u79 79),Z1102,Z1102⟩,⟨(R u68 Z1857 68),Z5989,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z7405,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),Z5137,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2028,Z6282,Z2028,Z2028⟩,⟨(R u117 Z2788 117),Z7735,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z608 14),Z4290,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1447,Z5528,Z1447,Z1447⟩,⟨(R Z2240 u123 123),Z6557,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z908,Z4658,Z908,Z908⟩,⟨(R u32 Z1614 32),Z5745,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2435,Z6973,Z2435,Z2435⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4904 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,(R Z5784 u106 106),Z1734,Z1734⟩,⟨Z2472,Z7073,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3730,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1126,Z1126⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u124 Z2709 124),Z7454,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4088 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,Z5252,Z1311,Z1311⟩,⟨Z2071,Z6366,Z2071,Z2071⟩,(R u117 Z2846 117)⟩,⟨⟨(R u14 Z663 14),Z4490,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1501 32),Z5654,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2334,Z6702,Z2334,Z2334⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3536,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4929 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7129,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,(R (R Z5035 u15 15) u79 79),Z1164,Z1164⟩,⟨(R Z1976 u110 110),Z6146,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2742 117),Z7637,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4116 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1337,Z5339,Z1337,Z1337⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u32 Z778 32),(R Z4566 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u14 Z1517 14),Z5686,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6773,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3595,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),(R (R Z4951 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5856,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2607,Z7270,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3832,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),Z5064,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2011,Z6234,Z2011,Z2011⟩,⟨(R u53 Z2759 53),Z7675,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4186,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5397,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,(R u121 Z2942 121)⟩,⟨⟨Z879,Z4621,Z879,Z879⟩,⟨(R u32 Z1562 32),Z5721,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2406,Z6821,Z2406,Z2406⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R (R Z4996 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u68 Z1863 68),Z6002,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2665 u123 123),Z7425,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),(R Z5156 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2033,Z6302,Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z7743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4310,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,Z5540,Z1471,Z1471⟩,⟨Z2264,Z6570,Z2264,Z2264⟩,(R u121 Z2981 121)⟩,⟨⟨Z915,Z4672,Z915,Z915⟩,⟨(R u32 Z1623 32),(R Z5755 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2444,Z7038,Z2444,Z2444⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z4912 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,Z5794,Z1738,Z1738⟩,⟨Z2487,Z7080,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R (R Z5021 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1937,Z6094,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7462,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z464,(R (R Z4094 u15 15) u79 79),Z464,Z464⟩,⟨Z1319,(R Z5276 u106 106),Z1319,Z1319⟩,⟨Z2079,Z6382,Z2079,Z2079⟩,Z2859⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4510,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1505,Z5661,Z1505,Z1505⟩,⟨(R Z2344 u110 110),Z6733,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4935 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1796,Z5827,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3797,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1173,(R (R Z5040 u15 15) u79 79),Z1173,Z1173⟩,⟨Z1982,Z6174,Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z7644,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1368 91),Z5371,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u46 Z2149 46),Z6456,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4582 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1531,Z5692,Z1531,Z1531⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6780,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3615,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z4970 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5958,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,Z7301,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,Z5074,Z1211,Z1211⟩,⟨Z2016,Z6250,Z2016,Z2016⟩,⟨(R u53 Z2763 53),Z7691,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4250,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1405 32),Z5402,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2224,Z6533,Z2224,Z2224⟩,Z2946⟩,⟨⟨Z888,Z4634,Z888,Z888⟩,⟨Z1594,Z5730,Z1594,Z1594⟩,⟨Z2413,Z6839,Z2413,Z2413⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3684,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z6022,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2678,Z7432,Z2678,Z2678⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z6314,Z2052,Z2052⟩,⟨(R u53 Z2817 53),Z7756,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4390,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1478,(R Z5550 u106 106),Z1478,Z1478⟩,⟨Z2273,Z6606,Z2273,Z2273⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z940,Z4686,Z940,Z940⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5760 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2451 u79 79),Z7053,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29425 ok29425)
