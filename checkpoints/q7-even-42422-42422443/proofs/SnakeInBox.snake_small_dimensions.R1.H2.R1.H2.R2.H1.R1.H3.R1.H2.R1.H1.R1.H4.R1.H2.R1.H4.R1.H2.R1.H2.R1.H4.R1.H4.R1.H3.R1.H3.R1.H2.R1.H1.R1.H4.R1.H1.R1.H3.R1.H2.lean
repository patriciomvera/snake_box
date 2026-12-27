import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 9298194936729743179822) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 7305604285601620901902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 614443)) (node (node (lf 80396297311661228071944203) (lf 117656670355463) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6862972516324592599178) (lf 14362083414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 6493974572352735019030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419314385)) (node (node (lf 14161240211) (lf 15435874311) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 1144052852273938552) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110882003) (lf 1153029267484344352) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 1319067) (lf 117658348077086) (lf 1319067) (lf 1319067)) (node (lf 1405189058262794264) (lf 6493974566855176880140) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114587355) (lf 1153030369009254462) (lf 17114587355) (lf 17114587355)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 11611218085) (lf 8855355988668131672116) (lf 11611218085) (lf 11611218085)) (node (lf 8486466154191170060422) (lf 1153018271159943182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501005)) (node (node (lf 11611021453) (lf 11543830572) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 17046683744) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 1153025968278323222) (lf 999913480043151502) (lf 999913480043151502)) (lf 974899)) (node (node (lf 10268893331) (lf 17046683655) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 140754334220348) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571222) (lf 6789194543922755797030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 1144001175227203614) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 7305703363693911605260) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443580613) (lf 1153040265822011472) (lf 16443580613) (lf 16443580613)) (lf 3260709))) (node (node (node (lf 122887) (lf 3441009) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 12483231802) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1153040261392826382) (lf 14027399365) (lf 14027399365)) (lf 7584210991)) (node (node (lf 1140973581) (lf 12080701492) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 1135024762163740756) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948557) (lf 999902481704517658) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 5973155865) (lf 8053751815) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 6936615359831718608908) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048106303450790821912) (lf 7969876242132420296752) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 141304291885296)) (node (node (lf 105014166282391) (lf 138550008840236) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021037) (lf 7674692288364302270476) (lf 139100906021037) (lf 139100906021037)) (lf 135805324288199) (lf 3309881))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 15637815465) (lf 119860458373196) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 7969822183543728963604) (lf 1663115) (lf 1663115)) (lf 62129722695761)) (node (node (lf 14026940557) (lf 13690830855) (lf 14026940557) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 1080981566367072342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 6936723457217891975200) (lf 14698569875) (lf 14698569875)) (lf 7986798679)) (node (node (lf 10404224882845061103626) (lf 1135026961925505114) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819259543) (lf 7969660049559096819724) (lf 12819259543) (lf 12819259543)) (node (lf 14967070923) (lf 999917876880801848) (lf 14967070923) (lf 14967070923)) (lf 3178765)) (node (node (lf 8191075032088930599054) (lf 837765196256067630) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 1153040261258608652) (lf 12819226783) (lf 12819226783)) (lf 132506789404873) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 801734203301724323) (lf 7896044232040197341236) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13490495683) (lf 6493974567954688507918) (lf 13490495683) (lf 13490495683)) (lf 1941707)) (node (node (lf 13624254603) (lf 10604290078) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 138552827412566) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988999) (lf 999887088273063958) (lf 14966988999) (lf 14966988999)) (lf 9445818464107210014928)) (node (node (lf 10182981044251920580612) (lf 16107044871) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1080961229026328744) (lf 1130507969470382092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653084887) (lf 999917875270189088) (lf 135804653084887) (lf 135804653084887)) (lf 2056379)) (node (node (lf 1269901) (lf 131951999451166) (lf 1269901) (lf 1269901)) (node (lf 101716906541208) (lf 1153009474932572172) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967038111) (lf 1153040264614051902) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 963869284357554228) (lf 56627600613411) (lf 56627600613411)) (node (lf 5973286983) (lf 7969840194643703595022) (lf 5973286983) (lf 5973286983)) (lf 16980517101)) (node (node (lf 25840603750411) (lf 11678031918) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304007577741) (lf 139653412798566) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 1153040261929697302) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 111830139851395718072385586)) (node (node (lf 14429708439) (lf 963882479369502796) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 122060287008856) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1153022670817132582) (lf 1777753) (lf 1777753)) (lf 1720444884832141374)) (node (node (lf 18144022421519) (lf 95669054717996) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 1153018271025725452) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16443285669) (lf 140752388292696) (lf 16443285669) (lf 16443285669)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3391859) (lf 1171591) (lf 1171591)) (node (lf 7046766629) (lf 102262635135034) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 5903633724897170210836) (lf 15638077641) (lf 15638077641)) (lf 16175194343)) (node (node (lf 2214731789) (lf 981883683873701940) (lf 2214731789) (lf 2214731789)) (node (lf 61026049777679) (lf 126451891093588) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 999903581216161818) (lf 132505178579145) (lf 132505178579145)) (lf 8389566549)) (node (node (lf 14563877015) (lf 981902375571374166) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 999877191997177868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 999913478297354288) (lf 119311374549144) (lf 119311374549144)) (lf 3195139)) (node (node (lf 122608365609119) (lf 94566053740588) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980091053) (lf 1153024868095590412) (lf 16980091053) (lf 16980091053)) (lf 1108016365787996358) (lf 3473723))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 13691191372) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 999913476418306068) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510795824)) (node (node (lf 1204243) (lf 688135) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1035947767908532314) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623812) (lf 999895885037305888) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975)) (node (node (lf 12550660251) (lf 1080990363466727526) (lf 12550660251) (lf 12550660251)) (node (lf 16577454231) (lf 6124994649384040972300) (lf 16577454231) (lf 16577454231)) (node (lf 14698504347) (lf 1153025970828460092) (lf 14698504347) (lf 14698504347)) (lf 3293453)) (node (node (lf 1318945) (lf 119858445107246) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 5682272792713718054926) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1080992019110232232) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 117659824472116) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027664485213765386246) (lf 999887087736193038) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1958059)) (node (node (lf 11476885643) (lf 86870478979102) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 131956025983066) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730767) (lf 999895884366217238) (lf 16040730767) (lf 16040730767)) (lf 9445818464106941382832)) (node (node (lf 12147957909) (lf 983047) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 140754333909014) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1153049058693939232) (lf 122609976631495) (lf 122609976631495)) (lf 1711436586065756220)) (node (node (lf 1319061) (lf 8855355976573503766558) (lf 1319061) (lf 1319061)) (node (lf 34638576115739) (lf 7969732107153134878732) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287299617) (lf 999917877686108228) (lf 53332287299617) (lf 53332287299617)) (lf 3244315))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 15503532199) (lf 1135006070466150452) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 7969849201842958352398) (lf 7047028805) (lf 7047028805)) (lf 1941709)) (node (node (lf 9961448981879698046982) (lf 95666437783598) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 16912449656) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 6493974574551758274586) (lf 62128917192781) (lf 62128917192781)) (lf 2007219)) (node (node (lf 2214797335) (lf 1135019265209892940) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 17181925598) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 999913477626265638) (lf 66526963769431) (lf 66526963769431)) (lf 141304358887615)) (node (node (lf 34636696870935) (lf 112161729380396) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860085) (lf 7674674273965792755724) (lf 68723570860085) (lf 68723570860085)) (lf 134155989450916) (lf 3211569))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 981886979791339578) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1153006176934510612) (lf 6107521091) (lf 6107521091)) (lf 17114718439)) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155303) (lf 139646433427540) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1153035864151556122) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 12416458905) (lf 117656804851798) (lf 12416458905) (lf 12416458905)) (node (lf 12416606359) (lf 5903624713299868942348) (lf 12416606359) (lf 12416606359)) (node (lf 14564262040) (lf 140752387964976) (lf 14564262040) (lf 14564262040)) (lf 3383707)) (node (node (lf 105014032031887) (lf 1035922479141093420) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 1153025967607234572) (lf 69823216705583) (lf 69823216705583)) (lf 1108016365720617126) (lf 3277117))) (node (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 11611234467) (lf 14630469716) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 140752387735572) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363537)) (node (node (lf 10134659219) (lf 14362001415) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 9371981937213971415130) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 8560118000500578123808) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872496543863466164312)) (node (node (lf 12550627467) (lf 138547525812344) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287270038) (lf 7010438364923710062604) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980336845) (lf 1153030368875036732) (lf 16980336845) (lf 16980336845)) (lf 3244303)) (node (node (lf 10625756950164884619280) (lf 11677925422) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 7010438366023221690382) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430036163) (lf 7674593210272011567118) (lf 14430036163) (lf 14430036163)) (lf 1941613)) (node (node (lf 9887652990688889487364) (lf 1134993976576671774) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 15435874400) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966907023) (lf 7010609507207108591638) (lf 14966907023) (lf 14966907023)) (lf 958547)) (node (node (lf 10256524826167014998022) (lf 16912449543) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 140749300326448) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 7969822192339821985828) (lf 122609976533143) (lf 122609976533143)) (lf 17249050861)) (node (node (lf 1220749) (lf 963857188119035934) (lf 1220749) (lf 1220749)) (node (lf 94905178115550791936065562) (lf 1153012773467504652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556703776) (lf 8560262136579375169606) (lf 193520556703776) (lf 193520556703776)) (lf 3277089))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 1153030365788028942) (lf 13490512069) (lf 13490512069)) (lf 15906480301)) (node (node (lf 11745222795) (lf 1035923580733145134) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 9372026965513663807564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 1153009475872096282) (lf 62128917192721) (lf 62128917192721)) (lf 2056403)) (node (node (lf 3825410069) (lf 8926265428) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 5903597691702104670220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 7969840213335401267248) (lf 53332287332377) (lf 53332287332377)) (lf 9445881521099733975230)) (node (node (lf 88521357615247) (lf 11543511084) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 1153022669072302092) (lf 103916399665325) (lf 103916399665325)) (lf 108203214782563847118798918) (lf 3424565))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 1135009369001033786) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1153009475469443092) (lf 13758980291) (lf 13758980291)) (lf 17114718383)) (node (node (lf 11879456911) (lf 963872583899070522) (lf 11879456911) (lf 11879456911)) (node (lf 96218744414351) (lf 1080981565830070358) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 1153049058291286042) (lf 14698602707) (lf 14698602707)) (lf 8121147495)) (node (node (lf 1269787) (lf 119855827910746) (lf 1269787) (lf 1269787)) (node (lf 12416508055) (lf 7010429357724455305228) (lf 12416508055) (lf 12416508055)) (node (lf 1558312547386998810) (lf 999902483717783608) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3260681)) (node (node (lf 122606218043535) (lf 98967723868206) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1153030365653811212) (lf 12819325087) (lf 12819325087)) (lf 66528037642313) (lf 3178821))) (node (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 983124) (lf 12550791339) (lf 12550791339)) (node (lf 15906513101) (lf 7231817313704694988822) (lf 15906513101) (lf 15906513101)) (lf 132507057856721)) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 139646433427552) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 1153024869437767712) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 13872496542763149099064)) (node (node (lf 120409073868947) (lf 98966650126366) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 8559964867118130970636) (lf 1515577) (lf 1515577)) (node (lf 16913219788) (lf 1153040264479834172) (lf 16913219788) (lf 16913219788)) (lf 3195157)) (node (node (lf 10805829777) (lf 95665565368366) (lf 10805829777) (lf 10805829777)) (node (lf 14161600707) (lf 5903651735997144842254) (lf 14161600707) (lf 14161600707)) (lf 909387) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 9372026949020989390894) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 999883789201260558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 109412288176133264657432618)) (node (node (lf 9597722763) (lf 8926461959) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 14027415751) (lf 6789122477532624715798) (lf 14027415751) (lf 14027415751)) (lf 141303419314353)) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 1130484879725854732) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 1153030366995988512) (lf 119311441748167) (lf 119311441748167)) (lf 2072827)) (node (node (lf 10403094669) (lf 119857371365406) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 6936696424625011425292) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967070879) (lf 999913479236878398) (lf 14967070879) (lf 14967070879)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 963869282075836468) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 7969822180245194080270) (lf 1646665) (lf 1646665)) (lf 8389500973)) (node (node (lf 13758734477) (lf 918828890909671468) (lf 13758734477) (lf 13758734477)) (node (lf 130304007577765) (lf 131956831289446) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 1153030366324899862) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 811091)) (node (node (lf 14429659287) (lf 17046757502) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 936853182742134846) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 8560081975002093977638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 18144022454295) (lf 1035914783767707678) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029098) (lf 7674638245168773726220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580581) (lf 1044957173300133968) (lf 16443580581) (lf 16443580581)) (lf 3309861))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 138550948364346) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1044957168870948878) (lf 14564270277) (lf 14564270277)) (lf 8523735143)) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 1144031961552699476) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432081) (lf 1153024869035114522) (lf 14027432081) (lf 14027432081)) (lf 8389599349)) (node (node (lf 10268893333) (lf 9060679764) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 7010402336126691033100) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 1153029268558086192) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17249059056)) (node (node (lf 122606352326807) (lf 139649520484396) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091067) (lf 7969840193544191967244) (lf 16980091067) (lf 16980091067)) (lf 135805324288167) (lf 3359035))) (node (node (node (lf 1384581) (lf 3375485) (lf 1384581) (lf 1384581)) (node (lf 15637881001) (lf 13690994764) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 7969840197942238478356) (lf 14698504387) (lf 14698504387)) (lf 62129454063665)) (node (node (lf 11879587985) (lf 13691314252) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 9372026971011221946454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 999890387479085088) (lf 981902380672499858) (lf 981902380672499858)) (lf 17114783975)) (node (node (lf 10404368998033136959498) (lf 1144034161180262490) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013854871) (lf 999880490532110348) (lf 12013854871) (lf 12013854871)) (node (lf 14967070875) (lf 1153040264211398712) (lf 14967070875) (lf 14967070875)) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 112161863598126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 140752387670028) (lf 17114325167) (lf 17114325167)) (lf 132506789404841) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9297996781644673400884) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 6936696425724523053070) (lf 13758931139) (lf 13758931139)) (lf 1941675)) (node (node (lf 10403045515) (lf 10603446279) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 139652339056726) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027382927) (lf 1153009475603660822) (lf 14027382927) (lf 14027382927)) (lf 9445818464107210014896)) (node (node (lf 83418980840614172431630340) (lf 16107233392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 138003608600588) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 1153040262600785952) (lf 122610110881943) (lf 122610110881943)) (lf 2072701)) (node (node (lf 1548443) (lf 10604183582) (lf 1548443) (lf 1548443)) (node (lf 1531963) (lf 6789140486433576091660) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 140752388079678) (lf 140202699579551) (lf 140202699579551)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 9371909858729212428340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 999902480899211278) (lf 7047028807) (lf 7047028807)) (lf 16175177933)) (node (node (lf 81604190059559036492267526) (lf 11677319175) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 16107110512) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1044957169407819798) (lf 1712209) (lf 1712209)) (lf 2023669)) (node (node (lf 7895918115861830975622) (lf 112159246516300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 140751984681048) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1153024869840420902) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832075838)) (node (node (lf 34636831121431) (lf 98967589650476) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 6936804511016068513804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134156258181316) (lf 1153049062452035672) (lf 134156258181316) (lf 134156258181316)) (lf 3457325))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 3825606697) (lf 1144016568389894202) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 6789077440436839301140) (lf 15638143177) (lf 15638143177)) (lf 17114734831)) (node (node (lf 3288473613) (lf 98964099989511) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 1144040757645852756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579089) (lf 1153025968546758682) (lf 132505178579089) (lf 132505178579089)) (lf 8389566517)) (node (node (lf 10805780629) (lf 117654187327495) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 1152999579327774732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564376728) (lf 1153035865627951152) (lf 14564376728) (lf 14564376728)) (lf 3227907)) (node (node (lf 87421577519247) (lf 1144008871808499756) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135011022429913260) (lf 7674701295563557027852) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1108016365787996326) (lf 3506491))) (node (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 3959791659) (lf 138552156323916) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 1153035863748902932) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 1106004) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1080983764853325914) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544182333624451366932) (lf 1153018272367902752) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023655)) (node (node (lf 14698143899) (lf 126452897874022) (lf 14698143899) (lf 14698143899)) (node (lf 16577257623) (lf 6493929530858903093260) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066907) (lf 8560172059089269456956) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 53328528793625) (lf 11677728814) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 5903633721598635327502) (lf 1597507) (lf 1597507)) (lf 909421) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 10773132748219717271556) (lf 119858847760436) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736542807803314182) (lf 1153009475066789902) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056363)) (node (node (lf 13624369291) (lf 963857190736281630) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292645) (lf 14630715482) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966939847) (lf 1153018271696814102) (lf 14966939847) (lf 14966939847)) (lf 9445818463007429755056)) (node (node (lf 810731505810817156) (lf 1106040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 140754333941786) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 8560036937906308562980) (lf 122609976631447) (lf 122609976631447)) (lf 1711436586065690684)) (node (node (lf 12684894349) (lf 963857187447930910) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 1153011673955860492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769360) (lf 1153040265016705092) (lf 193520556769360) (lf 193520556769360)) (lf 3178785))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 112162668904506) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 999903580410855438) (lf 5973352521) (lf 5973352521)) (lf 1941677)) (node (node (lf 10671497359) (lf 963865986695086126) (lf 10671497359) (lf 10671497359)) (node (lf 6936768500368374268044) (lf 17046683768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 7010483408616565243930) (lf 53331750395921) (lf 53331750395921)) (lf 2056439)) (node (node (lf 3825410071) (lf 1144026464598868044) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 5460875833932270125068) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 1153040263003439142) (lf 53332287348761) (lf 53332287348761)) (lf 141304358756543)) (node (node (lf 34636696870927) (lf 11543412780) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 7969822179145682452492) (lf 68723570860077) (lf 68723570860077)) (lf 134156257886372) (lf 3244337))) (node (node (node (lf 598057) (lf 3375481) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 9298140900131284402234) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 6789122476433113088020) (lf 6107521035) (lf 6107521035)) (lf 1958119)) (node (node (lf 5436219409) (lf 918836587491065914) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 1144052852273938516) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 999917874867535898) (lf 6107603027) (lf 6107603027)) (lf 2007221)) (node (node (lf 14563942553) (lf 1135024762768031830) (lf 14563942553) (lf 14563942553)) (node (lf 12819308711) (lf 6493920523659648335884) (lf 12819308711) (lf 12819308711)) (node (lf 1794139) (lf 1153049059767681072) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 122606218076303) (lf 1080958476085887020) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216705567) (lf 999906878811570188) (lf 69823216705567) (lf 69823216705567)) (lf 1908841) (lf 3309885))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 786516) (lf 12550774955) (lf 12550774955)) (node (lf 14027432139) (lf 5903651740395191353366) (lf 14027432139) (lf 14027432139)) (lf 141303419363505)) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 1135026961187274842) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 1153022670414479392) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 13872496543863466164280)) (node (node (lf 14698111115) (lf 139647037456504) (lf 14698111115) (lf 14698111115)) (node (lf 1107986675349635222) (lf 7674521151578461880332) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1794253) (lf 999913479102660668) (lf 1794253) (lf 1794253)) (lf 3260687)) (node (node (lf 10625756950164884619280) (lf 138550143057966) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 7231799294908138962958) (lf 13624713411) (lf 13624713411)) (lf 892971) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 12080578612) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 7969741115451901263886) (lf 15503777987) (lf 15503777987)) (lf 8389533805)) (node (node (lf 9887797105876965343236) (lf 1144001175697211422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 16107044960) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 999902481436082198) (lf 16040648847) (lf 16040648847)) (lf 958515)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 140749300523056) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 7969840206738331500580) (lf 135804116066455) (lf 135804116066455)) (lf 17249050813)) (node (node (lf 1548437) (lf 963857189729648670) (lf 1548437) (lf 1548437)) (node (lf 94905178124557991190806554) (lf 6789194529629104635916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401054597152) (lf 1153040265150922822) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 12483035194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 7969930266636251168782) (lf 14027399367) (lf 14027399367)) (lf 1957999)) (node (node (lf 11745353871) (lf 1144009971924451374) (lf 11745353871) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 1135019264605880396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 999895884634652698) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056371)) (node (node (lf 5972893717) (lf 6443139079) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 6124958620587021942796) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 999902483180912688) (lf 66526963769417) (lf 66526963769417)) (lf 9408965512754617893054)) (node (node (lf 105014166282395) (lf 126455380754476) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107381) (lf 7010609501709550452748) (lf 12685107381) (lf 12685107381)) (lf 108203214782563847118798886) (lf 3211577))) (node (node (node (lf 1384583) (lf 3473785) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 1035930176930496570) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 7674638249566820237332) (lf 13758980235) (lf 13758980235)) (lf 1958063)) (node (node (lf 14026940559) (lf 981886982408585274) (lf 14026940559) (lf 14026940559)) (node (lf 105015105904783) (lf 1135024762163822678) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 999889287967440928) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 32437673615379) (lf 1035947770123173978) (lf 32437673615379) (lf 32437673615379)) (node (lf 16577405095) (lf 7231790286609372577804) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388194831515674) (lf 1153024871048380472) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 122608365592727) (lf 7896017207143898185774) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325179) (lf 7969930265536739541004) (lf 17114325179) (lf 17114325179)) (lf 13282196222757367775272) (lf 3195205))) (node (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 16912449620) (lf 11745452171) (lf 11745452171)) (node (lf 14027432077) (lf 7969687076654419230742) (lf 14027432077) (lf 14027432077)) (lf 132507057856689)) (node (node (lf 12013723795) (lf 1089632) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914660876304) (lf 9372026979807314968678) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713788950) (lf 7969849211738563002400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1024123)) (node (node (lf 8043618172539877081226) (lf 102265185058846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524279119913) (lf 1153003977374351372) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967070935) (lf 140752388063292) (lf 14967070935) (lf 14967070935)) (lf 3227925)) (node (node (lf 88521290481808) (lf 963865985822670894) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161633475) (lf 6493947546356924235790) (lf 14161633475) (lf 14161633475)) (lf 909355) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1135002771931463726) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 1153006176531857422) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1958125)) (node (node (lf 10403029131) (lf 837756401169678366) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 131955757547606) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989003) (lf 7010483406417541988374) (lf 14966989003) (lf 14966989003)) (lf 132506789224625)) (node (node (lf 1220629) (lf 16107044869) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1130485979237498892) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 999913477223612448) (lf 119311441748119) (lf 119311441748119)) (lf 2089211)) (node (node (lf 12684845205) (lf 10603986974) (lf 12684845205) (lf 12684845205)) (node (lf 12416622761) (lf 7674566187574735667212) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 1153035866567475262) (lf 140202699612319) (lf 140202699612319)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1080962874132299828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 999900281875922958) (lf 4899528773) (lf 4899528773)) (lf 7315497005)) (node (node (lf 7527046280383705464964) (lf 94567060373548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 15436021862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159822) (lf 1153035863883120662) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 811059)) (node (node (lf 10671546515) (lf 112159112200268) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 972881979761164350) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 1153018272770555942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884832141422)) (node (node (lf 18144022454287) (lf 9371981904228622581790) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 7969786150348663422988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15637979301) (lf 140752388227152) (lf 15637979301) (lf 15637979301)) (lf 3162407))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 139650460008506) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 140752387686414) (lf 15638012101) (lf 15638012101)) (lf 7449927727)) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 119854821228628) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948553) (lf 7674701303260138422298) (lf 16174948553) (lf 16174948553)) (lf 8121131093)) (node (node (lf 10805780631) (lf 138547525812308) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 7674485122781442850828) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297449857048) (lf 1153030368069730352) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17249042672)) (node (node (lf 105014166282383) (lf 8855355984270085161004) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685058221) (lf 999902480764993548) (lf 12685058221) (lf 12685058221)) (lf 128108608413863) (lf 3391803))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 8560118009301034123428) (lf 126457528238156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 1153024868632461332) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992464)) (node (node (lf 14027071633) (lf 688133) (lf 14027071633) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 1135024762164019286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 8560036935707285307424) (lf 48933972369429) (lf 48933972369429)) (lf 17114783959)) (node (node (lf 10404369013426299748362) (lf 8053850119) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819161239) (lf 8559955859918876213260) (lf 12819161239) (lf 12819161239)) (node (lf 14698569931) (lf 140752388030520) (lf 14698569931) (lf 14698569931)) (lf 3244301)) (node (node (lf 8191210140627843072142) (lf 11677630510) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1153049057351761932) (lf 17114325151) (lf 17114325151)) (lf 16175145161) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 112162266251316) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 7010483402019495477262) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056431)) (node (node (lf 11476787339) (lf 10604306462) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 14630518874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845521) (lf 7305658333195195957270) (lf 16040845521) (lf 16040845521)) (lf 8892402629997261095088)) (node (node (lf 10182981059645284720644) (lf 983045) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1080961229026295952) (lf 140754333827084) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 1044957170078908448) (lf 135804250415303) (lf 135804250415303)) (lf 1711436586065756268)) (node (node (lf 10805747853) (lf 138549069316126) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399027) (lf 6936714439023520940044) (lf 34638710399027) (lf 34638710399027)) (node (lf 17114587295) (lf 1153049060707205182) (lf 17114587295) (lf 17114587295)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 981883681256456244) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416069) (lf 1153024868229808142) (lf 5436416069) (lf 5436416069)) (lf 16175177901)) (node (node (lf 9961376916589078724614) (lf 11678048302) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884133) (lf 138554572243056) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 140752387751958) (lf 53331750395977) (lf 53331750395977)) (lf 2056437)) (node (node (lf 1253401) (lf 1035940073407561804) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 140754334449752) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 1153025969352065062) (lf 66526426882133) (lf 66526426882133)) (lf 141304358953151)) (node (node (lf 34636831121423) (lf 7896017206044386557996) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 7010591487311040937996) (lf 1548349) (lf 1548349)) (node (lf 134156258181284) (lf 140753059430504) (lf 134156258181284) (lf 134156258181284)) (lf 3522861))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 8855401027962940342330) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 7969669061156398088212) (lf 1663051) (lf 1663051)) (lf 1974511)) (node (node (lf 5435957261) (lf 12483338298) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155307) (lf 131949449314388) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080978823225868432) (lf 1153030366593335322) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7852433461)) (node (node (lf 12416393365) (lf 1035945570965700694) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 5534689831825006821388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 999917876343930928) (lf 119311374549144) (lf 119311374549144)) (lf 3416479)) (node (node (lf 105014032031895) (lf 963864886311043116) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 7969849200743446724620) (lf 1564735) (lf 1564735)) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 139651667968076) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 999917874464882708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507192074449)) (node (node (lf 1812111379) (lf 14362001413) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1135026961187078234) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 7969822190140798730272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023639)) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 855785096216887446) (lf 6789077436038792790028) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 120410684874907) (lf 1153029269363392572) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 53328528793617) (lf 126455514972206) (lf 53328528793617) (lf 53328528793617)) (node (lf 4765294659) (lf 6124994650483552600078) (lf 4765294659) (lf 4765294659)) (lf 893027) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 12080382004) (lf 95119098552483) (lf 95119098552483)) (node (lf 14430052551) (lf 1153011674090078222) (lf 14430052551) (lf 14430052551)) (lf 1663147)) (node (node (lf 7453250302387237781643) (lf 981871589245796382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 138553095848026) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624729743) (lf 999900282412793878) (lf 13624729743) (lf 13624729743)) (lf 974965)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 855771896774901792) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 7969786163542802956324) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347516)) (node (node (lf 1319053) (lf 86867861733406) (lf 1319053) (lf 1319053)) (node (lf 94905178124558541550665754) (lf 6789149493632830849036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401054597152) (lf 140752388128836) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211553))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 12482936890) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1153025967741452302) (lf 7047094345) (lf 7047094345)) (lf 16980484301)) (node (node (lf 96217938911371) (lf 963865986829303854) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 139654889193596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 7969714100451206758426) (lf 62127843418129) (lf 62127843418129)) (lf 2023635)) (node (node (lf 5972893719) (lf 117656804573268) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 5534662810227242549260) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 8560118009296671146032) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099734106334)) (node (node (lf 34636696838159) (lf 117659287601196) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 999900281741705228) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3260721))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 1035930175722487866) (lf 12416524455) (lf 12416524455)) (node (lf 12175256454401242972170) (lf 7969714097152671875092) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16040911023)) (node (node (lf 9731956877) (lf 102263507550266) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155279) (lf 981902372954128470) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 1153040262198132762) (lf 5704933395) (lf 5704933395)) (lf 2023543)) (node (node (lf 14564139161) (lf 1135024762902249558) (lf 14564139161) (lf 14564139161)) (node (lf 12819308695) (lf 6789068428839538032652) (lf 12819308695) (lf 12819308695)) (node (lf 1558312547387064394) (lf 7010609525898806263864) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3211529)) (node (node (lf 122608365592731) (lf 1135001672419639340) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216607263) (lf 7674737324360576057356) (lf 69823216607263) (lf 69823216607263)) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 15435874388) (lf 11611234443) (lf 11611234443)) (node (lf 14027432133) (lf 6493947550754970746902) (lf 14027432133) (lf 14027432133)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 14630469637) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1080990361923141728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 7969840204539308245024) (lf 1761367) (lf 1761367)) (lf 13872496543863466033208)) (node (node (lf 14698373275) (lf 94568603549726) (lf 14698373275) (lf 14698373275)) (node (lf 1107989974287171734) (lf 7969669056758351577100) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2072795) (lf 1153035866433257532) (lf 2072795) (lf 2072795)) (lf 3326223)) (node (node (lf 1297089471455625232) (lf 139649654702126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 999881590177972238) (lf 14161584323) (lf 14161584323)) (lf 909411) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 138550545711156) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 1153012773601722382) (lf 127008023044291) (lf 127008023044291)) (lf 7584194637)) (node (node (lf 9887797121270329483268) (lf 1144001175831429150) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460059277) (lf 983136) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845455) (lf 1153024868766679062) (lf 16040845455) (lf 16040845455)) (lf 974947)) (node (node (lf 10256777027746147745798) (lf 17046683653) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170915) (lf 140754334122032) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1153024869706203172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549821)) (node (node (lf 1548429) (lf 1035914782559698974) (lf 1548429) (lf 1548429)) (node (lf 105016045559979) (lf 6936768482219049484300) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 1153049061244076102) (lf 843875) (lf 843875)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3375473) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1153035863346249742) (lf 14564270279) (lf 14564270279)) (lf 7584211047)) (node (node (lf 6420178585566483398790) (lf 837768495663366196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 1080981565829988436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 1153018271965249562) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691)) (node (node (lf 3825475609) (lf 126452897726548) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 6493893502061884063756) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769369) (lf 1153024870511509552) (lf 66526963769369) (lf 66526963769369)) (lf 141304359002353)) (node (node (lf 122606352326811) (lf 131952938975276) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 7231970430594467725324) (lf 139100906021045) (lf 139100906021045)) (lf 108202919607636519910162470) (lf 3227961))) (node (node (node (lf 1646727) (lf 3506553) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 13690896460) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 7969786154746709934100) (lf 1663171) (lf 1663171)) (lf 1974385)) (node (node (lf 10805715085) (lf 1144016568994218042) (lf 10805715085) (lf 10805715085)) (node (lf 105015105872015) (lf 1035945570093285462) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1153011675298037792) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 32437673615371) (lf 119855828107354) (lf 32437673615371) (lf 32437673615371)) (node (lf 16577405079) (lf 7305577262904345001996) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388194831515674) (lf 999907981276004408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326217)) (node (node (lf 122608365592719) (lf 102266258800686) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911243935) (lf 1153035863212032012) (lf 105015911243935) (lf 105015911243935)) (lf 13282196226605859799080) (lf 3227973))) (node (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 12550758563) (lf 17046683732) (lf 12550758563) (lf 12550758563)) (node (lf 13758931085) (lf 999883789738131478) (lf 13758931085) (lf 13758931085)) (lf 141303419347153)) (node (node (lf 14161207443) (lf 1106016) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1135033558257041510) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713690646) (lf 999903581618815008) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1040507)) (node (node (lf 10805797013) (lf 112160789856286) (lf 10805797013) (lf 10805797013)) (node (lf 1405154423310975000) (lf 6493947545257412608012) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202699612375) (lf 1153049060572987452) (lf 140202699612375) (lf 140202699612375)) (lf 3277077)) (node (node (lf 1335331) (lf 1135002771931267118) (lf 1335331) (lf 1335331)) (node (lf 945866985711370435) (lf 7010456380421731205134) (lf 945866985711370435) (lf 945866985711370435)) (lf 811083) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918762827780) (lf 6125039686479826386958) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 2056429)) (node (node (lf 11476770955) (lf 10603446277) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 14362280022) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415695) (lf 7969714098252183502870) (lf 14027415695) (lf 14027415695)) (lf 141303419117745)) (node (node (lf 10182836929063844724740) (lf 16107217008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 797232803100295312) (lf 1130504670935449612) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881991) (lf 1153035864554209312) (lf 122610110881991) (lf 122610110881991)) (lf 2056411)) (node (node (lf 1269909) (lf 126454441230366) (lf 1269909) (lf 1269909)) (node (lf 12416622745) (lf 999887087601975308) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 999917877283455038) (lf 17114587351) (lf 17114587351)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 98964100251700) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1153022669206519822) (lf 5436416071) (lf 5436416071)) (lf 1974509)) (node (node (lf 1171471) (lf 837765197262700590) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 138553901154406) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978771065127054) (lf 999917874599100438) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 679987)) (node (node (lf 14429642899) (lf 112159246417996) (lf 14429642899) (lf 14429642899)) (node (lf 12550824099) (lf 140750239850558) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 8560118003799113007142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529086)) (node (node (lf 34636831121435) (lf 9372026940224896368670) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150619963546) (lf 999895883695128588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906414757) (lf 1044957173837004888) (lf 15906414757) (lf 15906414757)) (lf 3227943))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 3825541157) (lf 8855355991966666555450) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1153049057485979662) (lf 14564335817) (lf 14564335817)) (lf 8523735087)) (node (node (lf 5435957263) (lf 98961684070407) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 139646433230932) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 7969849208440028119066) (lf 16174948497) (lf 16174948497)) (lf 8121131061)) (node (node (lf 12416393367) (lf 139647037456468) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 7969633027961332547596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564376776) (lf 7969930285327948841008) (lf 14564376776) (lf 14564376776)) (lf 3162371)) (node (node (lf 122606352326799) (lf 963864884029325356) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980091061) (lf 8560136003903971360780) (lf 16980091061) (lf 16980091061)) (lf 131407143297191) (lf 3440955))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1153025968144105492) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432)) (node (node (lf 14027202705) (lf 1089620) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 1144031961552978006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 7674638256163890004000) (lf 48933972254741) (lf 48933972254741)) (lf 2089207)) (node (node (lf 10671579275) (lf 138547525812320) (lf 10671579275) (lf 10671579275)) (node (lf 16577454247) (lf 1153002877862707212) (lf 16577454247) (lf 16577454247)) (node (lf 14698569883) (lf 7969849227131725791292) (lf 14698569883) (lf 14698569883)) (lf 3260685)) (node (node (lf 8191210140077751713934) (lf 117659421818926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551768223) (lf 1153002877996924942) (lf 140200551768223) (lf 140200551768223)) (lf 16175145129) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 12080283700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 7674566188674247294990) (lf 1630279) (lf 1630279)) (lf 1958091)) (node (node (lf 13624270987) (lf 918821194462494750) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 126458467762266) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988943) (lf 1153012774138593302) (lf 14966988943) (lf 14966988943)) (lf 9445818464107209818288)) (node (node (lf 12147925139) (lf 1089656) (lf 12147925139) (lf 12147925139)) (node (lf 1080961228892078224) (lf 140754333843470) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 140752387833888) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 12684894357) (lf 139648580960286) (lf 12684894357) (lf 12684894357)) (node (lf 34638710399003) (lf 7010501415318493364236) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144036915530088606) (lf 1153030369411907652) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195163))) (node (node (node (lf 106501) (lf 3408231) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 1080962874132398132) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 7674701296663068655630) (lf 5973286981) (lf 5973286981)) (lf 2072813)) (node (node (lf 9961448974183116652550) (lf 918829990421299246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 139654083887216) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1153049058022850582) (lf 62127843418185) (lf 62127843418185)) (lf 2007251)) (node (node (lf 1677910037) (lf 112159246712908) (lf 1677910037) (lf 1677910037)) (node (lf 31339638579221) (lf 17181687907) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 1153029267886997542) (lf 53332287348809) (lf 53332287348809)) (lf 141304358887647)) (node (node (lf 17044242358287) (lf 102266124582956) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 7231952416195958210572) (lf 33539064504365) (lf 33539064504365)) (lf 129757942939812) (lf 3457327))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 963872582892437562) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1153003977911222292) (lf 6107537483) (lf 6107537483)) (lf 16175194287)) (node (node (lf 3288604689) (lf 12482723847) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 138546787582036) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 999913476820959258) (lf 1728595) (lf 1728595)) (lf 2072821)) (node (node (lf 14563877013) (lf 1035945571099918422) (lf 14563877013) (lf 14563877013)) (node (lf 12819308723) (lf 5682263784414951669772) (lf 12819308723) (lf 12819308723)) (node (lf 119311374549144) (lf 1153040263674527792) (lf 119311374549144) (lf 119311374549144)) (lf 3514795)) (node (node (lf 122606218076311) (lf 981879283209945132) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638576082975) (lf 999903580276637708) (lf 34638576082975) (lf 34638576082975)) (lf 1108013067185733798) (lf 3244349))) (node (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 11745468587) (lf 14362001492) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531337228) (lf 1153040261795479572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 132507192074417)) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 1035947769116541018) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974708232082422267924) (lf 999900283083882528) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 66527500640313)) (node (node (lf 14698111123) (lf 1135033558995271782) (lf 14698111123) (lf 14698111123)) (node (lf 1107989974287270054) (lf 6936651388628737638412) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956382669815962) (lf 999907981544439868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 1297054836638023696) (lf 131953073193006) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5033746499) (lf 6493929531958414721038) (lf 5033746499) (lf 5033746499)) (lf 1007725) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 126455917625396) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 6936723447322287325198) (lf 127008023060679) (lf 127008023060679)) (lf 1126030764565676202)) (node (node (lf 1155085) (lf 86870479274014) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 139652607492186) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939791) (lf 1153022669743390742) (lf 14966939791) (lf 14966939791)) (lf 958563)) (node (node (lf 47830836371475) (lf 16912523388) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840787) (lf 140754333990944) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068487) (lf 1153018272636338212) (lf 135804653068487) (lf 135804653068487)) (lf 17249050869)) (node (node (lf 1548449) (lf 86869472346142) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550600218) (lf 7010510422517748121612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556769312) (lf 1153049061109858372) (lf 193520556769312) (lf 193520556769312)) (lf 3244321))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 15503515811) (lf 117660227125306) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 1153029266276384782) (lf 7047159881) (lf 7047159881)) (lf 16980484269)) (node (node (lf 10671480971) (lf 981880385338818606) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 112158239785036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 999887088541499418) (lf 62128917192777) (lf 62128917192777)) (lf 2023603)) (node (node (lf 2214797333) (lf 119855827861588) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 5682236762817187397644) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 1153022671488221232) (lf 66526963769429) (lf 66526963769429)) (lf 9445881521099734106302)) (node (node (lf 88521357615255) (lf 119858310889516) (lf 88521357615255) (lf 88521357615255)) (node (lf 1423171021246464044) (lf 8560117989505461846028) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 57731273252903) (lf 3309873))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 1080966172667281466) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 999887088138846228) (lf 1679563) (lf 1679563)) (lf 2089199)) (node (node (lf 10805715087) (lf 102263641767994) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221903) (lf 1035945568885276758) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 140752387784730) (lf 6107619411) (lf 6107619411)) (lf 8523817079)) (node (node (lf 7969822190145161576596) (lf 1144031962157006934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454265) (lf 6936642381429482881036) (lf 16577454265) (lf 16577454265)) (node (lf 1558312547387064346) (lf 7969840217733447778360) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3227913)) (node (node (lf 105014031999119) (lf 1035922480349102124) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 7969885229540465754124) (lf 12819325103) (lf 12819325103)) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 16107044948) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 7010456384819777716246) (lf 114912724033677) (lf 114912724033677)) (lf 141303419347177)) (node (node (lf 14161191059) (lf 14630469639) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1135033558256894048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 999902482107170848) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543862660726840)) (node (node (lf 120409073901723) (lf 95668115193886) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989973884518550) (lf 999881590043754508) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2072781) (lf 999917877149237308) (lf 2072781) (lf 2072781)) (lf 3178773)) (node (node (lf 10805829785) (lf 963865983540953134) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 1153003977508569102) (lf 13624729795) (lf 13624729795)) (lf 1007727) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 999895883829346318) (lf 15503909063) (lf 15503909063)) (lf 7584194605)) (node (node (lf 11610988683) (lf 11543814188) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511141) (lf 16912449632) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159878) (lf 7969849206241004863510) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 974931)) (node (node (lf 10256777031044749778950) (lf 17046741118) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12148170899) (lf 972880880249536572) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1153025969217847332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980484285)) (node (node (lf 846764701211852940) (lf 1134993975838244894) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 103916399648939) (lf 7010555458514021908492) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906709669) (lf 999917878491414608) (lf 15906709669) (lf 15906709669)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 131953878499386) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 999917874062229518) (lf 15638012103) (lf 15638012103)) (lf 8523751535)) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 117655797940308) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 7969822186842263846938) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1126035163149123762)) (node (node (lf 5972959257) (lf 8926462036) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 6789041407241773760524) (lf 99517816152213) (lf 99517816152213)) (node (lf 103971162662587912732344344) (lf 1153025970023153712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249059068)) (node (node (lf 88521357582479) (lf 11543707692) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107373) (lf 7305757406889440149516) (lf 12685107373) (lf 12685107373)) (lf 131407277777095) (lf 3277113))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 117661435084876) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 1153018271562596372) (lf 1794251) (lf 1794251)) (lf 62129856913489)) (node (node (lf 11879456909) (lf 13690830853) (lf 11879456909) (lf 11879456909)) (node (lf 131404458745999) (lf 9298194958719975735382) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569923) (lf 6789149504627947126816) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 50031738740763) (lf 1135026961791287386) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259559) (lf 7674512144379207122956) (lf 12819259559) (lf 12819259559)) (node (lf 14967070931) (lf 999913478834225208) (lf 14967070931) (lf 14967070931)) (lf 3457291)) (node (node (lf 7010483411371519295630) (lf 8855274920576303972398) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866543) (lf 999917873928011788) (lf 140200551866543) (lf 140200551866543)) (lf 16175145191) (lf 3260741))) (node (node (node (lf 1812062219) (lf 8926167047) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 119861129461846) (lf 12550758539) (lf 12550758539)) (node (lf 15906480269) (lf 1153006177068728342) (lf 15906480269) (lf 15906480269)) (lf 132507057660081)) (node (node (lf 12013756563) (lf 15436128358) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 9372081023002843512934) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419007622332438) (lf 1153025968949411872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1007707)) (node (node (lf 12684894363) (lf 10603888670) (lf 12684894363) (lf 12684894363)) (node (lf 11511308765289616048152) (lf 1153006176397639692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245099679) (lf 1153029269497610302) (lf 122610245099679) (lf 122610245099679)) (lf 3293461)) (node (node (lf 2617548835) (lf 1035923579860729902) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 7231817309306648477710) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p29858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afa789c27f04fa1afc788c4db09ba00b2787ccf91aea16446bc4f0d8042138a529c6ff0e02294a6cbc3051d9d2b7e36e86df15bd34be6978d969403191c3218a009e17118405b80949e1310f422183fc9e0f1934782c45709493c0e32684c10d1d3b3e3268ece8e2b1bec38a4e9187a23c0a432ce9110c93c0e32387278df61c9a387c6fb0e1d1eae42287aa9e03347463283351ab53bfe3c681608e231bec3884dc984da372277ec2950c2d3bee326868a9df30f6c7774e2589ae155a393c70f1c4a1c9a6c7c56302f51c5638a87c28a07140c35f4d2f9a5e16dc6c74ef7807200ec18d83bb06993bd601b803b05fa09bc15b4ef38c221a3a6f8cdf10d513b5e76b80549de3015476b809c9ddf192c39b4eed8c92172a409c81310e620842c94eeb86420dba3b6c04110be1db40564ee98e0a1c2416a83e89dcf190c2dc475790a21d5c02a44bf897e1fce3f980549dcb25dc1e8897a9d6f015475b820e9dc71db442f8ee18f26385a76fc14700e53b76168823a9017202c3c1c85f0f053afe0a88ebe9093219c42486a89db73b6c4d783b113553b6e1d983b5140d1d663ac80549db307c4763cec70f0d1de643087789daf3b143aa4ed58f2e07d270cc0eb02351ece3de87b28ec738643b14ed3956a0f444f94ed1809601341bb4ecf898e1a3a425c85910961aa2407c851101d3b363c98ecb90be1db2764c1f1101e3b1e42887969d8b21843b14ec382520dca760c1531d7f038c0394ebd81ca01ca75dc76310c21e1275cc3ff09d13ade3ce87548eb31d64084883b0ef91fce3f987569d6b203c3f9c8510fe51e7e428879e9d67036c0394eb182aa01ca757c26b07660e5a756c2fd0c9e0b9a755c133028213ea754cdbb0d9217c4386455d872e1f342ae4ea786ee0dbc07c814702553a960b48dc5877e3712751c329064e11623e6c7cd0fae2072750c7050dc6194439b4de59bca204a74fc0e303f539f673e8736900f216440348718fae1f32419c84510651c9e43887c30dfa1c9c35083929d3b208c2cb4e9b9bd2218a74cc66705da0b8a74bc4d70aa93a56380815f0ab13a4e038830e9d23219c4114e8f8dba190c3924e4590523912746c25f07113a2e26084a29d131114039478d90be1e32743c7991c3f387c02a4e858f2e1ef642887bc9d0709742f447c1903e1f02740c4d709f539fe31586888ea318fc3a84e7d8d6e0e8a41cc63f0e49180e41c86029cf7192c39a4e798c5a117c72f4e778dca1cd222dc7090d7a0c9c194845b0add1d363a688649c771bfc22786211c7539d613c86169ce702ec25247518dfe20a43a88e449ce305a42a54e6f8e1209e41ef865907461adc39d4e6b8c7239aa736c273077e39ae05182b88ea3204c39287510d2a218c3864e6990e6204a722c6ff0ab2155c2fc8e448e571bf43954e67883e36ca414c6fb10e221d43a8874d10c62054733474f8e9e20a2710c0551c420e0a733c5590aae17c434c870c9ccb14ac27d454b8e120c841ec83a48a8f151c037854a9cc702cc183430b84c20c1a184c30b00d20c22730c6ed02520dda292c6ed06ed147e29286b50a3d397e32686169cbb118422e802c9cb71bf43868e311cb31bf436e86430e4d395e329841f0dd2174272ac73d0e6d394e1f187369ca336f4392481b8e9e206a727c86710293936232845b88c600b222cc45b08b200b2725c7251bc7378c40a4e4981260fec080802c9c8f0f0431b82b4906320c443b4e458d3e1c92721c4d90afe15ba3f6c8450fd939063338e3f90ca219c41f4e3d9b6e20f271dc8750e9a2054438875110c61c3434c85549c7318fc71bc6fd0e4d38d6367862f0b5938ce3198e0a9c6338944384e2f8d7a149a418c859106120de41b86029c5b180c40c8845107138ae05182ba9c531364376857f0252149a392c6fd0e49389e4098e2590e6218a3d7c8450f5d388e07881129c431efc70fc83b0eb1387619286bf01fa0dc270dc7791c3321843ca4e17819207ba07ac0f701ea1afa70ac31b0745384e376812a9c230c641b84db38dd636ca280c5010a121afa707c039029a01ca706c04d04de09c411d4e0b8e1209cc30b4e098ca6115c30b4e07809a09540394e0584960df2701c5170a221afa700c04f087e01ca6ffcd110cc6341a3cec8610f39001e0a881fa80030034003800100aa10443a987e390be1f8a6fec6fb1bf615641ca88130d361c563a888630e2937ee37d87c30f961d443a788631036155c2ac86990be21c526fcc273057606241d44df78e0618bc36787209beb11240394df38bda17cc35483931be3212c42c87c69bdf019c2a44ded89a214ac27c4deb8cb612a26f4c8730f85379e6ea85929bcb21cc4104de38e9a21d26f0c12903cd36d66da856e9bbf04a42904ddd8a56164a6edc6ed0d7d376610582ed0519375e0af839a9bab36dc4104dd38e2617cc1c94dd18e0e13642bd845f0add373e3658623076a1c3a6e6c6fd0e521cac34a85eb0e1d372e43a87c590ce1f126e4c3130725371e37e8813102a1d443a6886310ea1c342f587249b8b09cc1d34dc382be09b42ab86a70735370637e872910ea1d3440a844f0c4a36fc35185549b7f1bf432382690e4e36f63018875106f219c41b4dbb8dfe134c2aa4db98dfe057c1cb4db790e621c26dac4df09c200b26d9c655047217426d8c6e70e7536be033806d061d) (ReplayFast.packedGroup 6 0x3e5e3298f969fdf1b4c2d54fed8bfa15527f5c6110756062c1d14fe98c461c32512c6cb0d9228927f3c52d09f53f962968e809fc7371c7224fe1844616b27efc18707513f7618d83a49fb720a43944f4d9e9a3c727ecc27f074d3d367a684fa9faf057c1cd86011d293f560d181a7193d17b62f6870c9fa71b0c3648acc9fa31d6c4314e879d0e07ba7e7c07100da1542732c4d11cc93f363618f2e9f97185415c485f8c0a182c42f4fc98d561ac439b861107453f1e32c827910bd3f161d086169f87054c7e0c55100d607ea7dfc5f50e493ef603384cc9f770c6c1a44f53877e3d4a7dccca7035230fa156c2ad0c2d3d962688f649f6f041c1278fb58ef21d4a7d9c2230c6616ca7d8c6c91e5e389c6f94faf8cb6185a7d6c6df0a561ca46ea85969f570c6c35f4fa98d9214ac3888fa790ca165a7d2c7e10fee212c276832f0de93e8e21a824f0fe71fcc25e4fa1903621ec3944f9f8dae1b0c7c54f9d90ea1d343864f9b84e638527ccc21905693e062698f809f2f107c24f4f958d921b7c2958f939f0e165a7c8c3f508193e3e37186510e693e362e985c89f17371c2aa85f10bf21c3471887249f131b344254f818d92219c6e3855510ea3e027c3c82310421d346db8f858e1a17ac3924f839b6e15547c0c5f90e493dfe2e9840f0b913df640d85569ef738c43874205840a0892400c80110d93c7e78f886c9ef3068c27d4f77834632827bacc27188e1bbc6204f7390da1c327b8c4e718e13dbe40d887b1d1d3db672785549ed71b247974f698a56367a7b3c4010faa01527b2c52d09f13d8e04784a29ec3200c4294d039a16340c27b8c8a9ebf1bf41e983131c6e3d7642488749eb7206c3544f358c5e3cd27acc08b01793d5e3a688549eab05542a84f5384e60ea27a8c52b1d3b219c74e4f4f87760ea27a6c807102d3d2e3db87549e9309143ab4f4784f20e8a7a2cf3d0ab13d0e6888d0b0dde33ca7a0c7550f6e0be2778cef11be53cfe11183469c5738ac6d64f3d9c4e1c3a79dc6230e1d219e727874d10cd1d263a4876e9e73047479bc7830e953cd636785aa9e670c4c1cd4f319bca165a797c6210e193cb63618f2b8c423c74794ce270e193c9e32b8e769e4b14c46d44f238a6e164a790c5070a9d3c7e3a785929e3b135c78dc44f0aa93be660981ab17ed3bc62748ee78fc2205a76ec6c50a6e1bc275fc44f0ab13abe3aa87b705f53aa63108e5a9d4f18dc1844e978a621bc273ec26d0735395613085e89ca7195c39a4d9b900e13e2250c60f094134ce69985b71b3538ae6b286ef1b5138961f884209c33206c2aa42c5858a180a6fcc52d0de137ce2278dba897f011c25f4dd7805e3bc22aec7010ab9374e3848df89b870f3c6e14dc98df6374a6dac26b1e35023e024808e90e73b4475348678df63aa2430c7071b6917be2f78df290bf1c1473e48598e02375a42bc7051df121463828e52909f1c046e4484d80863862423c59d1dcd21160268edc9087097c75f483b8dfa389241ac7011d5d20b637f8e96905718e4715481f8e0a39522dec59d0b790e5e3808396820f00c408345b98b3a16e2108c0330421084e0198212841f00cc1074403806a100a200c0350801101601a8404813300bc04c409b805e026a04ec02f01390476021811c8237010c08d411f8086047a08cc0430231042e018810a8157010405540af808202ba056c041015902c602080b084570114115410d80620432203c035080d08b6022822c821300c40844413808e104a208c04708211ca637e87288b7716742dd47fb90ce1fea3adc8730eb5200e439882c8feb21cc40147df90761f7a3d0c83b0f411d9e41d87668f6b20ec3da477390761dca3f3c83b0fe91f9641d87e68023214400847dd90a21f723d3c8510f4d1e1e42887868ef721443bd47d790a21f923d6c7d70f5920264158808900320ac4004603908a180a040c84501011ff642288428fef216442b47b990b21ee23f0c8590ff91f563ea87e08fd71f543fb47e98faa1fa23edc81f10691f4e40f87d28f6f207c3db47a9903e1ea23d1c81f0f451d2643087488f4b21843ed478f90c21e3a3a3c85f0e8d1d7e42f87a48d53213c354475d909a1aa23adc8470d5111563f5845481031d7c04040558eba01523aac75b00a91d4e3aa80548e971d4c02a40118e9600423a4c749002120561e9815f072a1a9c37e83970c021a842fd8e3710ea219c40a855a87271c041c9439b8e020e6a1cac70107290e6638083988e1b1bec38647138df61c4a2acc6ff0ab1155637f85548aaf1bfc2ab455b8dfe156a6cbc62d1b2d3bbe3828eee9e0f13047834f038c563c0a736c6391cd937163848dc49d4b1c247524ead84de3ab273dc7051cf539de3828e769c27012c7094e238072388a723c2731c8d390e3838e429c2b1c2470a423b809a08ea210c04f08411ce638287388e6f1c1439b47358e0a1cd239dc7050e7536c63828db087571c241d5456f8e0e15ba095c04b025502f602480bc814b00dc05241138072044a112c03b0449103601e840c87471c241d143a58e120e921d3c709074d0ea638483a89b9f1bec6e747218e061c82529c6fb14a53bd63168ef49e370ecc0af8dfb1b713c66144828517251d1e3a38010897f109c25f408f817a023404786168f871f0c43988530de13c5e55689f305de270278ac42107f2)) (q (ReplayFast.packedGroup 6 0x27f434682630c2e0b6c0468355009e271483a82710e5a41dc82d472d8c9a130431584571f3a127c25289fd0d1a098c30b908b108e0b6c13385d30e5a27144eb83e9070e02cc70049d7879a0de439e83e513ae2a9c51e8a5b076626ea52dc6c321061c424ebcaef14b62bf44eb8db51345211e16d8457108d422e32684c10c5627f42ef868ca11326fc1d98a40a10f17ac71b4df19be2213a841c86910c61fdc6f486f320e71a841c949fd8c9a130422b8f9d094a18ac34190850c2e27f4240864d0982115c25280d9093e18ac1ab908320e63892842c7030e0a1cfa841c35706a63bb2840c0ef02310d060a68341071141fe03f80ac9a8310cc2168d40a0fb1e1c08c507b8dd6174283cc64704da1c9a396c4c108ae193439684a3093e0774399862b20521a3483c87030e7d41e613181dd0e6601244e28617011a0b6c05e83e900ce0d5c1a7839d07420e243698ff30d7e157c2c7502981b20b54774808e9fa701a403383889f3b1ccc82d49fd84be40a219dce25009e10fc369833a8e5b013c2da84570c5613043268fd30d1a174c131843f1f3a129482d87050e7a1cb430b808d05b641dc36989fd1c4a0cee78a833b0b6527f61aa808d05b641dc369804f081e115c4e283790a4241d4267907904061b642d983ff13fa1b0c379885b10aa20cc3a685b90bd61c324feca7b0db21b14379885b10aa20cc3fd85b909d2191429b89fca0f302343828457138a0f3435786bd09b23c44789827107ca262c52089bf156236d4549507787120f9403380bca0eb3c442904847811a184c1a78357009e27141ec80bd00ce03541c484810da63c4c71248318dba396441888469f3b1ccc39f86cf0e060d5c1a78e031f393f4e2da84c10c56115c4e2864d0d0641d406c80df06ae1294240834f0e66389439f87170e063f4a83ac6830b6a18ac260864d20b6115c38287330e5a129416a90731c4a120404183e50179389621c8e24a0e7097c0278457138a105403981470a421abc35e8fd2a0e31fdc43b506f83fe083a82dc5770e7d40a614b8a249fa7013c2d68e030c2e1afc10184a5011a3c427cec703009e1c5c78a4a2585aa036418349c5807a00dc2404081810215cc2ba856320b627145568a251f3a218c6db904120513e767978a66938b0cac18d83bb075209e455689c51fa63e74814505ba0b62aba836c7090642376a835ce310e2541261909048a0d3134427650678ca608dc2e85065820e418e3bc8784a0c3191c71b505f835e303282ec5751521416e2c08080a0b30c841b850398a5640e4732505784f2400282ac2491c3d02060408a90a0a71b0c38850518d923cea827c32107b60e92826c7670ef9412e033830ca0930f5c13c83aaa08f0fe42714acd9c3e2b327e3c6d70e512b861ef8fc6959b20442a04abd959a2af429b8ae0959b14c42958acca08b3c4c1d150438c6e0f04390504186420f5c7fd503f8dbe1ca281ec23906ed40ee07c812aa073165c3fa8820a06f1a7c2fc85549ff709e47fd8f46a06b09cc1df83a2a06721ec436872b0e5217ac34a870ca05b1b9c1ed8736a05709b46dc501b87a628fa040d02d2036206c43d8081155e154c0d0902b0b1d406e80d8a76a0573a3c815503186421afa80dcdf3203540b65568081155e154c0d0858f205a29da817c6d71fe940b67c088670dba21d4815caa3083e36cc814cfc913dd409e40e881b10e221ec80e50258ca61ba420f85c8a0471b5c80f50218c020e6a80fc3d50e5140761e9872b200f1ca42fd86a107353f261ea8f8c9f6f0ec44274f8d8c8e1caa484c6c90e212416368872090bf3f2442f87208103401c51f815f0102155c2698a76810302045558a9b200e28fc48289090e5e1b9c37f88171cd2201c3fb88210b0e2a1426b85310db613e474085970b26103c213813103da29dc7db86c515463e34378501b8aee299a7dbc6c50fc213b43fb859d0db2212c7d286f50de20c5c7db501986f20dc2040c081200e2ab451f885113de29dc13683cf02be134c2ab881d10e236e41d68df690a31b9c32c8850a02f1b644255015864608ea42cc3cf04da2162809c3cf04da2074438885881031c2c3a28080a02309bc15c500f84de0b9a806c6d30d7d402e13786168103401c3738a3f010202a632b87368103057c53b84d30aae39a4410881d10e2205c40387e110321b2448289090e16154c1e683e31b6a27bc4de826d1b7221641d886a1062e0c542c38a850af22a6c29584670c72028c22b84f909da13a4740812f07fe0fb408384810eee1df425587470ece165422980a90102032404e500982be0e62803d00706421b9c1ed8ed10e0a3fac4838aad14ee2a6c38d871709a60e941d18f13155605642a38a850d8a14dc2ab86db102e39a43f08807104215dc0c484e909f63c8c2cb8a6708d206ac5e6500786420f6c38585530af22a6c53b86c909a6219c411900710d2218c3f08e690aae36ec0ac844d074a0eac2c3819d0c162a142958ddd09d212ac1ff8480a00f1c4438683ad0c460e8c13989bc9fd70f6c19086e71fd61cda802c4d30aad400e32c83df0e752886111834c938b188451083bb063618643108623138a088c6e95001877638527ffc3bb1fb93ff618d8f131c293fee0c583aa9ff3113c74a4de39bc615627fbce5d0c2d3cfe3698f3e9feb1c3471887289fe73c4c1d44ff188ae) (ReplayFast.packedGroup 6 0x1e5c0f75181835e41fa3acc0310eb145fe1f685b7082507460e88f58a2fb0a9c184517b829240ea8bcc4870922185a8bbc4470999400e32b873a9e4f161c801449b8b0e3c9a24ac579031637da16bc4950936185a167c2cf05ae185a8bac1cf207545ce27b811aa2e303b419a8106a2df0524285812aa2db1d543e0837ca0ab00cc09a8043086e41528b5c13101de068c76c8118a2d3144c07e812a9bdf01ac6f74213847e07fc109516784c6096c2d640058fca387c00284109c3707c470d81089beb039c6fa50978882425a8b2c07f0155458e1e98978a2c312e470f515f88d2033404e515d866604e4083515b818202b28acc12f22af03ac08c515582aa454e2238550a2a30cdc837408381aa020c05e514f807600dc15d514d9c3e1bbc3df8382a29703248a4c0790131451e0a785509d6f07fc75b5145a28a1d4a850c7570ea61d943bc90a0a28b1de4086514381b20b54186514182aa10f42a8513f8c061f241cc513d80de01c41c4513b8236202c29f51398f261e0c08c51378262046a757c0cf1d5d44d605984a4a1371ccc3a1504b89ae155a7f0cec501313d2e18182630d15387622080e108ee13324a5c0e1209525063ab894a85eb3d2c17a493b85fa1a2a465c25304750e5640e88710729231e39e8e7a910705cc0b7802c90ff195c2c68db08b8f18fc36b8e368a371b4c7f040ff81fe05ea1b1c04317ee0d8c36980471872146c1b58c408a37388c5f38045183a0d6461383630b8e139c28d8c368b8f231c19a8c150b46311c37789408a37388c5f383630b42311c1b18045183a0d6461386ef1282232c2738335186e16a460a4363808e30e41b1836b8292143c21e854c86c7011460e836304aa095c613851b18810d8e0228c1d06ca0d8c1ac8c2686c70de449d8c13008a30740238c39161e21fc03580e5028a012c1b583631c3a145435f812b1e2a0fe427181c30b8e220622f84a490ff24ec60981451882011460e80471872012c58783630a2a426c0398881110614b443f509b9882011c61c843f0a3744d462345158a2a146c35f493b808a30740238c39161e24ec28a851b213544d63778910a26707cc4b2c7950ef2041a49dcc41226624ea4a5c79703e524ee620894b127614b44b25133808e30e42c88c3d09123112898ce132135388e0a18e22a25f0804112512d84a609842e7512b86421bac1b84327864e09f41d151298b6609742d551278c62102c2d9512581be039c2404dd58a6e1b5c6ea8596a24305dc22d9120a247447c1d4512182ee447c1d5445b8d7a116a88fc61504fa09fc430511d87b636c288dc45709823e5a86bd0d710a5446629b8e9c920b18a41de8904a22f214c37a51158dbe135c7c546939ef61c92348c6930c0a1a42889c14502554446713855aa21f1c347ab86f0a21b1b9c818510b8afa1cea420c8410cc9200e401886288b715bc232845aa213107c374851ca20f1b7c39251058e9a1c3a76ac7571da9440e31982b89ee336547b88da8a0631c2481851019b6e3a3a87fc73d0e4143f612c8306a1f71624094851e8f63032c17a80991d8a1ec287cc31f01ea0d3287bc0e7060d21063fb8840a1eb0c841d150f38bbe192434450f18c061d72877c81b10da1c4a876c7050dce428a875c63f0c3a12c433250e984d60e4a873c5d305da199a872c6eb0d7d438e1118633056943860a990df81ca07ea86ec31f021e0d2286dc2bd0572086413a802ca1b3045470850d79b6e1c9286ac6cb07621c3a6eacdd50e49434e71e87249fc318cc7f04ffd8e123ff2868c6c90e19433e26680db09514336163822a841f0cd410750cb81fa03ec35f50c988ae196c85947758fd21dd2863c65505c5042e075810aa18b18143078480a1870c9c13e83a8a183041c1be87c10efd42fe21283ed02121e0420050bd805e03343a54679819200bc02180eb0eb119b622484cd0cf219b430b50bb8686044a253c6d30b65128625084a6a17316446d447d588021dae3ea876aa16f01b42a750b581ce1332699cd331b55412e23d84cc9e0b01b482549cd8f0204224e4c6571e09271e4e485370a62271a4e4c9c90a562732859c63920151e063ea87809b5b198c6d650b183320aea52dc61b14b542be2158756a15b01c41864e2f8dda04a47178e60a1571bac32a82390b951ade304861505690dd61238033008604cc70f436d86ea1adc1b650a9827603ac27b811c8ae303542b850a781fe1afa852c0eb0211428e18c86bea143041c0058098a13f13d42a4509d86ba0d4435f509b86c61afa84cc0ed0211425e23a840ca12b1de408450938016026a848c75f0f351e8e3d1877ea11f1e0c08e4e8980ee3a22846cec50edd422e08390630235420e192802ca0ef107c26085e8815f01dc057505ba0fa1dc2744c0ad1d121dba7cec0ef02c6046c76dc7870f213a26762809a9c8338dc6dacdcb07252bbe22f85830add296e720870c93fb038c00349d7807a3a22007ce1f00aa1e243f4811d001e10424e2c7090e061cb676d8a1d13820ebc52145718106029219dd0850c9a130422b8f9d094a18ac30b82db093e27f4346826321160d5c04683550e5a15c439f90770676211e26c85208e5b193426084571f3a1294315861705b6127c4fe868d04c610fc845884706ae02343968e250842120401580a305011cb632684c10c56115c7ce849f094a))) (q (q (ReplayFast.packedGroup 6 0x1b6c6fc528f84aa0b82946c5fd10951b86370884aa517089c1bc836ea47b0c7491e528989a6190413687010c3a49ac938869d0d4a0e6a2ffc6510dc6172a1cdc701102e207442588710bfe0e6a943c10f24fd4a16380815f24e3113c938523d84e248f2941c3f524f94946928817aa50319641f18db0a4f7129c93d85aca4ff3ecc28d900d07ea49ea7f3c6db1fcd49f67d9851b24f711142065279805205ea93bd0a702f528863698a20a4eb01b40338306a4e7037c05252719c5a49aa64ac25f060d30ae64d81a9185530966778c251929346619b8d189f370ee47cd526f8baa199a1d3c279074d49b688f845b075149ae269844f0ab549a610e802c9e8f0f5c7a35267a496495c20643f387e610323f5c0550fd612ea932c6db0a5a1bd2931c04f083a00b27b1c6110c2a3d8a863c239218d40f6375903ca4c3134c2ad525f809601240f2525d81ce0c3a92dc3fb09c5496603580bc8b8744bc2e185aca4af492c0388445044a16b292ac169074d494e87a86111b613d8636c863d0baa16ec7b086f2a4a30094271524f81b20c3a926c1690755492e2d99129044949260b4904887570c841ec83aa9ce7196c7394f6da20e135c7b688749f3309c47cc5247828e04aa922c2390dd642ac1b785d306f21bca873c65505c6439c2e552438ba6199a920c2791c29448e0bb9122a47f03c40954e4d8d7a0c7c726856ea47b086410450678dd604a420f8f970a4e419c26e8e5ca47705a491cc31b1ea548de3168273056944fe13686450e0244fa74cc655215608e42e98e98a24f3dec43185fb224d48d613990f4a46709bc31686168abb057c39587290bf617e434f855ca463373c917ce311f9148b619083a89e8b113c7a2522b82d615ba3d6c7ad10dd3dee7bd8e36a453435474d8fb6a1d30c4c1d790e88007010c0014ff38e123fca822c70920893f163848fc4a4471bf49115095827642521a2c42506890cf60a6833c9c3704dc70d50c18272430283bc43f20ed3c4e3848f129e2b013c78a4dc38e02370a087c3c5021d1dae216876a800b0504002520b886e482a174c1af05d13b660778ed8a393031c8e451eb8dae47aa33cc1310cf13bc62698ef0870304d41c04ebd80963af28b8c13922e1489e063907ea2ff10c48bf5173826a45ca8a8c23f22a13d2e3168f4a9d130304744420f848e083a90ac0df242939562248e549e4f1b94793506f847e41ba85dc14d217543ce31390f2a0cf1bac83340af818202ba426c12f109921161298844903f192c40f48578dce215a1b1c04106c521fe1f2887e9f671b4c7d952258cb602ec17552238b3a36f472c4c25835230928fec3db21e93a8e18f91fc88b31164751816d0751488639e8df6a43f0bf4808521d90e221bc388521b83f207dc03951279bd20e4a087c6d3044620ac893827504e200b418f810f0699486621c85c8a42f17ac2f98e409d63097c758521584b20a8418751cf84b208923b5c0cd08d2101c3b5809c870313dc077811c801f072c32d8f58800b1bbc1c04003801e001400191cea427010c09a87569fdf3fbc1125211848a08460ff821080a71934186405180a6014404e876b0805483e30484a4a41b196c251520b849e48260a08756a40f03647ac52058c22185425447638ec6385a901cec523a948060d29164a3b703848ed4df584c237d2049c0930122185a8ffc0e5099939563428e54a3fb0c7401651fb87e2425a8fcc64d08ae18ac30b417982f200b28fbc621089e11aa75ec1451d793eae3848faaa3eb18ac22b8f0723e70b3c8f8c0d9011d416e29b86f50d3e13a271fce3f0cd10ba68c080ef20b5002e7658783015a002c08c42e185d2184417042cb8c820b2a8f7c3d91ffd47b643e872a9e8f0c847a351eb8d861a4a8f4c6490b91479e2c28738a3cb058c3c68776a2af03ac8ab50a5825e42928f1c5190255204670f88110a854786206843907e6127a8efcec52361477631385aca3b711dc05251d980da01a40fd51d78f1204628c4d1890841429e08090a6a3ab01dc060809aa3a70a6c30b51d187da46b28e7c789023908ae0ff822aa39b00d42168e1ea39710f4039518b805e0344098918aa39306cc056508f8212423c3bb51c78fd201528e2c43d02a63c828e1c76501364706233840c9daf01e40668ed723650af60a9855085670acc30582bca37f112c2a841f38b2207ca8ded05b22c94396013823b064a439284ac541212a20324b2c59112ca07d28ddc43f084146e60aa854d8896153289cd13903dd466e8cd8106a36f1aac1ae8348a01b0c64806443987e210e420651b5888615228d9c0cd08d2026a8d8c079013546be3728587200546b621384109db304c40d18ed9023546ae1318072a353054c06b81faa34f054c0fd51a58266093c8d1c119070246863e0878aa2af04bc08487770f06455a85fc469217d06de0db903aa2b701dc8ad519f8c4e1a2a8ced0cb0255466e3bc879503dd46661b083690d7d465e3ca81f4869f0d5c1a786be913b0974700489b913a226c039519584c60e228c9c4470a9d42be02390aea323005400d8072a31f004c00c8072a2f7073c8bd518d80ce01ac2a8518b8086068c7434345808e0fb47b3433d82260cf41a286bea313194c2e54089826e4262043c0870112185a8bdc50b22f5461e22381490a1615228c2c2c7015544be128912ea307) (ReplayFast.packedGroup 6 0x4992518c3b304d6188c7484a2f87a60ec41899217224e43524ccc5ef151a4c5c55045ef953e17bc4cc89d58dce0f6c9984999933217bc1ed83210dce1b145468a8109a6219c29686db100a215427d86f513a7045480c49998bde200e1ed91ae8bdf1b1440185ef079a0f8c51d8a9f13d626644278a1493332a7c37387050d8a2664540852d0b0215cc5318f2f10d21f843fb8df90ba64b4c80649998dce1c1426c900c8bdf200c4cc93090bdd274636d852d09a2201c3fb84f91efe37e24e7c6c509a214b436d8b1f109517be3628a3b153e479c5408a15130a134436d83b106264c2c4f583cf0bde48a24ccc80326121b9c3628a9f1502134436d90d910d223ee797857314c5200e37387050d8a200c4cc83cd07c628ec47d88fd153e27ac42792871429213e1d8884e933326648d786e70d8a28ec54f8a8d142a2a04269886707620c4c29686db100a215438884f90de221a420785d3257a4b7454c499f82be37ec815499d9c4e40124ccc8031332267239cc6e70e71267637386570e8a1cda4ccc6e706323b4431692c51ddd200e975899925fe46bc750887f25fe4bac3738a530d8a2674401822713a20de44cf861b13a621543a688670e1e29441d989ce93a71b1493292a315ad267e52b8a2f0626267a4e8c6c506de0db41888115133e186c4e884d310ce1c344028869202e3f9c56b49d194a2273c56a8ae90766414495e8868933f2bac26989d2933b294c57689d514b228c44cf8adb15ee134c13583af06261b843e3900890071b144018867100a20bc42a8fe5022a267418886a106e20de493286f315b2175456b499d89a61b144e9861b0b761c344e88a55133a218c1d9826b15eb37a480449d38d8a274c52b8af50766414480b88689fcb3f942dd92fd15ad3f9657a8ad90db23f9297fc3cd07c628ec4dc8a9f142a27ac31192289d431d14750513f879e48a2516c59d227d200e4e792ff145a200c6e752ff95d616ec57449998cae2662975c64b147626e454f8a8d133209ac1d99051142a218c1898de9201221fc4c24999947626e454f8a8d0766414443488631cd237a44cc89eb20564bfc4c2502b879e40aa4ccc6e725020f8c80292eb02be26629a0c1751ea5459e37684d9025215fc29050838afa4a0279fc323210510261e2831924fe3cfc7d9851b0c6649f436992690dd60e141c384090bd2007c039830522cd4cfe6bc8d7d0dde356a99ec6e50d7d20d674d88349fe749a47f952d3899e1abc36292d30c0a189c3a28734a667062c2b747398e724ccc39d533b82ea374299cc03b00720d3299bc6d121454cd60f1843d05794cc62c09002a2171b9488551e78b0a4cc48f353338c961d12984d3090afa4cc63a2864b1b6148fe0a1923ea433192490c4e478c6e391c34185aca65f05fc0f24e4b9c9637ca278c63309e14cb62ef90249bc30f846f052198bbe48642d5532b82be409c2ab532987c20bf432780bb201d4c9e40d8df29fdb212c7278feca64b0f0c73853239b6e171a990c6eb1dd94c7e0ba9048a63b342c65481a319a94c6e1f08e10a43b0eec7a3484fa43a213a73ac64f1ce94c666bc8d6d09ce31928f7c16923dd4c5e36b8f80a467193c919531588861542989c6af0a4d4c461298306a61f47d4781530d82ea3ffa97ac58525e94c2e2c09280a6131b942be8738a15b01ac85653079a164c1662081a91951394e2c08e52a3cf1b9c1f291e68b17162c39c4e778afa39da981c6e70e6d4c0637383e51ddd4bfe37383e50b1a1cea97ec52d0db63a026b3c7331acd43663fb88070a5a49941bc90d909f526662c6858713314bae3fb88070a5a1b6c97552fb8f9a401297cc4c125ef115c2404e6b85fa09bc73552eb9d02499408a92eaa5eb0f946d852f387ca4bc62c58db0a5df057c93552ed878248d2975c3791c214ba632b911ca54f03ac09792a69e6f3cdc08d43df877a0f7a973c37925a93cc67989004a5cb0f0c7a352e387864b8613991fca5bf0c64088838706914b7632885c8a01718dc80543e78dca19641f352db899e4a6296cc6cf0c5e16ca1f3c58b07cd49a601e803b0b653fce934927a87bf0f7c920421d9f560c6c26d8ff324f605c410e8f108a3b1b9428e52d787fe492a6f2cde51be50f9e1f3873aa5ab1b143f087f70df21bd42e9869f25a73ae42d54f55a27a3d52968c4d11fcd040e09384dd02054b3e2ef90aaa02f167480b52cd8c4e1a346eccdd90b594b2e2968df91d874adc2744a218dda3b0a278c223094e13c451052c98dda3c4a963c1471d194b1628d868322cd4b0e0b48ffea58310e42d54e4d863a393295fc3c51e7d4af636486fb21cf13443704235846a439a95dc63109013d3e18d8f4ea573196c25252b78ba60ffc2d552b5809a013c2e8526f8c7a49ba959c5d51bf111b6227846ca56305d491c52af84020dca956c201047516ee31e85d50db216ea955c6330b5d12d625a80c90cd217e4236446f806a00bc2374ecd9d9a07c2954c6310b554a9e8328118a54b03b4083513381da04dc89952a38baa1b6437952a18c6216ba94fc3db24a51b862ce86e0a53b117c739529b87c240f294cc10509d94a5e26c86bea2cf0f143698fb30a36088c5108f3f22ce111415980a11c1d37e63628df88b9f1bac2e752958c020e5a932c6c524c94a4e32d845f0c2d4a4611c836e89e30ffc08284f09bf3)) (q (ReplayFast.packedGroup 6 0x106413d8f3e8da302ec32d80e501c61b4299bc41509414cd624f84a30176163a998c68d0d2218a439f4eb7847e3ada98bc0770155014e06c805323e13b1e7639158a623353c62f84e71a854c2628684a0a5ff00940119266a5fb134c27452f98ba616ba7adc6ff1e3a135c7ad4e7f8982193473f4faf84f23eba975c7fd0f91376631388fb0bbe376296ec0eb0eb14b4e22786028b9738d489785caa5970ec450f455d87a6157273ac7091ce94b063819336a5271c1c9494005849e00128e4c07f2391162e372858aa57b18ac97c500b8e06402a94ec58325393e963638fa48cd7187425887ed0ffa11b4144866aa56f04dc3ac52a38dd22bda946c4c1093d4a2e1689310896b033c25a52899c9e20b289dc5370d8a212489d528790423c8a935c7e10fee28ba92ac62f24d1494e2ef85ae9bd702ec6f548418c7a17544205245a3ce205a918c63d0cc9485e05182b2a3cf18bc36785370d8a1f843fb8ec2a38f0ffc2e98f349083210476e51679432276417789aaa2771d6c42a87f91d873b0c76e508b81d6422a893c26d07253f963748fe4a2074294632501994c614dc52e4ac18f8a393c80c493b8a622b02327c62d0c9e24ea878c64d0945438e3518f1aa1b312c430e8668a10f18fc33250799f0e164a56bc85510a61d346db8ad69fef19347fb5021826a44ea80cd0210ab5405e380826b0c3e180a755c7031d55403e25885928b9b19242e64ff38cb6403a40ac5310b25157640a8dcb0ab93fb630a82e49fcf1a8c2ad4fe5883e149a2f0c26f05c9105e2f086e90c92105c2e44fd184e6440a517c6c5145d3dfe13983069edf1b4c7f94ee784da1c52755c65b20153a86268884a9c83006c7204e918c5a1a2a38ac715072523ee32488fa9c97498c2e8470d8c361c32720c059022538b62ce86451c5938a620c83fc8b871aac2e145cd8c4e177c2e64e278aa2148a6cdd1c72359173696085cc963f05248df4af78c521b3c90c423584ee08d247dc62711f52bb613790e295d709e4574c3c324a92b667b7883a8b7317542dc4ad58dae20e2546c63f220d295e37f872510ee3fb443a4a2f89a24b2a4e9c7f70fc21b1427992b70de1266639e88568dc30f44323826d1c810e4626c906c822f274c1c886e10dae045c51d83c31e8e4c944f58985203e21d47278df31331274e56a811687230e442ba8116939f212c40b85548f4b13b477385548da339cc204c61505cd0e4654686e10dae045c1c8863f0aee392c5314391951a134c37086d7022e1b1454d86290aee298c227839107920f1c38e89b9142a09ac312831308122a64375921888131bf43d24391951a045c2bb8a63089e134c37086fd0d8a0e4450a83130812151c540852d0aaa205c3f087f7139e13b419992648813045c37086d7153618a42bb8a630dda1b3c90c8a990c86392a1c8ca8d022e15dc531844f15361b841c88a811eda191c32189eb259e2a621c8c117153618a436886c50dc21b5c546857714c6113c26987030dda0e4453186fd081248644dc8a9904d618943d2c59d0c8643c21c8c6ed022e2a6c31486d10dc22a342bb87030d4a298c22786fd081248644dc8a9904d618943219223072249c2370caa110fe045c4c286e1079a0f8c3d289eb13a62a0456a86db09a21b140af839b062628542bb83c714c64a249108a9a8737057c380885907361f1c946855a8e431b441e3872093a71b841f189eb0f4a045c56a83cd130a1b140af881f145e2a6a40fc73d09351b864c286e7022e1b8440f8a3b06420f0c827857524a6056454684d30b0e2a044e988170aad207e4f5881f153626143628a5715ab15d45464a57879e057c517d289133315dc53146e18dce045c40f8a9b0cb246bc54086e126622a32370c6db09a2045c9728a3b0e021c0c0af8999142a0c4c37087c7102e156c300844d2012402c1d789b88dc3134436289d10dc22a624ccc1170d8a15dc18c8a6324d6205c3fb88191066491454c85bb25164a8a47dc5df0d1520d61d9883520a11e961ed8a3a81531b9c0544117822e2a7a08fcec7023d17be6cd88768aff06046e841178bde1b144cc857f079a045c1eb8aa113d61b5c3d241178afe17bc08b86c515421b5c47d83cd1476261450a83e107620c4c4f5921720f123ee36b86c5147628bc50a47bb8c220ae208bc57f133217bc3628aa10dae045c1e6898507c227ac3d2c6471c6e21d43a688fa822f17bc2bf8aa10dae0cac1e686c50f4a1ca443b88750fc2201c3fb874d24ca37e479781168f4b26643838a8109b213be376900c822f093c36d852d09a21b147f384f91d56045c215837d21821eec27787a507da100a2bfc99914ae15fc986832102ea4d0450a89b92092188c1da89eb14b3191c8f545ab8c4e16aa2bfcad50afe151c52b86d7133217bc52c8a8109a214b456c4adb8d7a3cfc231856e95b31bec3628a3b0e7e2614595816b0ae6335453183911fa23cba52cc57f0bde296256bd0870e1929662a3873f14b22a0256aca5713322b54190817526823ffc82489b9142a48c44f54ad58afe295c2f7854714761cfc54083d314b314b46c4457f93324cec2bf446582e611942b7457f933215fc52b86d70d8a28ec52c89848aff38a42bf916702d604a499a4a598dda13643838a2f201a285252bc5ef1541295612790c094a318b415c49d389a2201c3fb8fe713a6) (ReplayFast.packedGroup 6 0xf8c94090ab1b6608e43418af892633f347f488a2807324e49c086c510d221b43fb874f0b2e07a401c831927360de493286f50af21b642be894c807300e401b83cb033d24a64839427022e509c01b803d00c60194494881710d24d944a985e924aa4a046d9930b0912257c2698df30aaa24c422692ba92a7509c494886926ca00ec01e90ab12a618642d74953a4aa018c032896d0db22104a0f84b1126124a6a1387f7125224b636c85d51db924a629b86c5125224b42e990ab24aa25b2496c3e325023a5c37c837911fe36cc11c836d24aa14644a9492987c64a0429b86c50c364344436874f0b2612c44968e970df20de4a148db304724a441b692690a3218c449454298b0e2532496c06300ca174c855941f1259509e032806100c6017c47354258ba616c238ac6230e29508e03b80c1211a4c5aa0fc03b007a18c4a0f5421806e00f495e541f8bd216ba7abcf571bf14d669c09358a52f1bb43698319252d49563679254a6731b4c18c9338a83b013402586bd0d6a0dda3f4c04d0092185430782ea80ab0fb402a87e9213e10423d1c2d30619083e10787a322e13d0633184351e81506e0d99164a83327d4a0bc3d313b944e60d1813122713a161258e84a82b409451e4ad78dae1b2456b86f2a827139c8ab541183ae0b5405e540f87da1042a06c1a91d11502e0648089281341348d85407884e387a8cbc42b1c3d04360868779232d4f7606c93dca80b477c3a9540381da1d6229fc43309763ad429f5401834a489a9ffc04708523b529fed3bb14e54fee0d28ecd24014fe60ee849ea7ef1a1c3a253f5849643029f9c71b0e89408607790209c1f098c707508b825e422a96ec12f25b94f060a293c0a41310a490453f187661c3a0dbc145036d42368468098a7df032476c53ed8096013c29153eb81de046a9e8c78327a14f1607893c4a7d3053c8a953e78a7e4e042a153e585a602f29f1c079019602629f0c8550de14f7e03b8098a7bb0b540e853d781da4f5a9edc1bf03f54f6602282450ea54f5e09b8106a0df0a2c837471584d61c529eac0c3015702ac9e9cecb27a31e4c0f753c3a7862aba408c4f710214f3e0ea83a8a79b071400353cb956a4f269658a4484af095c11d42fb8496033c17d53c7866a43029e2c1d922dd3a160678e8486730c4c1d88338a78727d417789c2a78307040fd4ffd8da64ce47fe53bf81924ef609b81ee958f045c5634eb3888e3aca9ddc11715394eae4f482ef136d483e302920e9273045c49c51e182d20f641908129074a065c9d54445888a478288bc6d70d8a4e047c191169bb73cfc6ed53b989ae3e7a9d3c45f274d4ede32b845709514ed67478a3c9d171934027804908ae3a2a739c6510dc64ad2731ce731cc54ece21e8447093d37ae73993a51bd5227601d889ca7631bb419186be9c8705ac72153af82ea374454253ad859e023a473c8e711d601ca9d5c58903c5472e02791caa753051c8ba5295a52a37f22a2c80f0a89488e1d9826b07a21c9e323872695d7190c135862524450f761ee8aeaa20344044314fd9817a3d647ec4c33834a30ca9d3c65709514ae622b92b8a74b10ec2104ea18d9a3a8271bc6df1c6d4e8e34d870e9f13134c7c44db588c202dc25447278e4e4e8c34d8db4a74738dc34a8726a743186c387539f993a06a461646939cd236dc2ac85570bf21a7c71b42c98dbe1a4a162c2c905893e867d08558a52f1c1c94b539d8cba1d0a57cc49905c12b9e9c08af90a562b9a9cdc6d3007600e41a5539982d23d3a9cbc44f106d4e5638d8d38a51b115c9465393984e325c0d48cf2a72315cc51c4eb7808a3ada9c7c49b14fd485e1e29216a71b057c80486a70aad4e2e3a2849aa23f0e8488f4e978db63a5a9c4c3b31385487e316921e83d707ac0f6916ca70f080c1405109833a12027b2c6db1ec93f9608b8a5c963f40948848b1f1fc94e16326849e85230a44065828c851f4e142cc80cf01920a3a9c2c0d3019a0a3a7c1ce691f054e0e37a93818a6e045a9bfc419093d3a1609e81f51d0a0df29bec3cd07aa415c4f244fd8a6213f29bdc64726f541a62959068a6f70f44395537984d60f4c1cb50738e561ca42fd9072a6ef01bc0fd537589a24dd2832c0eb025e41929bac52b09d14dce2958ae4a6e31b7c7c0536f8c7e1caa165c26905de0b2a9b6c52b1a9d4dae076919b826e466a9b4c58126cd370e7348de91b854d9e22f856ea6cb186c8684a558d4e1a8418b84ed1dba295437a52918d621aac948467b8cf6185a9b1c031006a13ca9b0c99d21a14d7e20c85269eaf3d5c7b54eff9dfe1dda9aec62b1ce94d6e2858546a6b31b6430d85d5221d4d5e93a8e9ea6ab0ecc8f5535395aa4d462588de69f271b2429b86d71f254d3e32b849ea69b10f421042e3846609dc171534b9e82092c12686f29e53188434f86951e523c6a819ce3b20661ca440d869f1e3521964328598a693024c93b534781c60c3a722c8291c8a3f6c395881b0d2a17ac7b95345811605ea8d5c4492355433e62281a9195938be31f8f6c9bc3117c6f5484382d62bba39cc3e50e711b4622090ce8a4305ac6e844158e56219c43a42e7840e0dca0f2c1290dda162432d80bb07c237840f286d11c5e08cc117934320ea43ec2908091082a1af4173884306e14d0e0a98073087a111c2504e2f87c216247178e61244a)))) (q (q (q (ReplayFast.packedGroup 6 0x347286ac7052679079600981e48ca31964328823a9df33be40da81ad1915416e0998118896b187425a4997808e265a7c4c6ff1f1123360a888cca0a303bc89c5043808e48227fec31b1ff93ade0198eb69c4f184c7134179812205e27d7c7091f5d40d61ea941686731b2c19c50278c464fc280ac0d727992d463678b50946304bc5184fbb81da45727dbc425281d019623080649f570364a084c6187ae3182115c23f0455211e2be88469bc3160c6f0468b8e7a1a2a7bdc0c3240138a626d8e289ec716049d34f4581824c5a081c32502053cf636992de9def1b4c7dd4eeb8da63eaa76fc6d321b93b2636990ec868f1b4c1a3434d8da60d321a4c6d306910cf635686af0d560cf21cdc3cf0735210636c88409d831b7c7bc4e478c4e4b12713c60b1ec5366e37f927097b719348fa4bd78d8a416a427c6cb109d2f56313921896a3391c8214b378da649ea1a2c03506892b1636990f894b7004c22582611d8128c60758106933745a4898499781a2501a4c9c993131925964b28d0e932725ec1d9897492cb362c0d68c44927f1d343e2831321aa17cc1c9492586ee0dbc07e9246877b0ef47a3491f82be409c74a491780b2013c025805d0d561abc713490f8c0a18242514907827e04f437a48ff80b2015c0fd48efa6ca38c45464179802609f40bc42cf859e014a473c64d261d23563848457098218ac326911b083e39d445884a2841f07fc10748d3893a125c30b434b8da60d2a466cfd303f5231676493e69187230c9c08a9d0a56266a461c995132614c44cb48bf8da6388a45cc14722d24272459c8b317b610a45ea48b3884e10cc5eb48b1893a47c2457c28927c522a600991aa914700bca02489f8346046a437c0c327f500363b987e5015a0034208440587da10942024845805e03043a547c3829e4c52054c0a90b1d1cde02385390a56366a30cc36d202a0dc22d8c0131bea1a146d7455b8d861b2456244f3819246c2275c031005e2d42253c4b11e3a39a44108814863f04ec068896481731b4c18f834c812b04d408d406584f602e404a406389e61a6427540618f9621c440d886f0ab617c4389405f86e221141b9403d8026012c76f403b8d923cf4930401380be2334009803d1f66004c01d803d094e227c03089170766508448b80130da6243c31386c3120e1c3c32082ef0b6221aa030c013007600f430c84a680bf3bdc009403783522cda00bc6150901004e01b891f002e241c48b805f117e004c454861b079a48a41ed88cc80bf195c3738737002e49543a24017917e00dc48f806300c20e24009805f002e00ec01e8065122e1b2c454890f1146174c31390510b66239c11d88ff0d561ac436c888906de23341e68fb727021f0a451c03b007a3d12444c6e707b63baa393cd3d17520a2c68b46e186420dda345c6290c961a2a2d8c7fd007600f493485b10c32490a360c337066a2eaa1d5c3130dc100de01b8916856f0cd462f4037a8420eac15b88a30c7e00dc1778a5b0ba600ec01e92a0806f228c32e83ab116200dc44f42b78d824a4201bc01300be00dc01d80630c7209cc18682b68757228c3939421115e0f54a1383210d920f3431f803b007a40d4444889f02d20bbc1d58a5b0c164be2457c8a3116622bc49f85c7a71a171a457c8af277522ce36186c9127d1c9e00988a91146186c39388b307a2453a459c8b311aa3dac4318de91ef61c9e451861b26720eb446683d10e4d22ce451861b11a60f443939229075a4ce446148af914618fc45988af116328c4451861b002622c446a83d10e4e48a41d69339118922ce30d803b007a21e443a87fd0e9a4d9449284b11e5e19943609424915f228c30d863f00262a3447788af116222cc2588f6b10d61ff433285d300263a3c81288b891df228c54688ef1f92478444452538dae1bd28a7d229117d1c9e13687269147228ca1350518c4e494a594cb291f49228e48388a314613dee4669429117d28c63648013121e22a446686d714620f4444f906110ea1f147db88bf078a4ce2451c32111464ce49cd83b9075a0de43648013121e22a444f86d70c8e188c8288f7b10d20f543fb888924ca478447748a3921e22fca158f6b1b9e227c4518273229e0eb4484542b8dae004c454803b007a21a443187f71b6e407c44491e111de37e431392f8a8530f447db5253807600f49295421802622a2451c62b0c5a228a77bc6d31ded507e36486211e7a37ca9d0c839271b38c438652dd9bd236dc1e99072a577315c634859118d94a4601d803d0c6216ca912c63f0ccd417e13c83d7218d3bd625592f6917b010c96e4013802622f44318db71d1e22f44318db720be4b3c47f48bd922e3bd4311890f0d861c3c1d68f47267222f282fc013121e2b544834f458c4e16ba77ac89f1dea241c1378013122e243c3618037007600f431f861b0c660adc8a782ed075a4e8443587fd25f2199a48bd255122d22f66e7870f076622f2644c44f1ed932160218f3898c309e482483211cce08e4375922510e52be634f883892db189c2d9495f8a621b6c37a49538c361c4a4a6ce950c024e3249cc6211e8924c60d78c88925332cc82f8c84872b062c6e84039872a155a00ac13d18c1004e48f803920820054009887f261605ea423c6e5108d00e6428890f208224a4a13873d1dea4a0449c9421122e1b1401c89309273) (ReplayFast.packedGroup 6 0x3b5e0a991b49a6b010c0698f389a5310b476b47d5885a0fb43ea4d278e661cfa3bad2270eea3eda691c2a124e5301e0228041180d34866788d21049a09046934d2199e234841228d3499e3090c127824b1a45339669482411a6d337e122824f19bd28ae672824319e128260e091128f031e0420249db941228ac1e889da8fa74a941c7877f0fa60eda88bc12f22b2378e8d0837c99670c8488d4c7789a6445a5fec4d3157d2fd66f18e0297e331dc65981a917f92fae5f881b3034e06c45f54bf1925206940d18bf092634fec49881a317e94fee65b89311821364e5f084691b254376123824b1a2d1c9e3938f199e3243729bfc6570b0e4dfa9f8c9cf14ad4f8e22084cc920f241c74353a3876609ac31193a30725247e227891ea79b18743fe87ed08d6471c33250a38da61bac85153c78d963aa29d3c15101ca22a29cdc26f244718cc30b50e38c46488a41bc6ff0962113c334883f1c9e438c41b40138092004a9c6d2810e854e0e14d820384060892810c0ef086640849c0880aa15f093c0188139215d491e09d813f0282314a8e4c57909c6496c0cc83f509010b5e14a82a705ad104e8e487750825428601890a09d8703e49234cb189a631d63628ec2926306944984bfb97f632c40d48c74a6a3009c0108280a66b14ac6f38a8c9bd714ac9a88a8c9bc3196c99a4aef88be378457783f91bd54d0e2c88cd0a67b03640394c5ba6722d7c0658c5aa67303340698b5298d731ac62c859118dd4c86025804d06d94c5e4108596a5f7057c97d9008a61f04a430c52f99bce4dba96fd0b91b49336665e8cd10cc63362143c287178531f663e81a9180542de03890b6a5a70b6c2438616a59317c434c8554a58b19344404e4587a6057c72252ad89b24352950c24b1da94a4621d8f14a243160c890527b8d8a4e0a798d3811e6137966f28f229fcf187c37f82690c820bbc334883f1c9e3f9c41b4fbd80de3ef2938cb891a0211a4683526d921e1a3a918c61d096248c2877c62121de3c72934d38d1519498e95a896aa4ab177c2d5412584720492921c07902c140fe0649050a06f097c12d82b2a00f18a4325873d0d113e8e07693c69efb03ac8ae4f4181824522789c02f0196387a405c1350a86202c04a4ecd819a46c2701c6d70e4933161d490c306523fda58fc1b3284524fe1d8893e95cb13642bd8b1e95bb15dc3a24ac981a21bd437889071f45273e2fc85f5139d1f568d984690fa92afe7be839e949f4c9c1cf4a4d873e1ca4395881b206d27fe18c834693c309347a049df8a16268e0e1923e8e3b072474f469381823b347a241258ca641ec20d80bb07c20bac13d82771e7e00b4092929a8c770f44830463584b20d1a1cfc635073e21ec7e38e59157e2b2439586471cce27e231ac87b207d0e7e43d8fc71cb221b431d87290e561b7c323871d10f61ca439586470dbe1b54349839f0c6a268c2bb8af693473f1c72c924313fe25ac56e815f03ca268a38eca0515f91a4e43d872910f61b7c9b78e5915461cac3238a851cce27ba31dc4150bd643421e0c3c714310e7e43683ad121218d40ac887b1f8e39643e590730e521cac36a86df0c760e7c4f08a3c873f3f1c2a990491f1a18ac1cf8a010e3a1c6c1e0439f9f1a3a2c31587090c8e2b94704871d073e3c4c4fd463b8c8e4dbc72c8aa3149e18ec4ef463589a621ec43685530d261fe48038635075a24245268f8d2082380c1df818b033a065c662872306123c5c3a08cbc998b1c2426092bd07fe47e41ce8cb3198a1644394869509d1380e31a9007078629321e0c3c10e12193422b84c11cfe3c0c130830701b2486c78384a323f20e7c7014f8d878615e2527cfc70e521cac36f83c315c9293643d8fc71cb228f4394872b0dbe2786526864713c118d6803887b1f8e3e347e3936f0e521cac36a86df0bd6191c9b0863513c229367338a4e8c77399c52646358c76191c5728f470e124ad492a86351c122aac26089fb0642478488d88d50e2e1a3a92acaf715552b963238a0595ca399c5024f8da00e21ec7c692439cb228f47a389fea00f21ec3e5900710f61caa914c14122d9444622791111e5d26569dd8994a26b13b437a810506f20d22761c5371d85423612892ac9f2f456c03b908c9e17131c89a45e3810e0292118c2310bc64c820b3c275013e059c7854db588921332336c6eb0ca64ad472b841f204a08dc6da8b1f0d723c442308f970952036c046808f0c6219b26dac1291b6a3c44293521b88ae449406c8e250945486637f92d2a0d7186c8358a8ca413190c883520196f62f8427b8bd89b931c4434d8dc89fdb3fb49064cdd8b4a33728faca33076228328f8c0ef036205828e5c2c31ef53ace8a883370f421df4518401380263aca8d5c0132435453e00991ca9bb7004c6ed511f8026447a89cc01326853fde0098ff69c97004c725512180264482891c01324d93cfe0098f3e95b7004c56d511b80264b2210ec013043943e600992629c9b004c72650678026419a876c01322453af60098ebc88b3004c22c410f8026043a751c0131d453ac60098eb09107004c4414df5802637d222dc01308b541d60099074a08b004c8224f1180263c42789c0131e2539260098e489cbb004c72e486180262182703c0131c0d38060098e00805b004c0164073802601ca86dc0130c5a436a86ecbc9050e)) (q (ReplayFast.packedGroup 6 0x424ca348bef17e637fc01b8507049a10c40004c09968a303c6048e889b5b123c24593132551198e32e93f31b5a0674a2c818b032e2e0433154598cba4fca006c84d001a1e22a18cec50f2a4efa849d473091e50c26ffcc7f034a51bc2478bf699b31e4c3ca87831d8a424c08d46639bfe13d4a2c8cd90cc63f8609880ef1fc14fbe9f7884d096251e275dc84d1d7646c244fc0ef113d2b6e2328adaa19f433c6874d1196fe2dec0d88bd097cb319c62881b1189d02ae6578d111aa62f940558c46a8b351646d6c50b1b594f8679f8370924b1af44924c2b985633da7e5c1451f95094e12993e0802b04dc00a493182b224c2785c64d1e15227e098889e908b0104422410b825e042a08ec12f02394dfe3739058a6b311749bf4c4d826e3132108c23f04214a36326928c8ca309443284e2988ba38a210ec3bb0439228e06488a2a0cf1b149ac49e181a62782725c6e91c9530062c4906688b3185422c4001805e1d5c3b2809b23aa01e40008c00856f345ca3b82b71a6d5066a0c9035079e2912a3dc5890942143c0f054799d7613ca1cecf910872149a173c049091645e4293839d0d7a3c4413882e6a6271aac98954779926422c62f54638a061282a04c589094148962158e8698133024a3181ee9d13304c7448b88a41b0334a044dad9b4a36b46a84e3d8c2a082472e44098cb610249064ce3808245b266dccb719de315c66d820f19c538e671c8e3d24493526a3b80d1019e3522a3bcce901a63412a3ac1750b1d0b9e1738280a1a7434c3345473a8de343aa38c0db1eb151be66b81a3195902ae09880aaa8db06245fd5417843616ca686c0c701a63082621cc431a194b4e969808ea143032c0668d4a8073134c01c4c1f983e33a25a2d4171689324619990a0983f307c648546586665192a35c1370262313aa34c93119ad4e7e9cf8cf8a8cf324c0d58d3ea4a3030c0648b4a8ad715ac928542da85a341a1fac3f509c551969538c92a8c71e4c3ca8ecb1d8a41fc2798b4aa8c325dc4bd898d109e25e2a2fc45724195176a2e8d52a82f033ca0b4663995e324c3318ca4a8bb34942db8d44a8b70a8495541638f1e058a4dcc9b9076a28521cdc4d7073551666ff8cd903465094a158663195d515e7bb8cb9191606c467f4f779eee332c0d58c7e9eef069c7bb53ad892e4eb2a2ac1a518692fe61258e8697e72fe40d281a317e52feea188bfb180a06a463f54539bde469a102c25d040932065fd8c09980a2dfc0558c7e97f706940d18bf697df2fec60481a503462fba604cc09035e3202a15d42b197937fe6ff8cea8ba3126416985d0a8a30b64047544f90ce208a7bcc8051ef132ae0188ed4988732ac6214085810a0292a26c28106460b9a00bc60b002d512e2b18578a89309c443054479d460d22a22c6db0db22a0aa13c05d00b215229f0c2d106193f2e0e18e9e8ca308043284cbb9922068c65d4efd854e3bf2710c2612679314e09e8e2098970a5c15486168f7718247e546058c0a1eea37cc6c710924f82156cc4b18a50a6614c82ac8def1bdc34a86f8a323509c4df518fa322463c0bd5443876a26c28e9ce5d094541661ed9058855f0abc8e95441829244f4094854ea87f00c4a1ec1371d0d50ee53584b1153d500e09b9402a497096c1c44c79804631e2741c29f0611320e2258e82970b18bc9254b5b806200d40178b5a97032e045c24c53990631240998c529703033c5c04b859702034c0658b84a4f3009493c53d3a7564f4c17789b1137e129c4da53d393ce278c25389f09e4310f4790513788ae128a5f4c58d010524a65f48928991b0a0463cc02702f531ce03f93d297ff4a0443f8082842b0abc14d82151cba185a5f6c04317d92fe65ff81a918f12fae0218c8c925324a45f58bf9036a31ca7f0d3d1226d312e09b8c4a823f04c408f81ee815701dc0d48e1701561e541778fe0a873024c016543782e200b2a1ac8451d9602ba646c047008a32325f6c04500822fb201bc1a3006d2df66108cbd035e324a59ecb3d16d606bc5be543399d630840d48c92a85733ac0d18c929dc73b8c8ad4ef99df230d467f81a9194145160189144998f093c8a64015a48e005263dcc7b0356331a66fc0d12855320e09c8137025e320a515ccdf14552fc65f88d24a7bf2f749ef8c3ca8530c641a6533d80924cf29ecd18f0149339e026807297e310d49ec4be997d62fc40d681ab17d1303e6108e8917512e065c080c901a22e8a5c0cb81019a339a5a2d429181203045c04b39968a303c06680c71671303e5c280c1181d2d1606480d101862d12a18ccb9182606bc645542f98fe3294a008bf6983f06a460f542d987a06a46524c4b827a04c462540d580920354039542b818630f28edc44123b550a606480c31679476e07091daa84f0bbc4f852b58caa4ad2a12ccd11a0e068c6525407826e501aa11c5e91ce601caa10c28901394d160e99344a8230134a085417818a032c59c411d81d60472655c1a919555046751802d04020d32a07c1a916ed501e09d812f190d4f4e9e980ac989b04c409f8c4ca3b7463c8ed5197808e465aa02c0c501962cfa9edc9b905de27aa086c137021946d606d93e2a29b10dc8a651a181c21332044c14501ae4f6a004c1370112500c3be80090fbe100288dc7830a9213d44265085909a418c8524f67806a3d9a79cd0851661) (ReplayFast.packedGroup 6 0x345665c8c13036633fa683c0ed23ca4f5a680c1a518e533ce383845f289230d2625c0df1896178a63dcfd518f530ee06880c3187533664bc898d076225ea668cb87281e2d22666ce4d069118ce3199416850f11248d04285850a346c1438d38998f0ccc9b54b9181a2414235dc6b30d760dc24fdc3d11cf9180e3648ccc85cb196c9cd407d84060b9203dc07d00f6180a142c285174a0a2c68a428585120a145c849f98282331a4fbc9f70a6e14ac4fd49f793f214c44fb4ccd8dae14dc83c4caf888210ec1fe4ca58d8640ba651c6d721ae1bca573cca314de14dc5434ad194263c745064ac395ce2b0c298852b15a1328e298852b14f1323e4d983b31469132e3e2874d2745132626584c900e531f63388c7c99173b6c08c4c8184e200b263fc7071cf131ce0618c7298fb19f4628c0e10bc5313e50983b5136d285654f8a3b076228525a2c671168930d63168e5e981f1824307868e9343193426089a11e053026984946297d70f4c5f54bef87c20db25f5d0e91b963f1a5ecc4d327e12e0663b8a348dc30c843708370969f055474646e182aa3f4c89e8e070dc12d1633e8616962f328c65785b7191d2c4663c927901f250e2587c44b088e1a32586c64d09512bae06780c9174d27261e7884e934b1bb498d49a1a3e6128a4cac87123d924c6024804f09411e9626987a48603113c57542ff85fe0c0403947a386060c140394751a1d226da398c3d314851ab638992c90e2113ae7478a6488e7440448444138dfa1b747ae8e8e86ef11cc34742ad88324a32153c9e907a23962152cf831041000632e8001054a0f2427542a580020a9439887a30a12127424b82a705a6142c1568efd0d760dda156c0010cba13aa153c65d1e0a3a0c85683091c420a9c3568efc854b1e8c2bd8507082626840c587a30af624c432e8731235e1d0428580010ea2104c28384f506120a0c152819b0af2119c15647a3831619743d180011ba215e42758f3921911e8e000865d13291cc600089310826197439885070b0e15ec3d182d51343517c2bc47319262104c000865d13421d0439889a520520b548be49a58cba104c49889a10e821cc44e488810af12686000865d09361e8c32d82d511024ae42bc49318002197449880bb132b42b44d0495388ae4422498c18b0826065ca3d47a386120efc1f4475182a63a7a275cdaf231a3a4c2a842ad97f62ce427582ad0ec22f649ef809d084e2d9c5bd800d16951c7e26c93328dd3069c6c546638c361d42209c65d0002111c85a8577132a438432e80010e3e46bc3a0893109560eb4209848f1df20bb429486631319104e32e8001088e42d44ca90e10e3e46bc49880e70956254c24586e90cba1d041d68413031651ca374c6e91cae44b43d14953a35e19743a0845700020eb477c89a50827104c17689531319269620f86530951265632e8001088e1c7c4988589132a02ec4d0cf050aa1265699781e68e3f24c432e8001088e42d4233871f22a601b46d781531e0a450c15290c916222c5c586940d161d1c7e32e8001088e42d422b87410e0a1cc438f8309059a11e430b49538c3638fc4a94931888e05242a8436f8d620dba356c6ad0b591c7e382849b0e623bf2331c61b0e2621ac43687fd0e9e19a42c9863f1341104e31f863d13490e760d18fe08003065c00042e7866a345a15bcd371926445c62f41e19f4e1c4a0dac427082500de01b80ab815606c40d98bf6815730140da8c7e806f30d465081af199500060c59459033a0784000844b228e46fc096815502920adc01b82e7284a02ac25893fc815702ac7bb83cd073912be7f28a9c873b126c6e88f8d17dd0b9e27a8995126212c45c040378cba112c8df806d0bd205240aa812d228e119c3188457015612042d082e7006e3dda173c4f517010ade32e8001089646fc03685e90dd205248c681e122ee41dc72b86530c620adc24785270d72514470442b78cba46348bb800108ce46fc5a28149025a198c6044037806e51ca0f0c19d03c10ab6a358ecb0f0650bc08d884d01de31420f0c1290002112c8a391bf03c2055409681a10cba13d46758c5919e62e24645884d0496010c156878908ce3c4c7de84af126107862c4865d0002112c8df806d0bd21ba40aa812d0252451c0f08b4f1f7a0e7420f8b5b019e068427a93130a4e13642bc871f078e0f2415689310b6644bc2578beb05ce3a1a0f0c65d0002112c8df806d0bd21ba40aa81290342451c27a8c93056e2c7465e8ba918be167c0f093ef1a952d3e00091bf02aa112c0949147169d2fce2138e8697b333348d88bd885cf092c67241e183c6078405b80bb05cd2d3e23382ad855a068427a8b4f19d62e2406584ea969f2d3c6498ba9197a03247f04b4f819e2fcc5a781ee97e7033c6278c7f16f650c48d84b4f8f261e0c426811b19b203bc5a74b81970224c427581ef0f261e543c18ec517e6313c66c8b6697e7213463f8ecd16f52fbe5308a6314da2974519815f17f924c65c08ca51a0e3f846684663a1263204a15435f926231f49fd4037806e14041af8e5689d731645c48cb91d76322a01cc15f007102ae15684eb1a0e33ac62c8cf3171232e46458ecd0496010c3b28d290ef634048b88cdc806f2c4c0d18b108003198ca2c865d088e4634266847508ce15440a4812d057a252c27a818b1b5a2d141b180ab1812))) (q (q (ReplayFast.packedGroup 6 0x41e652f8a5d27fa29a426886df250e41e48f38876a50f14b436288df11c2134436f865d0aea29849f993e11f0621745649286a7e714ac5c853f187864fbe3a18df6a7c3134c87653df87b24482997c26b06260ebc97d51078dae3f1c838d0711db9172e32485df0b951be636c86f89723206c3a788092096165c2c98b911d010c7618e932e8ce719cc30b45ef8dbe441c26b85eea7b7201c7604c8184ea32026aec4f71ab9443e361910ea79f28e451b8f2d14654ece51c83b3136d40a63119028a7134e2452253a3a54e31c2307c44b0c1e4eca726ce4d19ad4e6e32684a4a71b3f244f3537384e60efc7a9935f831229429a1c3b11425382e3168e0aa65f08641a3532387a227a257ac3bb1ded18061ea89e88a1b00b428680f1020500ee0af86c906260ec4387803b10c6180457a531b9f4a21a298bc5d30baa50525eac6cf0dd62f5288bc3ff25b109b613688590d4a48626b7d1171add20f6991883ca62751c48674dfd82be37f2984c61b210d3cce1368f329c6338c49b746958d2a1c328e4c64d0c1618548e4521b8c1618443444463804a00ac2318860a393301c25151a587aa27c24e7c62d04e6273a2dcc6d90c7a16e27dccfb91a111be62ce85d50df13f867f089b4996f1b5c3794c03a34a300c65b81b3182146966018cfca29b0f4c51a4d15879a34527ead32123492656323899495b71af456d4f978d0a3f5267dc09719f531560608f96934b04a44d2437f82660dfa492c6b5124930ce0a08c5488e310bc61943f388e20fca02ac03500a91cde2138736843b1b4c10e4d298282453241bc61d106d295e07b91c8918b04fc46245f78bee295a662c0311a51130e261921a939f1c2466245f78bee273a2e8c6530ba10dfe121837e9f47091c7d152c9a71a0c2295cc1391d250d0612f83408e2b0ecc38a52b5849648a28f9ce8b0af146ee46888c10762246a7f6c65b1fd943fe02e8057099943f615090fc97032e045224e838c5243fa56cc9f513ce27a456c89ec9c23076c91f4b8194722e045204d138dda40342898e108b8343c42e091bb1b59306e4c5938112fd306660790f0980f125c326848f23e61a3a3dfcd850b223622085d063021501060228041180e30642c88c1a8cf719bc33d43778c560ddc30b47b5849e090c1238d1285f31efc3da82f899cb3a0c6724d159a2a06b40d38c04a553193430b84850d1d44ae1b6912b04752f765ee8cd4a48f008c00c802104ea3fda907c6270d1d47b68729130968706bc5a145c19b5a170487851e58002151a8e7c6ed06e547362d282b2a36309148cb51a58dda4f828d0c0d12399467e9e783a2a323494467d8b88a2fb45f46a548af915e2f828becd451842350c3ba8cbc9de7182c77951778c9a483c34742e7856e0b9c62f50758b8a095a6b9c6ef234935ae018802f16a9148e35e85228c331bb430c4c4d886e10bc6b54c499ae635da158cc4d18910a7614e82b10c2d3aee8c88aaa9d6b00b4788935e8a1b147c02790748a0714342814c49a80e3aec09a8c48990b03ac6424015802a491c6768c55827204f462a4543886612ec75a8542a18b102c8624c17808a010460b4c6398c6355a8a3c5912041346e1388f108a8710cc2a14c6398c60cd468d512d961a38f410d8e5c8c0b09cc31b86050f76185a88bcd7709ee326a2a4c1550a91440602d805907124c82876cf83262d35ce6b9859119ed26561e88995224d438642789e89ca31bf432382691ca116ce31786cf087216ca86bc6d70d864e823f9c4270fe517f63fb8ac88beb17f42fa93cca16b3e9443b50ada7562a42173c2e71a6d424e024804f1619116e2c1845aa0f3299c56a8a68a0ef135c2698a6ea09b0bbc4f246458b3a191490c502f80561082814c6211361116e0bb845b21d93f960928a3c9fc30bbc4f344138b3a104a7ecc4a1087e183a7eacf051be93ed607e925a8de31b0c3784a498d921b0c52441258dd64ad40924df18e020c4c3668df09f1b086c8ee4f7f9c62414a37cc3130df13dde36486cb141d078e0ef848f03c5372e13c8f7e93f74f6c54d463b8c76372c4fd4f5d808250d24f5ca3b15420f444f5460f8c12183c34447b180ee0b043d84efda6424f8276dc0c105d13a9e81486291d4d3aee626940718a93a4e0188fb51f753a0e121824b1a4933ee92880c1182524ee49d853726e532367de90de8ad704042b54acf84b60db249dc93b159d2e36018802f16ad28a612d8224944f2d5c3608b8c812302446464a23944614dc2958a289447288c2988a26996b2a2451b83b11421323e6478a7a874f0e9c7ec4c8798f632d467d81b1190d382677b9279288d32e681b82b306860e225eed343197122be5c4859117b901f632d82030b3e234c03e47b184961ec23dbd2df1a1d1da67048cd485ef032c45782890ed21edc17b416581da3eec1c787770f1a059273cc5e70bca01ca72fc8e90a5623c2726c6e91a1d0fce22083f29c7f01e403f8b4a9c43121c33f867523e538266a78d791ac62f847048c6e999303b46644e099f7641344574dff81ca001a03ed12f00f90c3e782865b061d36d6326919e861f01b4073830f1e0a42cc7de4d9986320d22664c33327e930ce21884251b31300e60181a71865300e66481ad180536be07386851b6936b630586110d19041e09d81069a73348c1508023239d2ade298852b156d) (ReplayFast.packedGroup 6 0x1ec7438ceb02620d54649407b853a33ac5d4825b1a2e01a4038806d1c0e34940ff823d034234fc2a28c2100f6324c32fc1d91aa1178e2458d4480f7068411e806900e201b4703826304b6345c69281ff053a33ac5d48d3f0a8a30840648d53026201ec6a790550f1242042d4ccbd030b074c6a8407b82622ea406482631aa601a4038806d1c0e349412d823d030a317c03d81ee830b345c01980450f86350c2188e1f0ea61e243ce9081242232f40c287268a8b03246928077230a1dc43d390cc853b065c0578c9304b6345c034807100da381c6928d3d0322317c75981950e4d02fe0578c9301de03ac14e8cbc815f02bc0c08cbc815f0514044854503824f0486f8d4b0322317c58e91d906aa34dc09c8c2101ba2ea403b80bf006203b46a891690cbe02bc15f85e30eca46cc7a08d43032e34f4393915d0b4a16a43bc8d5323da2fc22f1c19118be178c2a2465f8322317c2a287710bc71dec2f1831e8a8b022461081811a7e32f40d9865f0a8a0c840cb83a48cbf32f469f838f063d15164bd81c31aa10dee3cb837b0a8917a612791968bc73eec24ac3551a6d11de06480c3175215c46104375830e32f21a8c19517510c7e0cb8d3c853b05f462f407ba2361e4a007c1e9001e50ac14c800f192607a4a1594331aa2061c62f80eb28ce062c69e8563053a06841a8848f1a960b8c3cd81a300860cf458d8b19063e354c34883751daa1d5c70f92b70eca1df4518832b066e345c12d807b18f20894141849508ce375a03dc0810962197c3308dd7013601ec1da8819200a37dc54a431f801e324c0f4942b286635440c38c5f01d6062c69e829d091e352c23b84bf1a9e4c4418f83370b4a345a25fc155237d11de14e81e9001e50cc6498d51091e352c0d0879b067a03ac85287790f2a07d42c88d4f02aa3c8498a8d45217e350a1bac24506a6349214ecd37034207a4007942b28660d446498d51091e352c171808b0f360124021833d053a2ea40c385630316317c7048d3d1efa1df43b383751c3e345c672824f225e354c2d2828322be350a1a8c031005e317c0c18ba885c7109c16cc4991a89003e0078d50853306245d4400f88ee0a646a7800f0a323514214804703420cf416c8cbd030e317c1a885911a96123c61081ad1a7e0d540c58d371a7a0ccc1718031228a14dc629435183420a646a7800f0a32351416c8cbd030e317c01884770852011c19e83511da911de06880c31a96123c61043518342003c2898351163a11dc69b8ce5049e43746a985a3024644c223bc1a1163a051c45c83590da6349412291951aa50b6614c800f0a3235142898b1d034e34fc1aa82e305b2317c45f919885b306946108d4f03420b642c885e285b3353c19e82d90bc50b8e1b28ce485b3034401893fe801f003c6a5848f0532353c0078d4b05b2068491f83510256051c69b8c5f00620cf41b18c21018606940d68cbd1a7e0d94672916d0666062c69e42d9885212246a2400f834248fc1a8812b028e0a646a7833d0b2210cc007802505b20d8c61081ad1a7e0d94672847685b3353c219859101a2051c69b923f18be00c4033833d163a02f424c8d45008e0b8c16c88d308ee093c86e859f1aa50b8e6a280471b660afc6a7843300da01bc6928ce50eaa12fc3d4865d045a17a4a2e400f83420d440958067009632ac69f81a7035a32f4610808b001e3d64171802c99570a646a784330b2206841a8812b028e48fc19e83651a4a3394022847781a232ac62f43518532353c07c8cbd034a30842478d4b0b224ff214cc1a1067a2c740a4835108ee354469f8d3722f645bc2859169197a009c078836906ca40340d28c5f1a4a339461080450f3600c458e849d091e126424b8d4b1a8a109c4cb8e930efa34f48b88d17053242dc112479b81a2178e2478d4a88ef0d441aa8d3e86a3069c65e917b1aa10cf658e813f027a04c409b8d4f1a6e324c62f80f1247e0d741a8833d0a0a1afa14ecd5103d2123c24c8d4b1a8a011c21381890332067465e942b18be34f40d38d3f06aa0d9469b8ce51d25035658e80e108ee178c74880d50b4a067435b42118332317a06acb1d01c211dc22085e3186a09c41578d17053a34f49198e91050623ec2f382571a4a08443cd87a11d961df498289d701aa012c6108c931d66317c0c6818319d632f40619180a60b2c7407084770bc604b458e82af1a2e0a7469e819918be0cdc9529125831232f22f1c6270bc5020e0418487246615c27ecc62d248d368e1318e009a6313147ec4d298402374a634c5911a62368c6348243066634a26aecd5d1ac14316867898498db35841998c6c9cdb16446b0482b83d250b42c893048ceb0efc33a8273043620aa719c333254d0ca6194816d1ea519d68ee80a3077e09cc22c8e33105639b412c86390e1243240b68171224a00b433a90c4a24b1164782830d0226038c892819f081650da9facf771e5d43f6314873d0e41037e06f90fca7c30e3c8f85287835a0b0c9ea47ad82b22fea2d6c0f5217616b2085c10b10990a363118f3b0f5a0a328dac64b2239127e23383ff087211ac22684a9236a127a8eec3211ea542c691e820121625042776c5df1dda44bc8ee4ac182be134c56047f594ba29a452f84af156e15d453086db27e6217426886cf0c5e479c63a8817104a1fe42ab85970b261fd425c90511cc9)) (q (ReplayFast.packedGroup 6 0x4dc6804135801633ac06181a1277902c60d0800b19d63dec0588c9302623b2c3c980c303dd02c6058800b19d63dec76587930186042e0d083591a6e04f40f740b19a4a002c6758f7b1d961e4c06181a103de06840058ceb1ef61dc43c380b119261e9c1158d17026e04f462f8d370686388a058c1312101002e0d080af192635440de81c7039232f46108d3f00fe002c3b8876f0f0e1e3c8ac8c5f27c2063c69e400b834235440e381bd197a072469f800b1a4a3084163807f0161002e02680092356042c15f800b015e324c6a881bd197a03bc0e38c21034205fc6a7813509ee351421d8d4b1a1a46f20bfcd510392071c0858447087a10220b1c76f0aa6058a085c04d1aa2072469f81c7184206f465e80090216353c0c9823b0b6a06142238443087a05fa0c9c10b1a9e013400584f5015e324c6a881bd197a03bc0e38c21008600240d0802b03fa080468b8033046e4d346a291ab00fe111c2218d4b1a86489c1f6874882ff35146a58d4307da06d2085cd51037a32f40578c9301de068409a91d7001602bc64984f71a8a35440de8cbd038e06843b980ad9842122483f8d0d1a9501ee21f90750b8a40ba005cd51037a32f40d080af192603bc03d8d4f012a002c6a581c718421e243b9807f1a1a02b2005cd51039234fc0e38c21021605fc026800a82ff05fc0c2c009235505fe0d080af192635440de8cbd01de01ec6a780950f121f94220843b023f350c7db8d44821716246a8407b9aa206f40e48d3f038e308400481a102a601ec08580e500e6339c69282e1058e162445a410b834235440de81c700f60024085804f2355042e6a881c71a9634340578c93037a30840d08d4522fa109c00687c318bd01ee2238443087a45f2005cd2505c20b1c45a40098216317c0058d4f001232f403d8379047a06846a881cf19260b9c075825d1ae6354a085c00906e90156195810a8017002465e8299001642dc28780551926002465e807b034205f40bf8c5f1c6634f202ac00b216e143c27a8ceb0192047a004cfcf00aa119c03d823d1a9e05040c28c93015e33ac0c980091751064e0578ceb03421d8c279400988ce11ec23e81991a96350c9888c5f01a23504004418580f6353c0a0805508ce08f4021818519d606e476284f3175207140c98788838b01ec07781ca837301ec07781a10371061607781a1030a06e63c2905a830b3b143c781951752475461081c50309064e23d847d1a9646846a140559aa206e40c98ba900aa33ac005823d091607646a58c9305c6462a0dcc05519d601ec09e8c211a0233aa0c9c05519d601ec1bc823d034206640dc819d18be34f419982b680ab01ec0d080af017e324c02a8c21038a416c3c287790f1e06145d48193031a34f47dd8c5e830b34fc0578c9300f2084202ac07b015e324c09981951db62ea2005c18519d60d440058cbd00f200bc03d8d45030a33ac0578c9301de075c3c487850f1e04cc02a81ff018230840e28d3f04234f8418f41ff808e08f40348071232e387c6a984271a96179c26641d7815e324c0e5c1a120b506166a2804700f608f40d0813d030a2ea401780c903962fcc6a541cb80e2016c034806d1a8a01540c28ba9019200bc26681cb1cf2354a0e5c07b027a011c11e81a1244906160c28c9300f6002c65e8055037304f40d0819d033234f462f833326d6030c23b8c210506075c3e98d3e830b351403d81a1033a066469e8c5f066606e4845400b830a351403681891752072c675800b085210946a793151a85072e5d48c930192047c0dcc4f509ee42dc6a7411f9926068408f418580f6068405781cb19d6308409e81891dc62ea202acd45008e01ec11e81a100aa2ea4017818519d602bc64981330372352c85084271c3e002c3c48cbd01de416a0dcc07b030a33ac0578c93026601545d4802f1a8a068423a8d43084a002c65e80ef037203040ff8c2083731094023823d1c3e1e248b9811b1a9e13d485b400b80f602bc6498133047a06840dc8c210182002c422418580aa2ea401784671a8a011c03d823d034204f406481851a9611d46a18425114632f40c3943d18bd06166a280470342109c45190bd197a3b2c8ad8085830a308202ac4671a8a01ec23d847d1a96350c02a808519d501566a2807b015e324c09980551a1a07fe0e38d50810b04f40688055808e10b401a823d0e961f8c1a2806d00e247443f5805526d901ee036806900e234dc70382631a4a354c14e8ceb00f607fc04284311a8a0844233847d1a860fb420187d90fc645fa108cd4b04c607fc12d8d1700d201c40368e071a4a08f40c48cbd0a9204dc108454981a200cc02287530e961e747659401184215c40cc819d0506317c8a88d3c886334dc131807b03fe096c68b803300d201c40368e071a4a011414e8ceb010a352c068823d086206844a085911aa2353c2838548886304c409f8430810b34dc03d80d500e2068414e8ceb010a252a2a2c1831979021612d82631a8607fc68b803300d201c40368e071a4a01146a9823d1e0619347a5808508ee15c465e8c2120fe1dc43eb875722fe04c409f8d450863324c1b58d4e81ab387432680d483ff354c21a84311a96350c6da8e1c80f734dc1318d5300f610d4218842b1a96350c8fd8d4480f7068411e8d3700d201c40368e071a4a011412d8d1700660a746758ba90192) (ReplayFast.packedGroup 6 0x33640af90052222205c50687e101463ae495e41b5903221e457c8554832704f406792a0831f092c1278666831b1bb49f68dda830b1efc67f408799fe51546654065810e01920bfca3917d626da09ac59d0c863a3c22786251b7904ce75d8008823f023446940dd85aa3a9a06ac7030c523fda05fce670cd902be3768e99047236cc32a823504f610747258f3f024e40f2035c5150a49004e0098c2d0316004c6168197180a01ac5a5804b17ee40fc609406b8026067461640138026304c0ca806a815b3c5c004406b8026304c0c88b4b009e30e40268c1d00962fdc5f380ad182a01ac2d28c470b6e173c48140ad85163aca035cc3700962fdc09780eb0026304c0278c3900ba00cc27382bd188100ce3c081088027013c61c804d183a012c5fb801d00b604c40358033182a089414180af169649447208be7015a30dc1f680bf048a09040288c470012119c2348012817f013c61c8c37084a012c5fb805900ba19e42738551188102b60278c39009a30741b185a5188e09142158dd708ce02b2057c06b0066305402d801d044a013460e80a30542002412080cf015e012c5fb813103d2013c61c8363006202b461b842528da3a1a056c01f00ba1032019c04b17ee04c40278c39009a307402c805b006608fc0568c37017e06645f38eb3008a0a0c3be91db132e30f205fc04d183a01ac0258bf716960a2c75980dc815b013460e823f0066012c5fb8131009e30e41b18425015a2d2c928828b0ea63acc7628be72296061c60240ad815a02be0cc8be6815b013460e823f0066012c5fb8131009e30e402c805700b60174759804505061df49ec899708f630f2035c04d183a012c5fb805900ae016c02e80af17ce01ac92880cf19be00240568c151d660a0c23d93d8815b006423d8d2280d70cac0258bf7015e2f9c518877d0fbe00c409880ad184e013c61c804d183a46c462380bf182a169461b806b080902fe195804b17ee02bc5f38a310efa1e840268213183902be195804b17ee04c40568c27009e30e40268c1d003e01741a18c15015e06645a5828b20de3adc3cf84250eca30dc8e0809c815f066492840ad80962fdc05780bf01aa02b45f340d5817e02bc026804b183a090c5fb813301aa06340c18c13180a378c44f40d5969600bc0278c3900b2064467d80d5085610a462391bf1881035605f804d009630741218bf702660d8c8b640bf803a016c19580bf182a089406a82ab185a0ccc06ece4117cd035602d832b003a02fc60a8225015e01340258c1d04862fdc099804f18720d8c5a5802f01aa2f9c08e83330f1230b414f800901963c4c8cb8425188e169461b40d58656390205fc33506622f9c0cd8c2c8163072447f40af809e30e40258bf709ee310402e8059213d02b6832811c80d7139c25f8c40808b0cdc51840139b5e30f2005c0451e9100260358009001633ac05680af00262df406b814b03f502b60058ceb032e317c0058ceb015e004c0358b7d192632f40d88d3f202a34dc69e8f7d0eee1e0c0058ceb015e324c009806b197a35445be80092352353c1c082d880d7002c0c08cea8027002c67580af1926004c6a780b109ee35146a88181197a02b4035876e815b1264056406b801633ac058806b18be004c6a780af192600243bc90a50a562612058c06b18be002c67580bf015e324c426908b0f0a060476287790f1e065c0ca8cbd1a7a2ea403c8fbb27c2490c69b8d3f075e40547a08c2080d7002c0c88cea8027002c675819118be065c69e80131a6e02bca324013801633ac0a980090aa201ac003400f81ba469a005c00b0162324a005c00b197a061c62f80131752032400780839d8e4ef2009d1250017002c6a78009067a003c00981550162324c07785470aa24c548a084f5088e350c6a2811b1a960fb43c487e52359004e041819918be067469b8013001e331c69e4083963a00240058d4f01aa021464980ef17520cf40078083023103560078c5f00120cf400980b11926460c076907c8163002c6a7935b1aa1004e0058d4f00122c7406880c90186352c5d48c21088e004a042c14f247e03c47118e130a0a4032041c7831dc1004e23d80831295002e005800f0012262a005d3810012003c4bf4009816230842d480b1184202146a5800b19d6004c5d480c90012353c09a8c9302620684077848b1a8a4f448b940858012353c09a8c93016230840058ceb0342021465e914709ee0b646a8408581620212009c0091a9e002c67580131a9616440bf40138162308400980091a9e04d464984f70bc5004e0048d4f001633ac09a8c93026206840c287830f26004c0588c21030a1e243f280d50916047a0c2c1351926002c67581a1109a227c2a28c5e8027352c06881f28013002c67580b1184200246a58d5103a632f4068813520a2324a004c00b19d604d464980b1184200240d08013029e055462f8d3701d645643c287830ef21e4c8ae93bf1a7a06745d4417f801633ac0688135192602c46108d5103a645ac65e41358162197c61040b1816232f40c380b1197a068462f81350f263b2c0c4915b175102c60058ceb0162324c085c13101860ba2058c0b1001633ac085813d0929042e0bf81991752002c67581a11dc502c60d0800b19d6030c03f8159014e077c0588d3f058e3494085876d0f25042e005810b19d505fe62f800b19d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12402e831f0e7a15449fe80a506020b948809321283a0cac2bb8379258215d436a858f034243c422687e9067a0cfc394907910ee21d43fb8e4f24f624d478e8936867f012c4a38ac312c61b143d292a7193d0cf619a892318ee23aa19ac96311b60f4445b42e580b201742a88703122e0b92180c057009e0f0c180833507460e947fd81691c4d0cd6027804b06690c062ba804f0092163c574861521e10296498831f0e7a0164026804b00b602941808389264a0c848e78330860315d436983cd27fa015c02783d7264a163c8368e27099e3d3c0ac8301128e2afc49b430191f22ff449140a5879a0c7c9fe873d0c521c0c027801b003e012438d80a50da615dc2ba833d09c643c4226833f05c20c641a78349020a49f400f805d081a007402d8fef0ba60c0429b86c50f4a441c4b1433f8e061b4c1a789fe867b18a42bb801f067a2cdc026801b009642ec19f91ce8603251c493893d11ae22941808936867b15d42bb805900ba15440278319069a43ec02c8057009e013400c804900b601740fd83e9231e3fb4691819e814b016402e8551009e0134025805b071202948e783358dda148a052c31f0e7a24c405283318aea163a052c31f12621cf438d801b00b2044c1e693fd039207540cf85770c9a029499885d311d6441c49140a5803e017418f840d00ae0064052868328b50c7e2bb874300b2015c02d805d2846007c2068f3485d32b5436b907085cf113c5fa42e58032007ca0e818c85c70b8c4a1853112690b8e9c0852b12a10b86027804d0c9241ea16cc049009624a45fd8d2706bd0ade78f871285570c249e18008853b177c2ff4299803e0094014802b05020352145c0e1014908de2ce86d91be108d69418fb284231f843fb8cb08397115c0e541ff8da63a8c35f41d78c7209c430b41d38092013c49893b721fd072e31c8616838b18e430b82751a3506f632090d882e71b34873416f942a15cc0e28a1d039605cc556943b02de4f2c3a0863f037a13646e8857b15ca210c0c38aa719b229ec2ce86dd0e621b347af92f909ca31c20dec1c502e62ab40b793cb287632d499a8a7a82df117c0e2891b0e5a1c1c2c0865702de118c2b784e103ad05be0e28a7b02e605bc9c58cb50a56151c2c08fbd02d640ec66c8c8d1f724a04a38416f88be071448d872d0e0e06f432b81d31ba24d640b781d79902488a0e9c1c5037a160453d8173155a50ec2a38f69196905ce0e281cb0e5a1c1c50e831303ae084466c81ff02b205cc22f8573098e48cc05e89f3079e39f43e387e114f61b340e983ff08724dd4586857b196907fe10881c512362874396862d03961c1c22f924719e648cc2c089f327960fa476981fe83a707140e5872d0422336450e831312361c1c0ac816f08be31fc9198c8113e6137c1fe83cf1cfa074c714841b10e24f2c65a8a0110fa38da0e9c1c5039605bc0ac821103ae2874189891b0e5a0afc73e94710f8e201c7b181d3081e32d47b28ab08423160c0e2816b12361cb40f9c62d0e0e491c67941d7837a1cb40e2857312362874316870708be160463f9247269e48cc9628cf314f609c421c8ab102d6220c7149381017a061c2a38fd318d906f639681c5039615cc38393cb08be075ca1d8aad0c5a06f463f924724660c4c1388ed3123627cc0f983e903fe056431d86df0dba32d45728aa683ff336432381c503960c4c3808dd1196a1b7c71b8a7b0c7621dc36684d10a56201c4258ec1162a514c59241f388be05ac2c1886083af075c0e293cb03961c04396870708be210c66c873103e606f4919831307d227cc6c18b230c8e15ec65a86df1c6e21dc7508a7a83e707140eb884308be1c1c3a093cb0e5a33643988d8505ca0fa20ebc4df09c2075c3a0855f1b49075e0e2872d18fe246c64041d388be1c1c63f923303a632020e5ca43038b1bec3968707237606f41d881c52792072c51f862d0ae647d422f858118fe491c9198cf3146a09c4520816b11063f349c0886903a632d42a384d10db62ca20e9d359083251c47b141cb839606f41d881c52792160451a8f6b10d21fdc50a865d0e8a29047c7892d147907160e281cb8ae647d20e2c45f037a0ec436591bb0e5a1c1c31081c5147e48cc4ee81cb0af6160c65a8cd90dbe40d47fa41c5837a0ec436592691e5e32d44318ae51b6e4ed20dec72d143a281c0dc8a130e0e06f422f923313b2071496583d10c8e1cac43a874d0ae64fd48fa41cb8e5a1c1c316924719e63ddc2b9816b23ea33649178f2e838b23040dc8a130e5a06f450a870708be48cc4ec862d248e19345038a1d0b0215cc6798f77141e47d450d8159270236c47e683cd10d2218c3f087f71bd2295473e41bd8372284c2b981b91426283c50e8f77140e06f49658a1923ea3dac4318db7038a210c26c9269142107165038a1d037a4b2c50c916326dd06f650e8a190c36285450790d110da1d3c43587ed037a06e4509870711821cb42c0845f0cae15cc8fa84b1093e488c13a8861110638a46ee8a10837b1cb413881b914261c1c22f8657244506e650e8a071eee283c26981b92596391488a8f8b19b2284436e8589017e285a0dcca1d1eee06e450c870d10c639a450381c523ea3fe40de41c5837228747bb8a190e1a218c3828a070e5a43244ec8dc3037b21fc66c41b9941e134c50e8f77140e1cb450d938110fe) (ReplayFast.packedGroup 6 0x7e326845f095100763258616803718fc8694019854a164a009c0130036007402c80490096007c86f88fd111a24a41e688eb003215dc2ba88e3149e23e200fc01f1206006400e84ab00b2013c02e86430dba15449fe90fb05c600fe6f387248027004c48d401f809e0134329907a8027007400d80190e461cfc0588013111a230402d805907120134025910117de0f341ec88ad109e2342009c01900361c8c00e801f0e7e015c01f80b100262344446891307c21b5c36188ad20c2438c43a88a10e9a3f3438688e312160b8428d82231caa485a009c01906320134025897100264a5c8e7896106f231dc4a24013803a006c00c87230e7e25c44b3803f00b2464c0c1895500263352058c0590092012c0d090df17f5004e024801300963c9429880b11a1602960858ca8807f015c00c80490e461cfc18c801b003a01640258ed1006e1b5437691931b1200fc0c1405780321c8c39f83190036012402583cd0156246c76886d50dda00fe00d8019003a12ac024804b11fa223448988f303be1b0c29881e91f0e165200fc01b0032013c026831b1ea63d3c7ff8611079a246c45088eb0c461b2472d907b1205006e00d81590032007c0b5816911a223e447e8057103621ec01f405790761624479403f809e3a3c526890307a236cc456401f911a006c2b181a102b2016402b805b00ba463c00f801911fa23e45fe88ea803f006482083fc8037056400c805900ae016c02e801f0342062c01f918f00363d1c1fe401f8302007c446403f803a15cc2b4909321fd007e92f83cd02d6056400dc01900b2013c025805d0aa24ff428f88f917fa2afc26b89348033248c00f803f047e016402b804f00360064024804b03a63d8c399858d02f607ec052423f8e7a08fc39c858d047f016402b81fb0e7a013c024805b00ba223416c8f63231d0296494888c803f248c00e801f0982013c0248f630c4e02920c1c96712aa14c44b840a5868a15e200fc04f00923d8c24d8e73003a016402b805b00ba13344a581d308ce15dc23a858d284e4ff4a11801f030602944b44183a84e007402b805d099a119c027804d003e34cc9fe8abd014b186c0248013009e013402580a5129e224c49a8949162e06bc9b040a58092004c00e84ab009e012c900802f018247543b280a512b624f4a278ddc814b013c026804b1a5e2c5c699818308e2175c909401fa84e013c026896712de25544a2852b1a650076052801d123618bc1a2401d803e248c00e890b05ca08fc16288f885cb1b2447542c5803e248c00e890b24d223cc2bd8930847f013488a93a111e61b7472b8902803f029411f89310b0e007c02c80570b1a07ea00fc547003e1edc2c6888c847f00fc02c80570092012c0d081fb219e0b945fd4183809e01340258d9d1a6613dc58b403f8dce0f6c19f401f930a1634498401d814a0c041a8801d007e007c02c8057009e0124025805b00ba1934878926d0fd2060c11f82c511363be40c08036858b0ff4446423f80ae016c75283068307012402790f10fd2117c19a818311ba229c32383d5110a502464488d88307012402790f10fd2016402b805b00ba0f3c0c1889b12e65024796895683070f44456403f9d16238a00ec0a50602007400fc6e71ddd00761a886fb06020294027804d0092007474590f1126611343f48621117625cc3618f2f00262c9c69682c510d50076180865d014a013c00f8049009601740098ca11b0a3604213801d18ce060c2338405081a35fa00ec01d06560c040528d85009e360421380490026031c0268d2d009632841a8865d007e00c40978a311b161ddc3be8ecb0fce46c470f9181097a36341208ccb08ce18840048ca50cde158c1ba401d860202946c2804f1b02109c0248013018e0134696804b19420d4432e803f003a016c8798e4118ce00c40978409097a1fcc3f88241047e3b140048d1f23aa08941508bd08813013c6c0804b1942109c0248013018e362c20487712302332c819856312b64f1c46444098c42012c650812f00620134696803f0ef61d5c0058a31214a090c3658ad71cb625aa0c1c0c7097a1fbc3f88ecb1d8a46048ea8ccb03062f42202c46903322f421a8c0a506a2246a1fec3d511590f3e1e983cf11750d463148344863f09a4322430186a2029402c804f0092012c02e89310c9a3a2c878926d089a117c1fe84050b0e163438e854f11e60c04681882b063d1016745805900ae0124025805b00ba25cc49989630d863cb438e8f2f12ae218c2c48e6911361eb42ac43fd8092013c487834512350d460528049079a013c498864d21e249b4226845f06a20ff44b88fc70dae21d47278961079a0164024804b0e3a20b47d0895502b216245fd889887fb0f347458049009e43c422f864d06ea012402790f108be3a2c1e68fc711c638ec47c437592ba24bc71d8e8f0e521b5493143518092013c48783458e42007400f8df70d9e0f242bb92668427084c848822a867b47741f440a592620294385833d0e8247cc02780490ac243c219fc3211da10cf6498833d00b2015c2c281fb00921ccc025888d0ac624a219ec9310e5e1ccc052887f00b2015c0fd870b0092012c19e89292896013c0249136867b013c02488951122128c7d88457111d0c7e54e892b1e5a2562180c897111e3cb444a42e5803600646c740a59226246c4988059009e)) (q (ReplayFast.packedGroup 6 0x506446141578032059c080873d00ba053c1e487170aea18dc38185ad033e199c9a4415598aa30fa0a7c9fd1bfe4cc202ec73d0792487c2bb863700ba0fa41b68bd500bf383484682ba80bb1cf41e4921f0e2e15d42bb80230c6e0a0c381832925da0c848ee8e0b0c0a374c0c08187060a1a1c029815700ae108c02e86ed06ce163c624805f0872132202fc04f17da2ce41588b5b0cde017c5158c9118ad017e63486111b3e11a46c8405d864240c41b9820100b9008e38186370046154458782fd1f9e014c2a3918d229e454c02f8f550da60c6428084a080bf18dc0118551161e0bf47e78547082e1bb439e83c90c320fa419083731a52017a011c5470dda1cf41e4863702aa053c01580230646086c7ea837305fa08046e983e8829f053c0aa8fc31f9e151c39e83c90c6e1c0c081809f00e605ec81282570652016c70542578dda095c293848524660fa430c42578906106491983e91fa905ee2a3809f01461bb47e786370e061a3417e8c4b02f60fa430c8fd5083a47a20bdc32900b5040e3768703033e15d438b8093269201cc836410182ce00641e486370e06178c34086830202151c7e191bf0292053c37681550436040c302817b033d086e1388323255e0ad2081c09f0146151c376918d0e0601cc081802904361ac412b843907ee0abc4b6425781aa09bc713421b8e061b3c35f410380e61c0c3678344820300642f181030201063626d8073013e1012090c3190da648fc8db919c82070c6416c41018032059c2f1873d0d021a0c0908101020619b40bdc6830e7a0f2431b87030aea1c5c0c49349243e294415986eb07d20974706836c82070f248ee810302f6065490f8a5107d215dc1388bd504ae0db20bdc5750b1e0632081d1dd079218dc381924702061bb490f91cd07d238a477e41038332028424f819502ad040634186810e7a0f24466913d1fa60d442ba8101033e15dc38b817b020606365738d491a12329c8288cd28207040c222417b86a20f242c7810302f609bc14d85b31c4d05ee31b821b056904061e4935f0c6e1c0c0498fd30aea1854139826f24f205ec04781010d9e4d240c685c08cdf2f4c5ef8b6319a2504c5bb41218aea00642f186830d021cf40b383c9024202240a281fb01421eec25286338b1e1464878412182ce1c0c31b85e31c4619b423880190d021cf41e4819f0aee1c5c050866f093e0484222c637088a44a4319896d27060352337c58f0246127a027c04f19dd19b600c868306424dca333c32904e62d4410dc21b01a9087e1c2821f13fd179e1e486370e0613bc26e90b100e512b6381900d25b636620b3c0190bce059c25686538aea2a5a256c4ad0aea2a4a256c6d70342199c323872510ee21ec3fb874f0aea29c447a88f70ca64e043628edd0aee093c530803f0b2e12cc25689068ccf4ca42ba89e88bfb15dc53641678032059c99285e70c6e4ca42bb85fd156629b4993885d0d8a4e046f98ef1102e0ffc3f086cf1962495436c8aa88bfb134c2fe8a4f1be6205c40d887b0cc227c436b91e68cc3191c1e88e03148117f651989e314d2238446f864726f61b5c9c086c51baa21dc2fe803e82cf4c942f38a3514fa059c99489e507a20e7c40d866104e2059c38186cf0aee297478d84cf20ee0d142c486ed025200a425e4661946a0f441cf881b0e0647e461a8a5d08ba3c6c36784cf068a41da32fc57714b9194e538927b1525192651a864587a22792308d07914d9179e39e93008033006443f83c927dd006682e898914ee2aac9c086c509a60f242f38019147e057c80288170fc213a41ff84ed0fee1b9c2a986370e061b3c7d98a2f0cae4b5450c8a8526920ccc2c38cc0803315dc53b8aab0bce134c31b8611147e113c362938109a61bfc32289a70dae2f6487680190f4a0c4c18b80d123351916269891f25de205c40e86cf0fc21fdc4388c75145e1a8436c8ae310b22bec7338a028c232ae4523932b1321179e2f192e30e85178e1e48df6822703d408945df828a437a2e7c0db25a5171639e88508b634cac35383d31fad16a622784b127990a361d9826b05191656094929a8b0b48f4039456187b23a922acc3090011153e5758ce901962e1a2a4c6110c16036c04745458ffe216c63a41ff8786413a009c01303fd071600981c483e7004c0f940af802602ba292c0130ce9035600980d48a47004c9ef451b80263202286c0130a19143e00989ce88c7004c231450580263332272c013274d138e00991d28993004c89644bd80263ad222dc01308b512a60098f96893f004c73c44958026382223bc013099111c60098b1085ff004c17f445980261e8a21fc01315b510c60098e3c885b004ca23421580260852204c013224105e60098178880b004c86d43fd8026296a1e7c0130b610dd600988a886a3004c70743458026376a19fc013223d079600981e4866b004c89c43018026448a172c0131e7d0b8e0098f6e85c3004c65942d98026391a10ec01304390b160098c00854b004c22c410f8026043a11fc0131d61077e009888283a7004c6fa418380263ff2085c01313ad02c6009904480e7004c788405d8026392202dc0131cb901660098860805b004c0164057802601ca026c857236a1ccc80084c10099013e7368d5e809b004c13e827f1ffe05b40c4802d0816005a025cae71f71012678e84b11025) (ReplayFast.packedGroup 6 0x1dc04b8009049604f406781ef27aa1e543cb82c11d8a1ef4695809905061c9c897832b06f90d462148d71068b12246bd42a9891e35ea14bcb2101a2033c0618d751a7a30b41a28571052e0aa48bc434581a211ec6ba43239ab6093c2d28d7c860b011c1b184991ae10a860c88c6484b3060466140f786b234aa02ac4a9079e43246d740298b460ffc12c8b2101c60ff46bc80f718ca4c640148d5b02a20d4c6d18d691ae20d6c85390cb1986327427b81b100aa0e2207bc3fd1af2038c2d182591642052c07880f301ee22740e98c9d198643946b88d7505a60b4427b8c2d006e1dd2014c3fd1af205041bc842f01d2008401483ff18ca10b498c912f05420c146ba832308ce36ba191c9cd080d0c165e4912f05061daa17dd20d21310bae1f6842508010ad612f82b4857706b41638692856b1104073803c8217098408542b3825e00c4021842910210ac65a18b70855f21ac43c8695107102d632a82391b661654175841d016a0b9214dc63102f50a1e5bd8b4b03522e2213ac4d126350996270802c84af00644e142498e820aaa11dc45108a61d1a10dc3c31e8e279410d8a7d264a00645388a79136625fc36b83d5045f15dc6e08a5c8437086c4cc8a7684370064538823b04360f7c53982151366279413483df13ca19042bb883714b9086e1e1823b043615dc974862f0d9e1ccc1939257170a3e44886421b845e086a11dca7114fa29cc32f80418c7e0102117c3c315c1086e32e83090012085682689b282f7115c7d740dd81ba290c428817b0e7a28fa0bdca4102f628ec2588a391bca28d20bdc5751486037606e8a37210628e47d88a348257161c94040dd948213d4233930b279d02862958a3480bf18a406e85cf0d1d016e25888408047262c1e98a408033006432e86370046016c3a1872080b71b9c0958023079218dc0508319043e016c32c865100be040e0cc834c80b70f2409580190cba1c0c01186370142087c706900d0aea185c1fd82010bce496c0138edf158a08ec02d8353242a3fcc46992808143008c91e817b02560f2431b87210aee006432e87030cae080410a805b1d56195c30b86d30632403443f821b124a173c84d92912409016e32b86d30f76117402d81031dbe028439d815107ca3a7a10dc6570da60c64806887f124a426c9a784a524b23c5210ac6570b0e01cc009935908ba38a420c86d0840309d4230861682f7008c111802303320f24a14412b80461c0c2bb86e324fd040e369802d1dbe02842c689fc82030d4c4ff402380464b8c01180190cba4fc2011c0230202194c080802314fa04040118ab30402040401185fc8203040c53c81030aea15dc507801927fa297453884a714de1b9451a84b10c6e1c0c367812b0cb20f9c805897f269204040af8587199d04ae52e831313ca19042d487c910b221fc4bf41038aea0f249fe8019020604ac0bd82151472129c51b42158c6e0f2400c810302f604ac9fe84b10aea1c041008a1314fe0c4c36786db09a244ec2fa8544840300649fe818d896237920bdc12b0c3a4ff425888410aea379432e8a8f1bee46bc84d80be82cf161c05f412b8aea15dc3fa8a3314c24e042698701141a1be42c380bf14c9040e2bb8a1b14d2290418980190aea4ff4549810313e219042d487c910b2049e43f898a82074ff400c84b110fe262c97788191cd216a4410863d0b262a947338ae68203006432e83c90c6e0fcc79a8daf050e404207ac2492805028607a90a7033d027e70c839e8083113c2d481b4804700641e487230cba4fba00cd3fd0032193400c81670202008c020812b024e0f2431b870302f6027c7cc818d09dd027e74887170246177c09383c90c6e1c0c7118103013e3e34039909d2262035414d82650141040e1e4863714a209c408140a185660ad435b80a1013e09c428d805700e632ba0bdc1670046006408080410256048c26284588257048c09386370e061a3434482fd0606014c22c812b0a32144c38b93b109c504ae381863700a64cda07ed4191dca263a020c0230202059c00c863702f61a343448041009f051474f40418e0618dc17e830300a6401c91f854707920cc438b8c49257600c4020812d1e7a051c02783331446342461d8da71b3e30fc127843519c501062a3923f0792401c19892bb006215dc381863705fa0c0c0298283024240ec0958459071246740cf80fd21ca108c027836915ce34e40208cdb0f6a300c61d943c82f7008c0b3923f020200641e486370e0615dc262820102f6121470583310aea1a2c2388c4b033d05ee0b3802300321314263870302f600f40a3835d1e961c5c8ce417b879200640b38023040248fc2a381010506366400a817b0d0e2b9c6848d4d1ac2055c70287b305f508068ec8ebc82f70f2491f85471d224b1c7158a1b15ce055e6368d7680470f240118df682ab230c0aa40238202059c00c83c90c6e1c0c39e802306064cc40ab85cf04020fa40bd8604840308bc2f0417b86060ca410a923682af38d41288ace80bb40dc159825106d9008e00c8101004618dc02e868d05fa037c71a405d80ba0a6c71a405d8e0618dc30b83f31e69008e00c81670202008c39e83c9243e15d402e8379029e055c36a86eb0dda0d5c2c7923502f608045738d868403163ca0c88c3194e2f7c6bb80c920a22e0456c898f071a18ea0bdccfd1a12))) (q (q (ReplayFast.packedGroup 6 0x4bc061811b0f061e4c67c8189277e2f22061c00505524e7a054c005193a00d40418c64806b064467c8d7b006a061c6618199179202a46bc8f0f000a327406184f7091235c2061c0c9000a0e7464e40a9819200148b58c9c806b151c67c8005193a061c66181a3026213d444f878503323b145e4807909e63e7423385531bee15e2014c02919f100ce09f80d10a7e045c2a1402981920a5c5e4400f85823d72005d049055500166bd8005038600cc6ad80351986002c28589df22de319409c91c51ae2011c8c38d75005201dc0078bc88053356c121824b049e091c07c8d2b1a7a35f468e80291ad901de6628ed71ad9002e00281c3001601dc5e480cd0bbe35d2005c00b179201de0ca8004801700cc6ad8d79028200d46618005028a070c0058d710a3207bc8f189a301d231942448d7500ee0bec2348d6d060a03e43ac4077805e356c6bc814126320c1424c80f9087230b43a984672405002e01a8cc3005e00cc6ad8d79028200140a281c322d22c8402384290016410c70f87550eca1df43ed9149050601dc04c8c65263245c49528d1d0656169489793811afa34ac2db85da81330d6c91f40778066356c6bc8141085200bc023800b1c3e1df401a8cc3000a4264150400b806a330c03c80331ab600140a281c30496093c07880f91a7a35f400581d31ae900ce1ac8d2b06aa35a40198c2d006a330c00281c3164222e403b807b832a2f2203bc2c703661b4c58f8f4505061dc43d3822b1a3a28a42d181fd1afa0914866403583020012019c0890009002e6b693190fa9001667c80c3006600149ad8d791e1e0d4403d93a906aa330c6b4848f028e04fc616807f250e34f415a81d31ada35f401a807728361dc400580f680f733e49ad8d79027e01ec04c8cc3015207646398c2c81530264661807b1ab633e4002935b1e1e35e41a8813f0066030c91f8c65033e00c4247847b06c62fe469e80f51b5e14ac6be824f28050266002935b1e1e00cc59081cf013101ee002935b1e1e00cc59081a100f602668ba81890ac6123c5e480a90b1e02641b2848d11122144782867f08e101ee67c800526b63c3c66181a506ad001607d8d7106d6001203bc2c701ed001667c8033000a4ea466180e106aa35a407d8d71018635e409f81f10f263b2c24c8c2d00fe461407b400581f635c424c80fb1ae204346bc81ef19f2356c09e803301860d8c6168077028648fc7089175034235a466181f110de1e5c15f82c70f7a34ac002807b1af9043667c8d5b027a03ec6b880c322f6330c08681f10f263b2c24c907f185904368bd8cc319f2069424c8c2c81f733e45908047021a05248bd8cc303ea319401882bb1ab60b0c0d081a5034e45bc8b48c2d1ad2008407d83690d7e3eac00481931d0a10ac78085a31af90b0e15d8d5b021a45ec66181f518ca33e409b80310292011c061913303e23c043c987971d9642bc8c38d7d1aea112c12e8427244e015c5fc8c2d01b234f215dc10d22f6330c0fa8c6519f204dc0188033018603840f88799237235f48d880f683eb45ec66180331c224f146b48c2d03ea0d647118d2b06560d0c16382131a3907d667c8d5b027a3402086c03319f2030c6bc813f021a050c91f8e1122ea06840ec8d69198607c461687930f2e21bc76587bd05860b1ca008d3d1a5635d41ac81d31ab600146be410d9af210a467c80470066030c63280772752330c07680e106aa386c98c8cf9018635e409f80332752330c07081f10f263b2c6b4810d03b230b4a0091cb1aea0ad469e410d99f200cc9d48cc3130a03860d380e080ef31940188cf91af204fc03b93191daa03e66ad8247057501de67c8031027e3b546ad8cf9027e07d41bd810c806733e406184f50a1614646b8835d006601dc5e480f927f90aee1918d1c81f335e4214804719f204fc78780f9091e03d4616846708ea47546b693190eca1f7417540f99e1e123c04c40f59ab631940188d791b5e039c6be933f049e1d5456687db26324f8c32e85dc80ef00cc6ad835d18ca00c42858d790a3235c4214804719f204fc06193fd1e1e123c616847b0312330c0d28bf91a7a36bc6be920b0ee241fa019d3fd164204a445c86d300660d742858d790a3235c4214804719f204fc0618f0f091e30b423d8189198601fc03b8009250e03861aa8d6880ef051c07083751afa319415a8d39263203d468e403386ba31942858d790a3235c42148cf9027e13d406180770342073c0ed81d9198635a46168e3f118a03b49438f0f1a7a0ad46b69319006501de5e4850b01f23c3c0a3835d18ca00c42858d790a3235c42148cf9027e030c1aa848f1ad20d646168d2b035a01dc8c292870ee234f400581d31af903e667c850b1af20d7459088b90d622f2409f819f06aa03e41b38d6906b230b415d8d2a86cf158c9a2808b246a0e8c7a380bd0c1622c476789fb0011030e06880c306ae35d21aec51316420d6e2778e2286af123c61640f1828603c45908243049e091c6958d7d1a3a168c4cd41ef886612246ba4099985a33e46ad813d00122c8404b8077250e35a404c81a1034a4e7c6bd8cc301f245bc6bc81ef1a561ec4141872706d20d5c6b891e30a3201b40a1835b00de124c6cc84212312080c2df859f0c2d0d6e01583f9201a08921abc2c1049604f42148f5c83df33e4004813d00ee4a1c1b28d688133) (ReplayFast.packedGroup 6 0x38cc5e1404582a21a1c5dc40038296051400181af169a07bc0a88b6d02a62dd40d980a7056205640968067032e2dbc7dd83330efe1f045bd804507064e040fe8d26808b092c1278243167a2de45b4868304a5000e0a28003166a05445b6815316ea052c5a681a102b2019c0cb8b6f066601145b883a7071e3cf4503404596de3eec3bf87c106660684096806d00a62dac1258383270207f45bd8d2716ed000e08e81a1036207c4021814502a2052c0a9819703ea123c0018bcb16b22f345cf8bbb038a2eb2001c48f00ce125c0cb81510296054c0018d6b17562d545d98bb1160e2e6c21980d3008a02f408f8bb90e32349a022cb07008604b416d82dd05be185c5ca8241117a387c273877d175e01142d38b8a8007065c00141c5849610cc06992b88007083c0a2814b02a604b42478499116607145ae8c5b16a613dc1258002838b07145ce8ba11f76418c1c041c5806222cc077824b19922f040e28d34841f052c0a98ba516c2081e6648bc283fb15d410d8a7102be28d20fac159167e2ccc5a08cc9167904760d081b103e205140a8814b02a6019c036819703ea2cfc59982b116822d1c7dd83330eee1dfc3c1875f0f8207f4945934724ea2cec15f824306fe08b408e83810dde081c418853124422b1a0fec159003207f417e8b4b0e660cf2103cd27169507f63a28b4a83eb05440a5806d092e014c5ac8b09175a0b3c0fa8283054618b45c78f05041e0b4c5cb41f58c4e493a029cee900a507c60368b0b16922f3c0f88ba700a7014c51241f182a22ed40a58b63032e33245e24053a2860b54316805283df06bc5bb41d9a34a2aca0e9c64d06ed073e3158480803b1c1400e41c596de2efc27b8bc2838710dc84a419390da053636d85311721051e13583b302be37ec4a6839910361a6c43690268287057c82981419bf6218c734894c827b293443a87c5073e206c2d841398dbe135c7c188630e2617ac2f88f6c826314ac36f8ded0bde20142fc9288825f1b0c43b88750fee1d347e68ac8815b0c24056411ba47e40ec0cf411787961cb4002410d8abe016207dcd5d16d903e6369834f1b3103de1d8800481eb193404740f19fc22a12075c3d3158103a62bb87f4812b127404a40b587c202d2049c72301f90196049806481c31ae40e240cd8c261522061c14d1971030637f8bd881531404604409581b24eb203dd37d229901c61938f47225500d6355836e80671b5c1e88f7f20c100a624885ce801b081c83a4005800a00a400281951792033406080e11ae900160388d79000a327401a8c6501d600cc03d8c2d001a3c3c054852b030206546618bc9035e02543c4877322b502a60028c9d006a3194075812f0212001464e803518ca01c46bc800d0eee1e0c05484f71ae200cc6bd8f0f01e24562054c0711af200cc0068f0f00f630b40028c9d006a319407580a90eee1e0c06180948153001464e8035220501f6a25819e801b01ec61680711af2001464e803518ca01f41a28d7109ee0034061939e80fb01c41a88d7880f735ec0388d7900f610cc2478d7480f700cc03884991ae2123c6ba8f0f038e060406b8cc3032a2f2403e807b006601c46bc803518ca001464e80e901d604bc018804300f21d6405483eb0e6d03a611e80f902a2015a054c0312426470a03ec0d726ed01ee0388005193a00d4632812f1ada4c6423482fa806701c46bc8005193a00d463280331ae201ec3c390a880f701c46bc80331ae210a401a8c6500fa001464e812f00621e5c0548cf91db207c4661939f035635a49ee800900f63212054c0711af200cc6b88429006a319403e80a9000a327407580f51aea4e040c0880b01d2330a07ac259006635c40388d79006a319403e80a92632001464e938120420acc0d781b101f230b480a8d68806701f40028c9d006a31940388d79006602a498c843908ea35d4219847d1792119c09793e7030220348ef8cc2806700d403880a9263235e421c84751aea119c0198cf88153001464e803518ca03ac097908e80fb001464e803518ca02a40388d7909ee35c46bd807d19f2455c078c005193a126461680c3835e096203ec0a9000a327401a8c6501d601f470d40a980e235e42968a9c80fb07a40388d79000a327427b8d711af612649cf407b8482092c69583531ab501de063916480e3030c6ba8005193a01c403b8cf9273e068c0d58cc31ad24f74004807d1bde01ec0548d7a80f70934125807b1af902a62838d71084e13d467c80d1000a327401a8c65025e00c4642407d800a327467c81ab1ad24e7c0d18cc327ba00246bd80d1006a3194097803103a2126416e8d711a56109c12089970efa28c41958189057e00240028c9d006a3194097803100862c844f082f51afa0a0c393825d00f901ee25f8d5a80ef054c03880c31aea001464e803518ca04bc0188043030206546618bc9035e06c40668d7b185a35a48e2871d202a35c40048d5b084e092c70f80770f1213d408e40718186001464e803518ca02a40378071087a112c6b891591afa35d40028c9d006a319409780310f0a1e243bc807b0bd2356c518832b071101ee06880cd00f633e2054c2bd018635d467c80d10151030e0028c9d006a319409780c3198603c41548d01185903c622382bd19f103a60028c9d035e03861ab8d7a818706042a384f5000a327401a8c6501d6)) (q (ReplayFast.packedGroup 6 0x297409a8a7480db134c7c188530ff21b149c08c771dba0304276824f06260c5c86040458dba3e2a01ac035131601d40368981093601143a286d9265a261a036c03500e225f44c28075131a262c7e6886d0e9e218c7348f1d13061604036898900c712c440a40459316261403a807112fa26347e688690fee25fc76e85d3006a018c1ff8c1b0df6126c2c390250e8a261c03685ab0b3a260c36984d31f4a25e201ac06307fe01c44be8075131a262c7e688690fee306c4bf86c9131e011436b89811f021bd4714898306f21c1c57284d91ba2261c754817503be0f3407e93b1046600d2031c07112fa261403a898d13163f3443487f70fc2306c4bf86c926ea13a40318bd71302133c34f84d309aa3b744c1824f08be2b946e8857b130e419c0ba9333131225ec036873f01ee430203ac98500ea262c03b898f00e225fc269807f2442192c39e83ad078e0f0c4bc897b0b8a2f549818977130e0f3411b407f931601dc4c7807112fa00644ba862512fe262425884a7108226040b3898680ef25fc038897d131601d436b84d3248a3c6a03ac575130501c62b9807512fe260c269898500e2262c60d86c51006263c7cf86d71f0626343fc885309d2471c76e407580e201d42a380770cae2b748164077931626044c2858f0e863c9203ac985130626044bf807113161b1422b864d1c1625d403a88570e7a26340c98fe880e32614233897f1116221c0388077130214ac2bb898d0d92262c36d857313063d44433882310aa2b246ee40778aee15cc03b812b130a01c44c480771316260c4bf86e50c56161c4bd898d0d92192c6d88735079a5184369831905b225d4813871510d21a84108407792fe263c2bb898d0ae6260c2698f9f131501d64c0898f130a260c2c78131081e4a32038c97f00e2263c03a898111de01da03ac071131e25ec4bf807f12f21b3418985731306134c2098075130e263400c8975075e2654733897680ff01fc94b898280ff263c03a80778aee263203ac63f0c360abc20a8f810ffa0f3404986dd015e261a038c65d12fe01c42bb938a80e315dc4c289810a5625ec445898d0d92186c9b2886b10d2218c43687ab0ffa1f843dc8e690e9e41a40388975132609ac2b9898320963a744168ddd051e4dac2fc84b7287e063c106833880e32634364936510d21f849ba83ff08ae21b43a78639014612042558ddc80db01b437388c680db117c4c5898d0d8625fc036898111861b6c038856f03e61abc4ba89850c463fa488788690ba61f849ba83ff0b5501c63258db112fe05d41e68159131a1c1c4bd83e30dce20d44ba946118fe09c480684df03bd01b64bf898d08be192c3838dd109b2442c0ac83cd02ea25ec41a897524663b24a30405590d221dc7c24045931e26344c593b913061b7c27a86fb09a214b42a389850e7e2cac7ca8f250ac6180c0188cd501a241a4076919b0ae63e944be88691f9900c63fc87e11b6e21a47c24003828a05440cb805500062db45b7803119922daa018c14500062c14018806f16f61a1c8ff8457061d000e0fb803102a201c45838075000601fc59f84871c420c3a001c15100e207dc0018197025a261402a8153176607143c88bab01da05841c5804500323cf466c404580e200c403a806d008a497203ac1f700060544038812d0062261402a8153176607143b88145173601d459f9405230101d6247848b01f6147c4c0407180aa03b4001803103ee26140cb8153025a046495391570f120ccc3f28bc3282614ac29a8bbd08ea425c21c83eb08222efa02ac031000605140a8814b02a604b45b08b5516062d34077807116a601545b2824f0dde468a038c14b028a2d3401880750f1201c4599848f16c501c6062807080eb052c0a28b4d02a62d8400181f7130a04b49f5852b12fd01c63b99180806307dc0cb8003028a05440a58153023a00c45a68b7516da2dcc5b7843306662dec03a807116d6034c125888b257101d65b7815916e20e3c4bd8fdd12f101c60ac806700da014c0d78b3516d22fb40638243257100c608e8003032e05640a28151029604b4033806d01de047c0188b5f16ce01c40d78c8b00e901c65ab8b59071e01c44bd40758296000c0a8814516ce03bc096806d02321e243b9836d00a61ccc03b8b328063019c0a9814b02a2000c0cb811d023e02f40778985025a01b40188bb117562ee40e287710f2201d40f780530e662cfc03bc07f00ee058415f838b07d107be0a8814506d901d60ac81af175a0e3c0b0807500fe4f9459f41c58ef61e1c852852b27d506be39981c48063054c0a581510006065c05e80ef025a06bc0188bc0838b0b4419e928a8063261421980310086416c953915728261e2c3c48a2727022ef43ed85a5178e093c8b085dc817b2ecc05e8b60823f065c0a8814b02a6071408f8b60838b000c4c2819702a2052c09681c516be2e8c5d88bc104963eec199877f21161f042988382838b03bc021800302a2052c0968433038a2d5499c8b530496221c3a5878320b5071621980ef0086000c4c2819702a204b401881c51736034c0f7908521163cdc27386c1049a2ebc5c585a5176d07be2959156838b00c421980ef0086000c4c28197025a06bc5ce80d304963cdc29588bc835f000c719411d828a04745bb411f9766081c5d2411d832e000c0a8814b16c62ed47198bc4817b) (ReplayFast.packedGroup 6 0x18c4668fc3191a357c6b084b12031018e19580631fa633ba031c65d0656018c06e84b119de341489e84cc81bb29749c08d0880c73d54677405f80be00e401a803f0d8e2b9c0318a6f003226d42ba8a7f265e28dc06e86f510aa393c6f980e881bb0f0c00c89b50c3e1a74a228c6103fe47f44f3815904ce19046cd80e880c700e436d8ae700be1b1c37a885d0e9e018c074405f8aee017a040c2ef13b9017e2ba8019007200fc02f8717007e00e400c857500be1b9c2a3803501d22b9c25887190102410406e8593104a208c7278ff914fe49ac53840818cba0cac381830927a64e546a383331f7a044c62e405f8cba214418493d3001100e601c905d007e1cf4325857514e237dc2bb83ad078628e438083130b8a4c0c5ea89e9079a2a3c89387c702e64e3a01cc03f00724e04573881f14ed00e601a85530032020401c821b136628d4189826b075e40243e5881b1ff2197a01cc03f0c961cf400c832b00723f4c37389990b8a1cd464a814f0d1500e6269803f003200d4363832b133217142bb805f00721e94276844f0ff2278c6e18a3280bf1cf432586e70e6a17144cc84d30c52154c381912f0d9e4bfc9c3801d089a155440b87e109d20ffc79a820506e61afc2898fb4807300d401f873d0c961b9c39a87032606017c2bb83cd1332154c3638155065e0ccc01c8a33222e3bc20aac64b0e7a18a40aa93930e0611c49ad8cbf1846069467641559f86065c68c8d568103006401a803f14ee26f49978a3f0786020494f414f84c63f4c64a8629227a1c0c9548f030532080c20692d8807f053c01f92e5003215d44fa89c304362a5c13486ff27e215dc5368bd5089e37cc3128e2d1551053e00c803f131e00fc4e18a45075e0c4c1358a7d25f6194a077c575136d00fe01a803f00320554060857502fd00fe00c80ef029e00d436b8575136e086c972862f0d9e4fc49c089e90c0215dc80f864704d2441c530887910ee00fc2e986250f56274c25583330c9a4b320a7c575029e006401a817f0182055651a8beb1365053e01a86d701de15d4538862f0d9e4e0496a8877203e4b944f440ef8aa6086c060c6d70d8e31dc9c080c1065e03bc2fc87a4826b00644da412d8c7e20f4332412b861242b4004406b863204948518db3047201ac49241218786290202cd36f15aa008a013ca4118c22a92010c0270042429c02c411f8db61b1c189839a823b00644df826904d627c41ee8a4080c31c4438986990d3617cc030839882371124072805682330c4c363884a821b35643998d54820303744ee40fba70203de36286d70182134c63b83111f060de41a487f9253103be36386d70dfa134c70180ef216903ce268841281df1a8c35285f681bf2b2c6f28af081b712c430e859d0baa18f442092311496272c538883f0e0209ac9cb40d391024e947b140c7a52e048205bc0b70979019632d8064818b48ec29240bd8a624d4a05cc9f501533f1c4f840758c4a36fa037c04b00ea01bc779831b07523bcc482870927fa1edc0e9944a80eb01bc18d804b1de60ea43488c0f0da61c240c3834923721404281938480df012c037831b120a1b4c3848075030e0e941d490c3069e182c30a827f05c2043452b407580de01d40c3923880eb01bc18d8fdf0096241418d8347015201d413c83a12436037c93a85a5002e15e494b83d902362fec01a40a980de061c7ee40758636031c06c8a251b963852037c85706360d3403783a904f2037c0cf406f80961b4c0378f9b1c2a490493a921b05c2153403a87b727f901d62b181690b1d01be4828709074201bc8fc944a80df012c037831b00ea0d22037c06f0e121b4c18d804b27ba02a2037c54707420c6c1a4804b00de01d60b487b706aa4f74862406fa33e51d2025d1ef017201d401a804b00de0c6c3848f471e7a048498980bc8173039486f800701ed01d601a806f0172163c2af804b06361b4c3848175074a466407c81910179012e05c806f00961cfc73883308097034c33e86810d0e01bc077832b00963bdc738923f018a00d46128fb91886307c3778911121a27e40678074818b1c2424380db1cea03d203ac0c51821012e069867d0d0e19c403780ef0636012c079923f0e12061c1d285cf06be066403a40f38a96061c0254075918635345ef8d7705120552025c0b900de1cfc069831b0d0e03bc9b987090aee31f40cf81691d864ff41de9471009601d2069c6810ce202e418d8191069247bc0a740b98dce1c24369831b0d7e02e42af84df1cf60c040bc867d0ada007205cc04d0da63a0c2bc406f86361b4c0378e83009a4ab42bc406f898e02e4482831b01f60ea403786d30e1213bc1c880d501e6085c06940f388ee15e206ac70909de0c6c1d48e1502020824069c17100e502e638480fb06360ea40378b450e7e131402b80d3017210c410b80d4817303cc05c825b069103ee36982e080df019c03780b501ef044477b40ef86364fa48aa834881a709541288346818f097c31a40bd87522fec13c80cc816b0e141c38056815f0e24746928e810f3454043407f8fde12ea03bc4c128bd01c605a85951b6609dc13d832521f100ce53c8a350dae01c453d86c31fc600cc64783b1071e283c819810f14b900ce361911514de00cc0f289e480e300644d986d700e227941e8822e80e300644d9826b003226cc37f8577024a)))) (q (q (q (ReplayFast.packedGroup 6 0x16e01980628073095c019c027006600e4023857514e6283c538821b146a29bc53e857714ba43f42278a770962161c43f803502be3f9c94089e4806700e4391857514e215dc0198a5c807315dc9dd8039008e02c403683c70aea29fc5308a390c4a1c0c27784dd09b6133c2ba8a9314c218bc6fb82e300ca43f4548805b02ce2a3a032c62f0aea2a4c3818a970e861b5c95191e7151e21dc03282a68163011c01c806d0aea29fc376810880db15d40138a12807301b401c8101089e134c02393fd07864b940138555102e02c45458a1f024e0372058c32113321b9c1ed885f01e61c5c05840f3950e0634542406d807204049dd8a4f0e46009c1e1932525ca00d41ea81d901f6276201cd3fd022600e40138a0714361b5c0364039822600e407941578db249ea089c039022629141e380fb1481044e01c804702262a2c1e380fb150d053e0928a8282274ff401c8101029e044a0aac1e50069053e38184ef09b61bb4317806502a9049e3f083c70dda1b4c3148ab327021b1497384ac82271894227811301fa00d45278e9513ea206440e831f10e22aa41368641265a2aba089c44f078e1b4c2698555102e206c43d80dd0c52053c1bc811315664e0496a411381f64dec4f840dd80321d0c06e80fb055500e69fe8101008e044c5438039031a2a1487e8a10822704040ab8127103e189402d84d302263c6a093c1730b3a18945558a410c7a09ac942812682af04040ab8167154905ce87e80271435055e269844f0aaa063440f8113902e1f84362805f07fe4e0401c87f70dce0f0479a85d30dee044c1bc84ac82ab004c26e82e2821318bc10e41018202009c0238a5f141a0f1c08483c70da612bc5348a3314da3a0c53391af0b0e21fc1f180bf006a278c5328dc310a624b20a7c3190dda2694510834715ee4232080c027141a011c52f810114da0f0c084c0fb14d104061e186e507b6060a07bc625147a0c7c08040498a560122074c0ed1dfe0422023d3fd0aee15d40138047141e2b4440b862f0d9e49ac50d404789ea1b4c1e38577008e03a43148e830c223c7440b803301ee49ac55940f789ea2b9c78e881b10f603dc9048bd5154900ce2ba821b14fa28d4019891f006903a602385770da613d4573814f01d23c7440b8e690c5e49ac410900f155503a62bb84f501d2299a0a7ca7914ee129c52e40478aee1b4c2ba8a7114c2011c5488575096214ac549862f24d620942c940478aea15dc1e38a930aea1b4c7418a970c5229c493588771d1e2f545474043808e010c27f41218ce60ae208ec6570395044e0138a1881e7009c50f40ef8abe03e206fc2f907050086010851a81bb0c2475d8743001103060af8dc310c61c3434c869b2026155a040c87f006901062c48a36807f00640774027803200e41958703153a26fc2bb857514f229a45498df3103218bc3678027156601040608a4f1556099c08e826b079a193430b802302420c9c22e9266804f00e453c857714d200644df85751526009c6f988190d9e18bc3f6844f0c4a2a74195803f006a4cbc0408a41244237dc555909b09620c9c96b846a807f1634013c039004e15d4549811d14f215dc5348df3103200fc060c03914d200644df86cf0c5e189454e832b00822aac05b8aa50b96170c2e640b78b3a190c90c403f90fe2aca013c5750d9e00e401a8a93010200fc5208a79153a00642bb8a691be6206440d87fd10f602dc5598a4f1d1e009c0ec40b7953a39bc74189f11d7606f4555403f8072006401f89be810300e400c89bf024200fe9978a78807300fc43f803880c700644d9403f807e15d403180811472030451a4081807e018c01c8081018200ca040c313007e02042ba80390d8e29c40928a8f016e03cc53f40b78072079404040a98dfa36dc7df875a81030204031803f0dae02a405b866113b902a683080a8816f00fc2ba932307a203044f2408180c600fc2ba80b70102036e9918a38810302dc01f80c10c8a020205bc03f10ea1f1403180190aea036c0608a350f8a006405b40db8ea228e205bd0e91365020651a8063a64a00e202fd38125f900fe2bb803f151600e49928aa1003215d4536805f0e862abc15580db096201c406f405f8656006401f8a8b0dda017c4e18039264a29143678eed15521b643128575152e113c376803902520ebc18986ff0d8e1c0c2c481e513ea0c7c51687c90eba056487484cf079a1afc9d881e7064a02da02fc59d0b962aa201fc039264a29141898575152e2a8400c86c706561b6c2bb8a6d1eb6129c2ce8aaf15521bac2e54039a7fa00fc02f85870aea017c01f8039003200d4031832b2502037410a93ab2702134c37f80bf25d202044d786f913750206997808081bb197400c9281061200243728657235e4ba400c81e90e0615dc38c871b0e2e4d2465d8e2306c2067c28a857118a21282031c03f00720374031865d0226343c2ba801925024b249d58ce8822719748ec8019268e3f0c2ba8a7125024e049d58d4c80c70374031837900be00e401a803f0aa6006424d81131f86053c10d89b30c3e46bc1e69281017e28d410a8a75075e09ac6dc92eb24dd053e9c0871b0322055a089c49b0cae006432e911d25024b24674821527023cc4684859702be47942bb8827262e26bc519866b19ed037602f8587007d018e01f805f0b0e15dc19580390cba) (ReplayFast.packedGroup 6 0x94a025c2a9079a072c14c89f101721b0c43a874d1f9a278c06289a91e76373c1d6804b13b10aa60e592c313ea2764365840913d24454154429985324b0c12b89f50062072c4ec8169053237144d48dcf10c636dc54682a9a3c2279a14cc25700620f3405c88750e9a072c30d90d113c909b60cb830082ef057c0bb405f8d8a017a09ec3d3027903ce22b80f2846f05bc14c40d5877203520d4c657055101ae369806a81bb34c406e407d82ea01f208ec705023905de6fd83970be64a5203ac44f0c8e1cac43a8e4f0aaa1a8c34f807482cf18846fe41018dda143207fc613239103ce31589a0806300c453b40f190523f22068c6ed1bbd02a61d8826c80170c849a081750015022e37d874d04d22122041c0550df602a4425886304d101c636d9381100a208c42a8e650b26165c9328115035212ac0f481ab06f2321c11b83710116158c07f403181e600d40188a9110fe059c3648071155e4454542407189a621fc07881670d922abc0228867154621d4038937b13dd00c62908a85006221fc5574031953614ac26880f302ce1b247ca86df00623e1c02a8ddd100e034404184fa81e303cc07883ad006a28fc080845b152104060b382dd155e28fc07980350d9244548f08a8481e30b740bb815901e6040400282b9147e412401a83bf01e10ae651f80f30a4600d20bbc2b905a20b740808a3f02ee0b7e2c18cd685bb21fc168c0f300690ae615c8a9081e3478412b91ef020203c215cc1670d92267438840f382ce0b4451f80f315223ec401d81470572299a079c2d1147e03cc542816705ba2abc80d823d252e286216ec0f3150a0b4451f81670afa15cc5338621252e4a0450c913f13dd0b4616889ef01e62a140b386c91e4e2abc99d8a9109a601146308aa285a30b44548816710ce21d47e48aaf01e6200c54242d1a75e03ce1688167155e03cc5488fb114ce095c51f803b028e0ae650c810f137903ce1688aaf0572095c51f8573153614ac0b386c90e2221b43a78593095621a44038a670c42160422f80f3269e4a041e6840f13de37b43508ee685732a6c1688167155e1b242b98a671e5e21a43f0937507fe095c51f816f1f660ae2168ca9b0a5613440b386c90e463e5436f911500aa2a4440384fb03563fd4310857305a100ee0af803b07620c4c2f985f107321f3493042d9a8e60d546b242d5a092477411c42d389ae3d32069c65701a50b0e57393fc857b1b5c36f8a86857742240314297852e304a11fc4790051089e9fc90f081b3094c06c8ef2835f1bb498741798d5a29c2084c64d098a183c3db40fb99ae06c465640e58196508202ec05d088e03940a98fcf00ad01760a98fc10586151c084858b02a603ec5a783892882478401f82bb075a065402e40fb83f20b0c2a381090b160af4369819701f61a4411f84430b5503ee08483790a5207a494b83191cc2089c9fe82d301f605e43618fa70e1905e65498e9d14f103ee0318179022e03ec0324179835e1b147b0902502f10b4e5558aaf152231dc53b42d194ce079c4778a6c859f045c01c8deb00d908ae115817e858704240a981f503fa463432581fb25e2151a15ec153237d09de07282768577065c1214109857604247aa9015070a0cd215dc1f91f850ae61d989bc84f71bac2e4421b84364ff213bc0e301ae45da009c27704f6004a15ac65d02023692159c1012666001210cc6af2665078631081e081ab09cc38484ef01aa086403942b18da60d3c1a985848553161c25242a79c624d92063c7071e7a031a151c47b033d0a860ba8126853306e450941639c7e31645c48c1301da3a24233812702c6456a14bcc410b2230f2012c0251e1909e61ea9049039509b60c9905280631b2401884ec84d31a5c2f64267800a32643998c9a804318b43828021003908f649f8875076241cc74d8dcc81e308cc11c812b06120024078823d22cd09962c38f0684c705d48ee425d8da622e212cce4f0e9a1ab212bc1f51fd509564dc806c84a73bcc185921a84a30eec03742498c16182430390ab0cf6431a123cfe513b9091619083a4848707f40024241a3ea079a11ec6cb222908e61038558846f30346178591186101f61dd830080271c1c13280128033006403e423380320922117c019279505be00c816e837300640dc422d80321cc2115c0191da5087600c8cb48437006449d421780321cb210ac01927ed084600c944a841f0064693420d80322812104c0192715081e00c8f16840b006456f41ff8032294a0fec0190e7d07d600c874483e3006448a41ef803227020f3c01914d5074e00c8918839700644f941c980322aea0e2c019141506f600c8af2835f0064569418f80322a9a0c6c01915f9060e00c8b0082ff0064521417980322bfa0b9c0191569059e00c8aac826b00641e5413380322872093c0190af1045e00c8a7a814328dc0508a3a8227158c62441098392001a080c0190e8103ce373900281bb13149cd40b1a74632b2056c355247e3662036c019153d019600c8a9480c70064558405b8032323a023c01927122ad201fc019022d00e600c8a88806700643a080ac804f0c240994019807e00e401380330032207c4de403f806600644d98577007e4ff40198019008e06344df4047806600644d840398066011c09a4027807e00e40198019004e26fc4d5805b078e03ea01fc033007d)) (q (ReplayFast.packedGroup 6 0x6240c5801d002a2d6c08982150606033469d8d210b5e305c1018283024633d46708c0b1706313400741239d5e31346bb409785de442c01488471cee136428e93fd0e0a4f0404b813b0ad205d494b919902de048c10c811308ca15cc1708377087610e402b85af04424e1a09dc2ef07c6442a04bc2ef221600a442384d91cee4f049fe830302ea15a49998113252e05ba014c13b0a8e463401491bf0292054c29084d926d2062c01a82f90afa0bbc885845f003a3f140bc82db03a100a604b856900520b8400e40978a8e13649b4402985de151c88584d90afa18542b780970e3e00a204bc1bb1f8500a630582ef0a8e15f426c86150ade442c19f8fcf231a025c1b5816300ae05240b5857d05de442c3828035005205e694b815a812f151c2be84d90c2a15bc0c382ef22160cfc7e7918d059a0c1c14993dd04e250a491581df006a3c2404b815a82770bbc73b854681bf092c06f4121902e21a4484817881f70bbc6d840e581f6362a06ac6e70615030e09d82fa813b00d40fe9472812f048c02b406f877e09cc8fe80972472062413983bf012e385491d80d506aa0cac141838b00de07d400283b70fa21d9c3e7877b030600d491c903701864f7404e80e31e8e0b72061c005018600240728b6714622dea04ed191013a0a1a06ac097247248ec95883bf02e2061c24a406f812e48ec91c817125620efc037849502fa07f4128406f877e025c13982eb247205c49588e150da60ca4384834f01aa496c0c48121030201ba0c1c0972562119c093409784e60efc8fe85250306098c04b81b50dae0efc139832121ea3d4c1e681591fb629843108ca4836b060c04b86d704c614941df83211ea6056413990f5079a01940da81e6837b4924025409780c6025c1318525077e3ddc5348a931e5e218c1c48e6902b23afa0dac44f1f41060e0b98f77038a3cbc4318e6906423d4c9a081591d7e2a5a04bc26304ae060c54b8525012e3ddc12b818323ba05645368f2f10c639a475f4183812e060c19091dd268205643318a928307025c7bb82050b8d025e04b825702e5025e29281e70c7e0efc2928263012e089c032815905cd025e12b8183037a072454e863f089e187425881b50fda1ff423690d9012e0bb47e84205877e0f3491a41c58a4a29b20aec1cb2046018a0adc16f185504b60b5812681d71b0c36381c4816f362c0d98c4480ff08e442881730c7e01fc01f904902b231840ba818f00ca1b7439288751c9e401408b407f840a08e442881730c7e01fc0c78c61074501fe11c885102e601fc05b9057045902de11c885102e61b742da832b03de187c0f881d3057e396443c887710661ff43fb80630baa49bc09685bb0b72363417882f3084e084c68f83671b1248a437986c5022d01fe11c885102e60f3472c8879106601fc2dc806280ff07bc11c885102e6074c0f883cd07ae05fc08b807f00ca4a5c72c88750f8a167431f8879202e09ac1f780b726f20e4c0ae815b062a00441678454816f08e494b803907ae21440b983cd1cb221dc3fb8117073a37e4031407f8b3a18fc72c8879202e1ff413588750dba187c05b815f0aba03ac5fe839d062e0c544188e39210e08ec21382f300fd0e8e42881170caa0e94383806509a60e8a1d2c6eb02e605fc1e98117201a133c1d19297007238dc43b89d100c50e8e0bf817326560192102c035022e08e442881730c7e07940928039040a063c39288770fee4acc031439d8baa0aea1cdc6c926ca2004834415786f2055a18ec29912a50c6e18d86d3063a4ab4093431d84ae0132039c31d00e50e661708c7485ab1a9c18886a12269089e0fa822684af197412b400b8cba002a113c65d05a900ce32e80328063089c0184109821200c206cc0d900610ace32e82b284ef09dc01840278cba009a132c26500610926124803080430084018425184a200c211cc65d047104860908030872f3bec018412b8cba04aa00ec01d0061073e0e7803080ef01dc018406f80de00c207ac0f50061007e00f8030872318cc01842338cba08ca155c65d05550136026803083e707cc018429d853a00c206ec0dd00610e3660c803081ff03fc01843898a1e00c21c3cc0700610e167ec80308707483c01843819de600c21bfc49f00610df6962803086f736b401840f381e600c21bbcb4500610dd663f803086e330d4018436f92da00c21b6ce9100610ab6156803085ff0bfc018436b961e00c21b3c65d19050d86785803086bb4a340184231846200c21adc8d500610d5e9ae80308413197410443538c9e00c21a8ce7f00610d366ec8030869323ec0184347a59e00c21a2c8e700610d0e95e8030867b39ac018433ba46600c219cd1f900610cd65ed8030866343cc018432f867600c2103c65d040d0c966cb803086473b3c018431f9e0e00c2187cf0300610c367568030861739ec01843098bca00c20fac65d03e90c16342803086071a0401842fd8cfe00c217cc67700610bd6326803085df192c01842eb8c5a00c2171c62b00610b86313803085bb197418642d185fa00c215cc4c700610aa62628030853313040184297860600c2129c68f0061058e3468030818b1a2401840b98d2200c2025c87f053207f402580b902d206842b0924d1ce2478412980d9033a066c0cb8fd31bde00549fe829717ba22bc7718162817348ec9cc825103f2) (ReplayFast.packedGroup 6 0x6445f18cd71a1e13cc85c813f0eca3b14984880f0f2a10dc2a08e17034e0a9a028c01121ae4e7400d8b3108ce01440cc818703222f8c66b8d0f09e61d943c3889f195a02140948a8680a3004486b8a79273a31c4294801121ae000400285730036186c36490d1054e4e8443686dd0e9e164c2cb84b900a2198c53f80bf151d01460f483cd02b203b4374819f2336028c1da89be80234e7400080050ae6186c54b8a7d09a61b249b2886726c2115c434882302b21f8400885290b2e13b40f48105033e028c23f82ab1f5e011a008c573152e29f49b288631cd236ec22984510bf2219c41f882f0c364d84490801b08ce4e746d485350a7200440cc819117c6343c85c88a30cca09343344011a73a36a429c85351516248448e846718e23dc4076847508fa0ad47f88be309722aa404d87650fae00443ab91ad0452175c2de400180364e745988467033a065c0cd818b17c6343c6388cd7019213cca058ec50f2a4ef40d081a71c9a06941538c45151608fc00092de8037048c27a861b08ce4e7408682b5025e11d423d8da91cbe36545f1852b0a6614bc53e906b0dbe38bc00d845101960a240288f66825f14a40918593104620844338db7151a29f2091c573152e23bc538410d821a4e742338547095636a43db852b032a06440c08be318e2030c66b410d9516435c543406182be050403040f19c8a4ed2048c8771f12045a041ce8f031d01260b980210066082403680650072012408b40338066079a01dc16b0b0604945774033806600ec0404033806629b2021c24f03d500ee0418a0d006629b40218a3314ba00ec0108a608107020c0198a6d01221ad40fa8e53006629b404181f510a2278c0218a330182298206cc61b26c102460198ec914d9020e0198a6d008628cc0078a61028e26c404189e3133e090411a8ec8810729a40198a6d001e29840218a33028e26c41688143075a2bb4120404394c6010c0198a6d13aa2982021c033008629b44d883bf25c1010e311803314da4ba42c38a6914be1b0c0a68f728067079c0418035012200cc81489e31f9221d43a690d114b900ce0218091243a318401988631b6e13aa048c043077e3d1c021808304c600d40f391dd02b2298407889e28067079c7bb80328107010c1ec80828067079c0198f3b1361020e0f3804302d237147ff80332492012c3238a0d2052478436582c914bd010e519804307a600d41e881e714d2298c4f186c3010602441bc80d914be257c4298db7024a13aa06cca3300860f444f183d302a902460f38a3307a2278c1e98035063204945328643257e40a49aa89b081072974519804307a600d41e881e7141a278c189808303ca297a041c6c90dbe134404140438122010c52f9297024d02460f38a33047a286c0f38a331f8e21d43a687c504823722021c6df03ce1ca443b887b0fc2201c3a78a5d0d92134402193fd156e23bc6ee8fad26c604bc53440278422021a00cc0d9001a07f412a8217019a048c01a802d021a05d4861922d0602009c00c88cd26ae47640c88fc3044a15fc048401997f6388c00c4027851649cc0048381004e081a091c17104fe48b2086c12701b300340fe80cd005a085c2b980f9021a0c9c152811326ae0362089c0351df2259414c8390821b07f410b89c501b24d5c1a280fb83fa00d414c833908ae0e441d08bfa81b307f418740cd9ce2085a019ca0d2886079a016c2171ce200340fe802d042e00cc903947101f2023617a8382806707f491680cd00660362016cf47042d003610b8e71042e413c0868189042e05c40b680fb064e00b4373825705de1cec00789c5235e0c848fe8873001a049c046829909c50036244800d0836232c1bd410da082085a07dc3db042d03e612b939d00de00ce01980278466435c01340f588ea1eda070c7050cb242ca06ac1fd0189034e01c8473150500863738020812300243b48f19138d023619c808d0532115c0e7809104fa05b4205802c812315cc048409982e62a2c5368f571565025e02d8004811f0cec24b830c80571b4c1cc40298b0e1b9c8d783db093607d41f186570e0a115c132829906720b8c156833506ba2ffc046837b011e0d0c172918d0b42435428a832f01c25132010ce5303fa07d4007401f9eee1c4200ec3b1046d003e2c0800e802b065c002400f801e3744177800f002a00746d88035003e0d7c1b280d508c6034c1be83030bfd007e00786e72502005400e803527fa00a43828dd126d21abc00f919d00ce0b8407a401f95ce334c68481ed20a2329a00ec2ef25e90056007826d032e03ec00780150322007400f816e803b1ad4270819109b203ec504800f08c6159435780210d7a007400fc50502a240541f290df06f900769fe80290ae6065443f88cd25020dcc9ab912f003a35bc21c836e803b00745738c62803b288c14289ac802b4da4007c2ef1b62060401493fd001e05d42b3870502d600d40c3818b250203e40ad816f28e2044a007c1cd001e40ec03392811eb20d9406a82ef223a0da491f8355005206dc00a83cd27fa1c142b38569201a466410c816f022604342328189182e0a7410a830306ee33c45c68d3b01a6007c01583f105020a0c0918cf519c2302c16089f6801f4ff401482ef0e0a39dc88584d9108e14740e6809906aa025c0348ec906ca4a0488e816f0ae60b8421c85690302))) (q (q (ReplayFast.packedGroup 6 0x29fc54984d10db621fc3738025006a36c4047807113d21fec3a6808b1392414c1888237075a13c2006c00d00b61b9c0158001001e007c5388a7f1526048440387f725a2499408a837920b1007e02d8001005600340308033009a3ddc171817b20ee2b9c2a3887f006a003c0908259003e1f8441188630b2e39a42ab81a500da13a41ff831d068635dc5f48c2880db29e40c98a6e80c3507c53c8f2d14dd003602d802b00020034026803300c21b4c000800f14e229fc5498fcd013621a2030c00100b61b9c006804d1dd6133c0198f1b103621b47e68fb114f1016e000802b0a8e21fc01a800f0e0a1b9c012900315ce01841d6800d27660aec02d8f3d0da63b2488c919d0ad631ea030c03500c229c453f8a9301422422030c06100da2902015c87f0002003c015800d06364ecc02d8fb1005300a4019402b900646bc1e6858710fe00d4015817714921c4401480bf10d600cc07b89ae805700040078a71121221a43f087f70002003c2ad8a71235e0f342c38a93147226dc940871501021a9c350802a810300040078081014d00361d6800c814f00040078a3881431d34038409f8a9e037a04dc2e124d50216303860d018901fe000800f00c901460998f3303950076227801d02cd00961f2803507c60f6c000800f079a0b0c02493fd004a014403f808180ca4384509407f80b200e4099811f0395016600e814280a307fc0bf8a39140e28dc075819309ae1b6c0a6801f04d22174354832d0de90096000800f07b60f941f1804927fa0b0c37387050da6403402c802480871b6c6e1882110a6164c2cb86f51d2e10d40214025899e00d41e6802500da49dc0288065136e29fc53893b30db620d42658f791f5101460008051208e049c9a8833880db05fc51c89af146e28d45248fe90db64fcc4364059a01a0f141118ac507ea3eca028c547006a00040af8cd3041e012e0798126809300d40318a9313e22904543814709ae26fc0308dc3075a00743fc831914f21b242784041989e0192008c4d3013d002e02589dc8003021400585730092000454b863f0082004430d8a9300a20ec48f54051800201245098a971526004431f861b00a24ecc8f54049809207d442840498002012402c81f5025501660408041000201244f480110c3644fc5098051821e002a024c57300150106005939100034ff40288035000205a482480f88003014401a804900160044036887f148a4454020800080a3021403f80110092002c028845710c621b46db874f0b32165c255852900b218e451a80a101b2056404c8a450e0a195c9ac85870402075c080409981e23f2420f8db313b9016602888631b6e0684024809900b2291204cc049135e01fc028886d0e9e1664255859710d61ebc0058457014206a48d780a7079a0b2c1f189dc80ff0044024800b08ce07a403f84ab096e1644042805100da115c43488630fc239a46db8099148a28d42698dbb01b213a4276845102b2069c0d183ff002e02dc3be93d70656026c01f40b78fbe100a04dc105042e04d404d8267033e151c2858bff0351005e05180170239026e10b81351ace312204cc663034e293203fc00b00fe0a6c07c408581f20a6c005407f80920144436874f00fe3c8c520407f809228d2036ca4900210146024801126ca28d2024c04910fe06841c580110c364e74028803f065601fc042936500da21ac431886d1386011c11987ab1cd21d3c13581e515160e6c7a8904b051e4daa042c87f0016004402d8a7d027200042c48a6e80a3014403fca73009221fc550838b0022186c868937110c62a046db858903ca02fc4f58e5915310146024805100da00449b2886d0e9e21a43f086c9001618e4051887f0002162454593751bba0ffc77a406d80224d944318db7009221fc005937126f629343318001071e1624069812513cd014643f800b002229f4000858914de44540878f768093002c22b8011006a057c33180d90182051c53e89e501c226ca010ca45129a00d2005c1270092002c024802114fa0044550936510da1d3c43487f710d61ff43f686c9006612c45228921123a4e7430d86fb156621049c08aa90b362b9425a8a8b0a8e0264268839b0db6257c595824f0bb2046409b916c8017095c9ce800a809300cc0248a7300a229bc05e8a7880930124028d29709b21c8c22f933b0af605bc1594049806600447b5886d0e9e218c6db886b0ffa1fb431f8a8d1d1e2a0447688f1150612c487590d90b2616642e9824d0a7214d425a90ab271a3a1a00dc279045900460088723009215cc008872304ae01240fa807f021e04cc42881cb02fe018c032887f093600d408f8038802305cc031811700da006c01c80110ba60ba200dc11700c601b40b986d715aa21dc3fb8edd125a174c812818e802305cc27a801b00220b3c019401b822e018c29684f503ea151c6d5401182e64ff403185d5031e045c29684d109ea1b1436b86fd03ea2a342a3887710f62cac42593f30622019403f90ab021e4d040e5813302de0eac0bf40018036119c9ce85730002004415790d70ffa0144042809b0cc6335c538818101ea3dc204dd39d18e236a4002846702b203b404d8d0f032a2f8c03c80c9056a030c76682a70ec20f341c7878d23e205846568089016d03266388da9095611d49848f710385026e0f482a325bd02166d48199030e) (ReplayFast.packedGroup 6 0x12ac00e846f019e4d2c46788ab007b417c480401f8002097c00f80e7055200f401080350073062c0f140218316515a00fc001068202143db818b033a2f74457807918d603a40d0945704ba4b1a00dc52927fa0e2c96e803f006a007c00d87b70b12053c4f3401b8002039c00d401f800202e415c801b855202d200ac6c3196e328c42a85eb220900469fe801100c614dc08b40118002004400d8065004200d402c8063165e2cc436b834501be00cc037844f03de410431280388023007c00d8065004200d402c93fd00be005428385090a16012c019891f089e05fc37083cd0022045a025c00105ea0c3c1a8829908ae03cc5a782610946014c35d40399ca2072a00ac0210036019401a801f002a000419281ef057204cc01c8da1007e342c00081f103a6016403186d70d8e41040ae81cb10ee0f543fb80751591005600080210036017c00a8519165a012a00ac021002a00d46548d0b260e4c7406f81ab1eb20f5c6c440158042007c00a81328073000417a82b901c60e0a00ac00703f6358c0a58c6f06660052018d28b192a0c848e74021803e006c010803100ee00e405f91e100b20194099817f031e0c4c2ce86dd0122396201cc021007101de0108589007100c601c91e103ca0302010c001003613d40108033061e0d4414c845704c200c403b840f022e006c032805902624ff203bc00105ea022c25180c10166372c92640318002006c27a80210066115c14c82f500b24ff436f8065073e135c40484f9081e0d742518031038e151c0c240218036019402c8f1d103621ec64480830c8e04940e5401f8002006c02c80db04a2038401080a5018202ec092801f006600e40328c890c86063a00fc00105ea0b8c1878351053201dc00f84c304c23cf470040a58042038406d8547043636246858da903aa07740ed8cd5014a3102010c0e101b600049fe85890212006c05881110aa200843db40b1834204a42c4832b0161037e06f805881c3000406d825100b200d406fd3fd01be04f40bf40df8036019206dc0e1006a016406f80eb0222054457a822d03d24ff406d887b0e9e03b4255859881db000406f82f505c20322075c00121be3a7c05c40e18036033206fc01b019a000400d806500b24ff401a91d901c20f341cf881b01be0a6408d84e50066044457a8ff902fd038601a801b00ca038402c822d07aa415c0e540e183023ffc0708cca81bf037c00081fb1d3e09dc06b8323071a017c30385170a22403206fc1971e790376000819d0ae2066406f8f3d01ba141412d8056803701649fe80eb02664a5c01c8063022e14dc2a384d11b52160c2b1803519aa006c06d8fad27b621da03ec0010e0e094403e930d0776064407740eb80b21bf49fe832b01d60a0c031803f26761b5c01c8531022e151c59584d11b52160c01a931f216a0572075c1ef00020bac195805904c605bc0bf8313132a072c137929281c3057c0bf40df833a040a06dc0591d1e1ca47e48fc7031a1b7c10640d18b12034206cc00105c20bd41548309019103560008231068e0d2487b833081a700040408344803f115c00f945e819b00040fc81f7024e0b8c17a829906fe032204dc0c11e52026c79590ef0d9606e204dc09b146e016c10e83ab13cd032e06d80b680430a64093400d801a0082064c00d01a9031600681128187003407d409d801a0272060c00d045502f60068242816f003454b4047801a011a057c00d01f902a600681d8814f003411740a1801a2b0a04dc00d13b5023e0069418811700346f04081801a07f203fc00d155101ce006892080e3003448e406d801a0fa2030c00d1565017e006858e80bb0034522405b801a2a2a02cc00d02e501460068a1e809b00344e14049801a29f2021c06f0199010600681a103fa2e240fb8197030206441218b7f16ce010c5bd908b06560ccc19b8040808703b40fb81a1038206fc5e88b4b1c7e0e3c0b087910ef645745dc805d06b22f845cc8107058e0cac057800a80832e4c9258bb880570034121816f00de410400c40298b1202fc0d7402582d6160c0f9401f9c4a442200ec8651f99005e310910e801f0194020934300de28e2006c00105de00349fe800f002e13d4373806f004a36c42a3887f006a00740bf8063022e057c0388e4f2095005e0068117001a007400b800105de4bcc01c401d801a01fa00bc035001e01bc00680010e0a00e40bf815f200a20744388587235e0e1494083cd003e0142007c87f001a07bc00b83db235e0004006811700c61b149c093fd001e01940f881d300721b6c0a6885d0dea0de49bf811505a640e47408ac9100e20947914017806a4ff40068001001e019408b86e705de05fc0af932f200a04cc40b881d1c9e1f843fb887100c6005c2a38039004a01c46d840178002018c362938102fe003c03280170396216481583ad05a9005e031870507c64a040358d1302ae063a006d3fd10fe005c0148035002e46bc1e680010e0a00341c2806f07c6007c0408fb1003a28d200fc705078a0ac40398ec8802f21fc573801f001a01bc0008035002e29e451a88e511d229bc361805901523cac1e2804300660cf44f24017803e151c006803500de0004177800f0e0a1b9c0128db1011e3ec44338049006601c414c8017146e279c1ff8dc30ff2017a00fc0010a8e0034037800f05de1c14538855b1472)) (q (ReplayFast.packedGroup 6 0x443618fe910c639a405b91e1001e00cc6f98048801f0004005806f0e120b8c187845706ae034c04a935701860312006c00100161c2400180110db61b6402d807f2676478420f80b701e63ca4019400b8002000c17a801127fa002c01f80a7017a003c187836d0ba6005436180331e5e21a43fb8e9710c637a473480a700b600341ca80b6802b000400886c305ea4ff4005803f001e0db42e9830f00663cbc43487f70006009405b8f291dba0122007c0010006002c05380bd002200fc14a8375016e003c01a814300b9003e00080030016029c008803f017a0a541ba80b720a621ac3f6829f001e12ac14c8305006647dc1ff92aa801f0004001800b014e00449fe803f017a0a541ba905310d21fdc17582f50d8603242e98e9700b6162400d81268017000400180110d864ff400583ad032e062c82988690fee0364007806900ce0ae400a837912be005c17f933d003246343db858900b5006601a806d010d005e00082b901190056000800f0572002c0cd831905ea0d2c10583830022002c1e280030d860bb402e828d0099003e00080d900224ff400583ad20a621a43fb886b0f56066c1e283190656000c36180b50696082c007807100e60174026807f04d60a3431186d905c20a44176830f072e00cc2e980170de614ec95a400f878a0352005c001000602f479e801d008d000e00580110dae1b0c9fe80031f3e015426787f7001e00cc8198e3b1d1e007a007c00106a2174c378852901a22b9a001c0010032056400a8003001600841d6801127fa003c22f8583108600942b98e4302de10fc04b810906c23e4401982c30a8e03746c98602801f000400a80030016008400883ad001e4ecc79e801d864a087c06c80568033000400a80030016008400883ad0032007401982e3061e0d4414c8027001e4ecc79e83250146042c97b40278dae1b0c7f140198ae60062010c001075a0944021401f8002002c0088015075a1b5c3618e71003e00cc2b9802107660e3c013833d024a26ea013cfe3264500862b98a3d147204947c08648803f002c00a83ad1ce21b5c00886c31e5e218c6db87250c8e00741c78246803b119c0058019825a0b7c093400b8022005436b86c327fa00d400580330c42371c65283cd003212ac00e8603034e3afc03d83ad001e05bc1508244803300049fe8011006a002c0198621194a0f343618f2f10c636dc74783d307aa1b5c02a88071f0e371c17a80190a52005c2cb85d3034e06ac064801f1d7e00e200cd3fd0022000c01a800b0066188465283cd0d863cbc4318db71d1e0f4c00a87b7004e000417a8497093203fc00c87090c0e1acc0578a3d0ba2094a00cc001079a0eb41b8802d04a200a4057400b80020d442e9845727fa000c0088015075a1b5c361857300aa1fdc76e8a711fc6057c51a806f04a20d5c00c40038002004436b86c327fa07a40c0819503223e4c7c385990b2e002c25585310a7a00cc171830f06a2115c97b857301c6042c5378a71019a05147f180350006057c17d8a3517ca01bc1ab80308017004436193fd1e5e21b43a788631b6e39a4310818103d21b5c00e8ca50e4a165c25584330966191c298800b19ae3afc01085830199008600093fd03022c4c66b886d0e9e07a42cb8531004200bc29e86d710c636dc3928647079a3a3c6f488690fee00541d68035203a00ec06b83a7070e00e4057403b8002060400886d70d860d8c055934b1f960022005c0010042060400a838f05ee002401d800b006a013c055400b819a4a74005403b8002005401082f700120e3c01d80bb001500ee04480e3002a0e3c0108079079a06440c08011075a00d44fe83a703622f9451b809902ca325a010c3cd032a06040f4804116fe00d40d98d1101122d2a00dc001061e0a6422b831f06ba098479c82d71cc5005636b8011002a17ac7bf8724802b02f40cb801500224ff4361870f10d21fdc52c80bd0dae006c2e98edd00422792014c06b1479008600086c30e1e218c6db8fc7079a47ac3218a59004200d40de80bb061a00a401f402180021b5c361870f10d21fdc2e98edd196e218c6db8fc710d61fb48f5864314b24b74010803305c605ec8a640218ba61bc429480210316066c0ce8bdd18d6069c7d18cdd24e1008600085d30de214f429d86c309560c1400e846f001207b49a5803d119d006e00a801127fa1b0c38788631b6e3f1c1e68869100e47ac3218a59017a1b5c00d80350042045400f803b0a523d0c71581ad034e062c7ba848f17b900ee00080110d864ff438788631b6e4b741a880331f8e0f348f5864305ea078415b81a7095624e406480398002092451e931f151d007e00082f513da409413d89e7081e13f200dc011003e02f452c86c30e1e218c6db8fc7002a006c0de803f23d6190c014c9a5024a00ec5419115151d007e0008011017a2964361870f10c636dc7e38015003606f401f86d310d61eac8f586430bf626a41a689ec803700041a88033079a0bd4037835306da0f1414a8093052e0dd4014809b0195005600080110d861c3c4318db71f8e0f3405e82f506f200542e9819700360bac037835306da0f140648093258e00e200dd3fd00221b0c38788690fee0de4929853d0a7614a400a85d30dae49ec4af88631b6e3f1c43587ed23d6190c52c80bd003600041a88033079a1b0c00f80090172) (q (ReplayFast.packedGroup 4 0x1c1c22f800d001e004419d803f002a0014001819104ee065c003850480070004008800b002a0014231800f08be1c1c19d803f26ce1ad40099293001a005c6e8832b057e00d49fe8003013a151c16c923f015a1edc619819d05fa027c0044005800200340078017001600546e8845f0e0e004419d803f0da600d49fe855f000a46642a38ae72639005e00580151ba2003401a93fd002e0014043848f0a8e2f740c281a715ce342a002c0010016003c22f870700220cec00181970009005e6e8803526ce039472684e122250056000800f0016117c38380110676000c0c5800585760012008c00d001e01b401a808f1b1600040058563001a003c03680350e0e0b841c38019006e065c063802a801f003401a800b002215cc019862100064cec03e904100c23ddc15e80a91fe90036000800b08be160c1b0857310861af4721816b0a4600940d0855300064ff401f832b01ba151c15d8ae719aa00145f0819b032e01e46378d071a15002e000800300224ff4549806114f24dc47d886c910ce134c543803310ea01141878299149a2a94162835b0045000e006800b0006004436193fd0df6003c2b9933b00fa00cc02d80510142151c0248f2f165609d2007c003001601bc02680110d864ff405b8fe910da003c0a6805a801f000c005806f009a) (ReplayFast.packedGroup 0 0x4080010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29858 : (runProg 6 (evenMask 217) (s29858,get4 s29858 0) p29858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h91 h96 h103 h106 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z6925,Z1734,Z1734⟩,(R u53 Z2735 53)⟩,⟨⟨Z199,Z3939,Z199,Z199⟩,⟨Z1070,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1070,Z1070⟩,⟨Z1973,Z7190,Z1973,Z1973⟩,Z2902⟩,⟨⟨(R u65 Z431 65),(R (R Z4451 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1218,(R Z5872 u124 124),Z1218,Z1218⟩,⟨Z2216,(R Z7467 u64 64),Z2216,Z2216⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4982 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6781,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u103 Z2441 103),(R Z7781 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z903 114),Z5359,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1815,(R Z6981 u64 64),Z1815,Z1815⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z268 78),(R (R Z4140 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1114,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u103 Z2025 103),(R Z7264 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z522 91),(R (R Z4467 u32 32) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6568 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2238,Z7567,Z2238,Z2238⟩,Z3206⟩,⟨⟨Z705,(R Z5041 u112 112),Z705,Z705⟩,⟨Z1487,Z6822,Z1487,Z1487⟩,⟨(R u114 Z2600 114),(R Z7836 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z7030 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4264 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R Z5759 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2059 103),(R Z7359 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2946⟩,⟨⟨(R u4 Z566 4),(R (R Z4579 u106 106) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,Z6721,Z1326,Z1326⟩,⟨Z2266,Z7662,Z2266,Z2266⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z737,(R (R Z5125 u32 32) u96 96),Z737,Z737⟩,⟨Z1535,Z6842,Z1535,Z1535⟩,Z2647,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7123,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2871⟩,⟨⟨(R u68 Z373 68),(R (R Z4423 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1176,(R Z5811 u124 124),Z1176,Z1176⟩,⟨(R u121 Z2128 121),Z7413,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z620 u14 14),Z4644,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1379 91),Z6743,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2323 110),(R Z7724 u47 47),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3372⟩,⟨⟨Z753,(R Z5232 u124 124),Z753,Z753⟩,⟨(R u91 Z1596 91),(R Z6877 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2698,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z859 u113 113),Z5331,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1741 114),Z6934,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z208 65),(R (R Z4070 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R (R Z5623 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u103 Z2008 103),(R Z7199 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2906⟩,⟨⟨(R Z462 u14 14),(R (R Z4455 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1230 u96 96),Z5996,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2221,(R Z7480 u47 47),Z2221,Z2221⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4987 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6792 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u103 Z2445 103),(R Z7790 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5387 u124 124),Z921,Z921⟩,⟨(R u4 Z1827 4),Z6996,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2781 117)⟩,⟨⟨Z295,(R (R Z4202 u32 32) u96 96),Z295,Z295⟩,⟨Z1118,(R (R Z5646 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u103 Z2029 103),(R Z7286 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z538 91),Z4478,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 Z1280 121),(R Z6677 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7587 u64 64),Z2242,Z2242⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z710,(R (R Z5060 u32 32) u96 96),Z710,Z710⟩,⟨Z1498,(R Z6828 u64 64),Z1498,Z1498⟩,⟨(R u114 Z2606 114),(R (R Z7847 u47 47) u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5548 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z7038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z345 4),Z4284,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1148,(R (R Z5780 u106 106) u124 124),Z1148,Z1148⟩,⟨Z2068,(R Z7367 u47 47),Z2068,Z2068⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z581 68),Z4592,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1337,(R Z6728 u47 47),Z1337,Z1337⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7675 u47 47),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3319⟩,⟨⟨Z741,(R (R Z5154 u106 106) u124 124),Z741,Z741⟩,⟨(R u78 Z1546 78),(R Z6847 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R Z2660 u113 113),Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R Z7160 u47 47),Z1937,Z1937⟩,(R Z2883 u64 64)⟩,⟨⟨Z387,(R (R (R Z4431 u32 32) u96 96) u106 106),Z387,Z387⟩,⟨Z1180,(R Z5818 u112 112),Z1180,Z1180⟩,⟨(R Z2157 u46 46),(R Z7431 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z628 78),Z4696,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1386 91),Z6751,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u110 Z2330 110),(R Z7740 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3378⟩,⟨⟨Z758,(R (R Z5239 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1603 u96 96),Z6901,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2717 u124 124),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u50 50),(R (R Z5343 u32 32) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1787 u39 39),(R Z6943 u47 47),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z218 65),(R Z4084 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1101,(R (R Z5628 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u103 Z2013 103),(R Z7235 u47 47),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2910⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1235,(R Z6232 u64 64),Z1235,Z1235⟩,⟨Z2226,(R Z7488 u64 64),Z2226,Z2226⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4998,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1459,Z6801,Z1459,Z1459⟩,⟨Z2472,(R Z7809 u47 47),Z2472,Z2472⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z952 91),(R Z5401 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z7004,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R Z307 u39 39),(R Z4214 u106 106),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1122,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1122,Z1122⟩,⟨Z2044,Z7295,Z2044,Z2044⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z551 4),Z4506,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R (R Z6708 u47 47) u64 64),Z1299,Z1299⟩,⟨Z2248,(R Z7620 u47 47),Z2248,Z2248⟩,Z3246⟩,⟨⟨Z717,(R (R Z5115 u32 32) u96 96),Z717,Z717⟩,⟨Z1507,Z6833,Z1507,Z1507⟩,(R u114 (R Z2610 u113 113) 114),Z3546⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z5559 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),(R Z7067 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4372 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1160,(R (R Z5787 u106 106) u124 124),Z1160,Z1160⟩,⟨(R u57 Z2086 57),(R Z7387 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z589 68),(R Z4612 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1370 91),Z6733,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z7686 u47 47) u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3341⟩,⟨⟨Z745,(R Z5173 u112 112),Z745,Z745⟩,⟨Z1568,(R Z6855 u64 64),Z1568,Z1568⟩,(R Z2665 u113 113),Z3602⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R (R Z7171 u47 47) u64 64),Z1951,Z1951⟩,Z2893⟩,⟨⟨(R u65 Z415 65),(R (R Z4435 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,Z5831,Z1195,Z1195⟩,⟨(R Z2161 u46 46),Z7442,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z4724 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1390 91),Z6755,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2382 110),(R Z7753 u64 64),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3385⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5244 u32 32) u96 96) u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1689 65),Z6908,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R (R Z5348 u32 32) u96 96),Z895,Z895⟩,⟨(R u103 Z1802 103),Z6965,(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2753⟩,⟨⟨(R Z249 u14 14),Z4116,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1107,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨(R u103 Z2021 103),Z7248,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z514 u27 27),(R (R Z4463 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6489 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2233,Z7517,Z2233,Z2233⟩,(R u110 Z3198 110)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5022 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1472,(R Z6817 u64 64),Z1472,Z1472⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7825,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z961 91),(R (R Z5513 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1848 68),(R Z7021 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u103 Z323 103),Z4234,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1126,Z5704,Z1126,Z1126⟩,⟨Z2050,(R Z7306 u64 64),Z2050,Z2050⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4562 u106 106) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1310,Z6716,Z1310,Z1310⟩,⟨Z2255,Z7647,Z2255,Z2255⟩,Z3260⟩,⟨⟨Z733,(R (R (R Z5120 u32 32) u96 96) u112 112),Z733,Z733⟩,⟨Z1531,(R Z6838 u64 64),Z1531,Z1531⟩,Z2634,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z5570 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),(R Z7081 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z366 68),Z4388,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1167,(R Z5798 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2121 121),(R Z7397 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z599,(R Z4624 u112 112),Z599,Z599⟩,⟨(R u91 Z1375 91),Z6739,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7694 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3355⟩,⟨⟨Z749,(R (R Z5195 u32 32) u96 96),Z749,Z749⟩,⟨(R u91 Z1591 91),(R Z6868 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2683,Z3632⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 Z1964 110),Z7180,(R u110 Z1964 110),(R u110 Z1964 110)⟩,Z2897⟩,⟨⟨(R u65 Z424 65),(R (R Z4440 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),(R (R Z5851 u112 112) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u47 47),(R Z7452 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3078 u64 64)⟩,⟨⟨Z644,(R (R Z4939 u32 32) u96 96),Z644,Z644⟩,⟨Z1394,Z6762,Z1394,Z1394⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z7762 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3413⟩,⟨⟨(R u78 Z786 78),(R (R Z5274 u106 106) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1700 65),Z6917,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2728 53),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5309,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u50 50),(R Z6929 u47 47),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z202 65),(R Z3963 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,(R (R Z5620 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u103 Z2004 103),Z7191,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2903⟩,⟨⟨Z436,(R (R Z4452 u32 32) u96 96),Z436,Z436⟩,⟨Z1221,Z5960,Z1221,Z1221⟩,⟨Z2217,(R Z7473 u64 64),Z2217,Z2217⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z4983 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1420 u32 32),Z6783,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2442 103),(R Z7784 u47 47),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z908 114),(R Z5373 u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1818,Z6987,Z1818,Z1818⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z274 78),Z4142,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1115,(R (R Z5643 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u103 Z2026 103),(R Z7277 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z529 91),(R (R Z4468 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6577,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,Z7576,Z2239,Z2239⟩,Z3211⟩,⟨⟨Z706,(R Z5048 u124 124),Z706,Z706⟩,⟨Z1495,Z6823,Z1495,Z1495⟩,⟨(R u114 Z2601 114),(R Z7840 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5519 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R Z7034 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,(R Z5760 u106 106),Z1137,Z1137⟩,⟨(R u103 Z2060 103),(R Z7361 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4580 u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,Z6722,Z1328,Z1328⟩,⟨Z2267,(R Z7666 u64 64),Z2267,Z2267⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z738,(R (R Z5126 u32 32) u96 96),Z738,Z738⟩,⟨(R u78 Z1536 78),Z6843,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2648,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z7132,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2878⟩,⟨⟨(R u68 Z377 68),(R (R Z4424 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1177,Z5813,Z1177,Z1177⟩,⟨(R Z2131 u106 106),(R Z7420 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z621 u14 14),Z4648,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1381 91),(R Z6745 u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2325 110),(R Z7726 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3373⟩,⟨⟨Z754,(R (R Z5235 u32 32) u96 96),Z754,Z754⟩,⟨(R u91 Z1597 91),(R (R Z6882 u47 47) u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2699,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5338,Z864,Z864⟩,⟨(R u114 Z1744 114),Z6936,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4071 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R (R Z5624 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u103 Z2010 103),(R Z7201 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2907⟩,⟨⟨Z464,(R (R Z4456 u32 32) u96 96),Z464,Z464⟩,⟨(R Z1232 u96 96),(R Z6020 u47 47),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2222,(R Z7482 u64 64),Z2222,Z2222⟩,Z3158⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1447,Z6795,Z1447,Z1447⟩,⟨Z2446,(R (R Z7795 u47 47) u64 64),Z2446,Z2446⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),Z5389,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),(R Z6998 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2782 117)⟩,⟨⟨Z302,(R (R Z4203 u32 32) u96 96),Z302,Z302⟩,⟨Z1119,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨Z2030,(R Z7290 u47 47),Z2030,Z2030⟩,(R u121 Z2930 121)⟩,⟨⟨Z541,(R Z4488 u112 112),Z541,Z541⟩,⟨Z1288,(R Z6685 u64 64),Z1288,Z1288⟩,⟨Z2243,(R Z7596 u64 64),Z2243,Z2243⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z711,(R (R Z5075 u32 32) u96 96),Z711,Z711⟩,⟨Z1499,Z6829,Z1499,Z1499⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7848 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z5550 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z7042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z346 4),(R Z4303 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R Z5782 u106 106),Z1153,Z1153⟩,⟨Z2072,(R Z7369 u64 64),Z2072,Z2072⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z583 68),(R Z4595 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1338,(R Z6730 u64 64),Z1338,Z1338⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7677 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3321⟩,⟨⟨Z742,(R Z5156 u106 106),Z742,Z742⟩,⟨(R Z1548 u96 96),Z6850,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2661 u113 113),Z3595⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),(R Z7162 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,(R Z5819 u112 112),Z1181,Z1181⟩,⟨(R Z2158 u46 46),(R Z7433 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z629 78),(R Z4700 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1387 91),Z6752,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2334,Z7746,Z2334,Z2334⟩,Z3380⟩,⟨⟨Z765,(R (R (R Z5240 u32 32) u96 96) u112 112),Z765,Z765⟩,⟨Z1659,Z6902,Z1659,Z1659⟩,(R u53 Z2721 53),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u50 50),(R (R Z5344 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1788 u39 39),(R Z6945 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z219 65),Z4088,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1103,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1103,Z1103⟩,⟨(R u103 Z2014 103),(R Z7237 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2911⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1242 57),(R Z6292 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z7499,Z2228,Z2228⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z692 78),(R Z5012 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1469,(R Z6805 u64 64),Z1469,Z1469⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7811 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z954 91),(R (R Z5509 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),(R Z7006 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u103 Z316 103),Z4218,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1123,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1123,Z1123⟩,⟨Z2045,Z7298,Z2045,Z2045⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z554 4),Z4512,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,Z6713,Z1300,Z1300⟩,⟨Z2249,(R Z7626 u64 64),Z2249,Z2249⟩,Z3247⟩,⟨⟨Z719,(R (R (R Z5117 u32 32) u96 96) u106 106),Z719,Z719⟩,⟨Z1509,Z6834,Z1509,Z1509⟩,(R u114 (R Z2611 u113 113) 114),Z3547⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z5564,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),Z7071,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u4 Z353 4),Z4374,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,(R Z5788 u106 106),Z1161,Z1161⟩,⟨(R u57 Z2089 57),(R Z7389 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z590 68),Z4614,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1372 91),Z6736,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2295,(R Z7687 u64 64),Z2295,Z2295⟩,Z3351⟩,⟨⟨Z746,(R Z5174 u112 112),Z746,Z746⟩,⟨Z1569,(R Z6860 u47 47),Z1569,Z1569⟩,Z2666,Z3603⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 Z1952 110),Z7173,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2894⟩,⟨⟨(R u65 Z418 65),(R (R Z4436 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R Z5835 u124 124),Z1198,Z1198⟩,⟨(R Z2162 u46 46),(R Z7443 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z634 78),(R Z4728 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1391 91),Z6758,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z7756 u47 47),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3386⟩,⟨⟨(R Z783 u32 32),(R (R Z5245 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),Z6909,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2725 53),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z897 114),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 Z1803 103),Z6966,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z250 u14 14),Z4118,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1108,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1108,Z1108⟩,⟨(R u103 Z2022 103),(R Z7254 u47 47),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2918 57)⟩,⟨⟨Z515,(R (R Z4464 u32 32) u96 96),Z515,Z515⟩,⟨(R u121 Z1268 121),(R Z6491 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z7526,Z2235,Z2235⟩,(R u110 Z3200 110)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5026 u124 124),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1473,Z6818,Z1473,Z1473⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7826 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R (R Z5514 u32 32) u96 96) u112 112),Z966,Z966⟩,⟨(R u68 Z1851 68),Z7022,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2806⟩,⟨⟨(R u103 Z327 103),Z4252,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1127,(R Z5705 u124 124),Z1127,Z1127⟩,⟨(R Z2052 u39 39),(R Z7340 u47 47),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z4563 u106 106) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z6718,Z1316,Z1316⟩,⟨Z2259,(R Z7649 u47 47),Z2259,Z2259⟩,Z3263⟩,⟨⟨Z734,(R (R Z5122 u32 32) u96 96),Z734,Z734⟩,⟨(R u78 Z1532 78),Z6839,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2635,Z3582⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z5578 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z7112,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u68 Z367 68),Z4392,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1169,(R Z5800 u112 112),Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z7408 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57)⟩,⟨⟨Z611,Z4632,Z611,Z611⟩,⟨(R u91 Z1376 91),Z6740,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2320 u46 46),(R Z7696 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨Z750,Z5199,Z750,Z750⟩,⟨(R u91 Z1592 91),Z6869,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2690 u50 50),Z3633⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3885,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1965 110),Z7183,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2898⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u32 32),Z5865,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2212 u47 47),Z7456,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z651,(R (R Z4966 u32 32) u96 96),Z651,Z651⟩,⟨Z1409,(R Z6763 u64 64),Z1409,Z1409⟩,⟨(R u103 Z2438 103),(R (R Z7767 u47 47) u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3415⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5282 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2729 53),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5310 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u50 50),(R Z6931 u64 64),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z206 65),Z4068,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R (R Z5621 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u103 Z2005 103),Z7193,(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2904⟩,⟨⟨Z440,(R (R Z4453 u32 32) u96 96),Z440,Z440⟩,⟨Z1224,Z5964,Z1224,Z1224⟩,⟨Z2219,(R Z7476 u47 47),Z2219,Z2219⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1422 91),Z6787,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R Z7786 u64 64),Z2443,Z2443⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,(R Z5378 u106 106),Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z6989 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2763 53)⟩,⟨⟨Z277,(R Z4152 u106 106),Z277,Z277⟩,⟨Z1116,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1116,Z1116⟩,⟨(R u103 Z2027 103),(R Z7282 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z531 91),(R Z4474 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6581,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2240,(R Z7577 u64 64),Z2240,Z2240⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z707,Z5050,Z707,Z707⟩,⟨Z1496,Z6824,Z1496,Z1496⟩,⟨(R u114 Z2602 114),(R (R Z7841 u47 47) u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5520 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R (R Z7035 u47 47) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1141,(R (R Z5765 u106 106) u124 124),Z1141,Z1141⟩,⟨(R u103 Z2062 103),Z7364,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z577 68),(R Z4584 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,Z6725,Z1330,Z1330⟩,⟨Z2268,(R Z7672 u64 64),Z2268,Z2268⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z739,Z5134,Z739,Z739⟩,⟨(R u78 Z1543 78),(R Z6845 u47 47),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2649,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1018,(R (R Z5593 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1917 117),(R Z7136 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1178,(R Z5814 u124 124),Z1178,Z1178⟩,⟨Z2140,Z7421,Z2140,Z2140⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z624 u14 14),(R (R Z4663 u112 112) u124 124),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u91 Z1384 91),Z6746,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2326 110),(R (R Z7731 u47 47) u64 64),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3375⟩,⟨⟨Z756,(R (R (R Z5237 u32 32) u96 96) u106 106),Z756,Z756⟩,⟨(R u91 Z1598 91),(R Z6883 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u114 Z2704 114),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R (R Z5340 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1760 u106 106),Z6937,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4072 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1098,Z1098⟩,⟨(R u103 Z2011 103),Z7220,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2908⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4457 u32 32) u96 96) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1233 u96 96),(R Z6028 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2223,(R Z7486 u47 47),Z2223,Z2223⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z689 78),(R (R Z4989 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1448,Z6796,Z1448,Z1448⟩,⟨(R u103 Z2447 103),(R Z7796 u64 64),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),(R Z5390 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1831 4),(R Z7000 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z303 u39 39),(R (R Z4204 u32 32) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1120,(R (R Z5648 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2041,(R (R Z7291 u47 47) u64 64),Z2041,Z2041⟩,(R u121 Z2931 121)⟩,⟨⟨Z546,Z4494,Z546,Z546⟩,⟨Z1289,(R Z6688 u64 64),Z1289,Z1289⟩,⟨Z2245,(R Z7604 u64 64),Z2245,Z2245⟩,Z3244⟩,⟨⟨Z713,Z5079,Z713,Z713⟩,⟨Z1500,Z6830,Z1500,Z1500⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7852 u47 47) u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z5555,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z7048,Z1871,Z1871⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4370 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1157,(R (R Z5783 u106 106) u124 124),Z1157,Z1157⟩,⟨(R Z2082 u112 112),(R Z7382 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z586 68),Z4602,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1339,Z6731,Z1339,Z1339⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7679 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3331⟩,⟨⟨Z743,(R Z5162 u124 124),Z743,Z743⟩,⟨Z1553,Z6851,Z1553,Z1553⟩,(R Z2662 u113 113),Z3596⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R Z7164 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2891⟩,⟨⟨(R u1 Z392 1),(R (R Z4433 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5821 u112 112),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z7439,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z631 78),Z4702,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1388 91),Z6753,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R Z7747 u64 64),Z2339,Z2339⟩,Z3382⟩,⟨⟨Z767,(R (R Z5242 u32 32) u96 96),Z767,Z767⟩,⟨(R u1 Z1663 1),Z6904,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2722 53),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,(R (R (R Z5345 u32 32) u96 96) u112 112),Z891,Z891⟩,⟨(R u103 Z1796 103),(R Z6958 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2751 117)⟩,⟨⟨Z225,Z4092,Z225,Z225⟩,⟨Z1104,(R (R Z5630 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u103 Z2016 103),(R Z7245 u47 47),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2914 57)⟩,⟨⟨Z493,(R (R Z4461 u32 32) u96 96),Z493,Z493⟩,⟨(R u57 Z1253 57),Z6313,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z7507,Z2230,Z2230⟩,(R Z3183 u46 46)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5014 u106 106) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1470,Z6807,Z1470,Z1470⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7816 u47 47) u64 64),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R (R (R Z5511 u32 32) u96 96) u106 106),Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z7008 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z321,Z4220,Z321,Z321⟩,⟨Z1124,(R (R Z5652 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2046,Z7302,Z2046,Z2046⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z555 4),(R Z4556 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,Z6714,Z1302,Z1302⟩,⟨Z2253,Z7641,Z2253,Z2253⟩,Z3258⟩,⟨⟨Z722,(R (R Z5118 u32 32) u96 96),Z722,Z722⟩,⟨Z1518,(R Z6836 u47 47),Z1518,Z1518⟩,Z2613,Z3548⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z5567 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1893 u39 39),Z7077,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z361 68),(R Z4382 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1163,(R Z5789 u112 112),Z1163,Z1163⟩,⟨(R u57 Z2093 57),(R Z7391 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2999⟩,⟨⟨(R u68 Z592 68),Z4616,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1373 91),Z6737,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7688,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3352⟩,⟨⟨Z747,(R Z5176 u112 112),Z747,Z747⟩,⟨Z1573,Z6863,Z1573,Z1573⟩,Z2671,Z3613⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨(R u117 Z1059 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u110 Z1961 110),Z7176,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2895⟩,⟨⟨(R u65 Z421 65),(R (R Z4437 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5843 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z7448,Z2189,Z2189⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z635 78),(R (R Z4908 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1392 91),Z6759,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7758 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3390⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5246 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1694 65),(R Z6914 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2726 53),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z899 114),(R (R Z5350 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1805,(R Z6970 u64 64),Z1805,Z1805⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z254 u14 14),Z4120,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1110,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1110,Z1110⟩,⟨(R u103 Z2023 103),(R Z7256 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z517 u27 27),(R (R Z4465 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1270 121),(R Z6492 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,(R Z7530 u64 64),Z2236,Z2236⟩,(R u110 Z3203 110)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5037 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1475,Z6819,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z5516 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z7026 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2807 53)⟩,⟨⟨Z328,Z4258,Z328,Z328⟩,⟨Z1128,(R Z5757 u106 106),Z1128,Z1128⟩,⟨(R Z2053 u39 39),(R Z7342 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z563 4),(R Z4572 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,Z6719,Z1317,Z1317⟩,⟨Z2261,(R Z7651 u64 64),Z2261,Z2261⟩,Z3292⟩,⟨⟨Z735,(R (R Z5123 u32 32) u96 96),Z735,Z735⟩,⟨Z1533,Z6840,Z1533,Z1533⟩,Z2636,Z3583⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7113,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,Z2859⟩,⟨⟨(R u68 Z371 68),Z4420,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1172,(R Z5808 u124 124),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z7410 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z613,(R Z4640 u124 124),Z613,Z613⟩,⟨(R u91 Z1377 91),Z6741,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2321 u47 47),(R Z7715 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3359⟩,⟨⟨Z751,(R (R Z5222 u32 32) u96 96),Z751,Z751⟩,⟨Z1593,(R Z6873 u64 64),Z1593,Z1593⟩,(R Z2692 u50 50),Z3635⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3886,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1968 110),(R Z7185 u47 47),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2899⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5866 u124 124),Z1212,Z1212⟩,⟨(R Z2214 u47 47),(R Z7458 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z679 78),(R (R Z4979 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6767,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2439,(R Z7768 u64 64),Z2439,Z2439⟩,Z3417⟩,⟨⟨Z811,(R Z5296 u112 112),Z811,Z811⟩,⟨(R Z1706 u113 113),Z6923,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2731 53),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z5327 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u50 50),Z6933,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z207 65),(R (R Z4069 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨(R u103 Z2007 103),Z7197,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2905⟩,⟨⟨(R Z461 u14 14),(R (R Z4454 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1229 u96 96),Z5988,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2220,(R Z7478 u64 64),Z2220,Z2220⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4986 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1423 91),(R Z6790 u47 47),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u103 Z2444 103),(R Z7788 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5379 u106 106) u124 124),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z6991 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z281,Z4200,Z281,Z281⟩,⟨Z1117,(R (R Z5645 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u103 Z2028 103),(R Z7284 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z535 91),(R Z4476 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 Z1279 121),(R Z6597 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z7586,Z2241,Z2241⟩,(R Z3233 u64 64)⟩,⟨⟨Z708,Z5053,Z708,Z708⟩,⟨Z1497,(R Z6826 u47 47),Z1497,Z1497⟩,⟨(R u114 Z2605 114),(R Z7846 u47 47),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z5528,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z7036 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z341 4),(R Z4275 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,(R (R Z5773 u106 106) u112 112),Z1146,Z1146⟩,⟨(R u103 Z2066 103),Z7365,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z580 68),(R Z4588 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1336,Z6726,Z1336,Z1336⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7673,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3317⟩,⟨⟨Z740,(R Z5148 u106 106),Z740,Z740⟩,⟨(R u78 Z1545 78),Z6846,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2658,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z5594 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1924,(R Z7144 u64 64),Z1924,Z1924⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1179,(R Z5815 u124 124),Z1179,Z1179⟩,⟨Z2151,Z7428,Z2151,Z2151⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z627 78),(R Z4668 u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1385 91),(R Z6747 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2328 110),Z7736,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3376⟩,⟨⟨Z757,(R (R Z5238 u32 32) u96 96),Z757,Z757⟩,⟨Z1599,(R Z6900 u64 64),Z1599,Z1599⟩,(R u114 Z2705 114),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R (R (R Z5342 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨Z1765,Z6940,Z1765,Z1765⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z214 65),Z4076,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,(R (R Z5627 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u103 Z2012 103),(R Z7226 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2909⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1234 u96 96),(R Z6100 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2224,(R (R Z7487 u47 47) u64 64),Z2224,Z2224⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z690 78),(R (R Z4990 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1450,Z6797,Z1450,Z1450⟩,⟨(R Z2450 u112 112),(R Z7802 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z948 91),(R Z5399 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z7003,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R Z304 u39 39),Z4206,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1121,(R (R Z5649 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2042,(R Z7292 u64 64),Z2042,Z2042⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z548 4),(R Z4504 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1291,(R (R Z6705 u47 47) u64 64),Z1291,Z1291⟩,⟨Z2247,(R Z7611 u64 64),Z2247,Z2247⟩,Z3245⟩,⟨⟨Z716,(R (R Z5102 u32 32) u96 96),Z716,Z716⟩,⟨Z1505,Z6831,Z1505,Z1505⟩,(R u114 (R Z2609 u113 113) 114),Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z5556 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z7052 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4371 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,(R (R Z5786 u106 106) u124 124),Z1158,Z1158⟩,⟨Z2083,(R Z7385 u47 47),Z2083,Z2083⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u68 Z587 68),Z4604,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1368 91),Z6732,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7681 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3337⟩,⟨⟨Z744,(R Z5165 u112 112),Z744,Z744⟩,⟨Z1567,(R Z6853 u47 47),Z1567,Z1567⟩,(R Z2663 u113 113),Z3601⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1950 u46 46),(R Z7166 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2892⟩,⟨⟨(R u1 Z398 1),(R (R Z4434 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R Z5829 u124 124),Z1186,Z1186⟩,⟨Z2160,(R Z7441 u47 47),Z2160,Z2160⟩,Z3072⟩,⟨⟨(R u78 Z632 78),Z4704,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1389 91),Z6754,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2347,(R Z7751 u47 47),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5243 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u1 Z1672 1),Z6905,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2723 53),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R (R Z5347 u32 32) u96 96),Z892,Z892⟩,⟨Z1799,Z6961,Z1799,Z1799⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨Z228,(R Z4112 u124 124),Z228,Z228⟩,⟨Z1105,(R (R Z5631 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u103 Z2018 103),(R Z7247 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z2916 57)⟩,⟨⟨Z506,(R (R Z4462 u32 32) u96 96),Z506,Z506⟩,⟨(R u57 Z1254 57),(R Z6348 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2232,(R Z7511 u64 64),Z2232,Z2232⟩,(R u110 Z3196 110)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5018 u106 106) u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1471,Z6809,Z1471,Z1471⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7817 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z5512 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1838 4),(R Z7015 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u103 Z322 103),Z4224,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1125,(R (R Z5669 u106 106) u124 124),Z1125,Z1125⟩,⟨Z2047,(R Z7304 u47 47),Z2047,Z2047⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z557 4),(R Z4560 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,Z6715,Z1305,Z1305⟩,⟨Z2254,(R Z7642 u64 64),Z2254,Z2254⟩,Z3259⟩,⟨⟨Z732,(R (R Z5119 u32 32) u96 96),Z732,Z732⟩,⟨(R (R Z1521 u14 14) u32 32),Z6837,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2623,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z5568 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7079 u47 47),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z365 68),(R Z4384 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1165,(R Z5797 u112 112),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3000 57)⟩,⟨⟨Z595,Z4620,Z595,Z595⟩,⟨(R u91 Z1374 91),Z6738,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7692,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3353⟩,⟨⟨Z748,(R Z5184 u124 124),Z748,Z748⟩,⟨(R u91 Z1590 91),Z6864,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2673,Z3620⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z7179,Z1963,Z1963⟩,Z2896⟩,⟨⟨(R u65 Z422 65),(R (R Z4439 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u32 32),(R Z5845 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2198,(R Z7450 u47 47),Z2198,Z2198⟩,(R Z3077 u64 64)⟩,⟨⟨Z641,(R (R Z4924 u32 32) u96 96),Z641,Z641⟩,⟨(R u91 Z1393 91),(R Z6761 u47 47),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z7760 u47 47),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3412⟩,⟨⟨(R u78 Z785 78),(R Z5268 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1698 65),(R Z6916 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2727 53),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,(R (R Z5351 u32 32) u96 96),Z901,Z901⟩,⟨(R u103 Z1808 103),(R Z6979 u47 47),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z262 78),(R (R Z4138 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1113,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1113,Z1113⟩,⟨(R u103 Z2024 103),Z7260,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z518 u27 27),(R (R Z4466 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1271 121),Z6549,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,(R Z7538 u64 64),Z2237,Z2237⟩,(R u110 Z3204 110)⟩,⟨⟨(R u78 Z699 78),(R Z5040 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1478,Z6820,Z1478,Z1478⟩,⟨(R u114 Z2599 114),(R Z7834 u47 47),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨(R u4 Z973 4),(R (R Z5517 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z7028 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2808 53)⟩,⟨⟨Z334,(R (R Z4262 u32 32) u96 96),Z334,Z334⟩,⟨Z1129,(R (R Z5758 u106 106) u124 124),Z1129,Z1129⟩,⟨(R Z2055 u39 39),Z7348,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4578 u106 106) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,Z6720,Z1322,Z1322⟩,⟨Z2264,(R Z7659 u64 64),Z2264,Z2264⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z736,(R (R (R Z5124 u32 32) u96 96) u124 124),Z736,Z736⟩,⟨(R u78 Z1534 78),Z6841,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2645,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7117 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2865⟩,⟨⟨(R u68 Z372 68),(R (R Z4421 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1175,Z5809,Z1175,Z1175⟩,⟨(R u121 Z2126 121),Z7412,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z615,Z4642,Z615,Z615⟩,⟨(R u91 Z1378 91),Z6742,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2322 110),(R Z7720 u47 47),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3366⟩,⟨⟨Z752,Z5231,Z752,Z752⟩,⟨Z1594,(R Z6875 u47 47),Z1594,Z1594⟩,(R u114 Z2693 114),Z3637⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3935 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1970 110),(R Z7187 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z2901⟩,⟨⟨(R u65 Z430 65),(R (R Z4450 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,Z5868,Z1215,Z1215⟩,⟨(R Z2215 u47 47),(R Z7460 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1418 u27 27),(R Z6778 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2440,(R Z7775 u64 64),Z2440,Z2440⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5304 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6924,Z1712,Z1712⟩,(R u53 Z2732 53),Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29858 ok29858)
