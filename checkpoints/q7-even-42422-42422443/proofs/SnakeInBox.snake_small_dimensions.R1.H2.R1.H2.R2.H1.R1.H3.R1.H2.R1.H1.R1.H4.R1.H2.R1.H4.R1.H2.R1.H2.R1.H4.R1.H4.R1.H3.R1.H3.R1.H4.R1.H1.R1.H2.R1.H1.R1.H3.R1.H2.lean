import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24586 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144013270459334708) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 126459138850916) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1022439175968505948) (lf 51132727140365) (lf 51132727140365)) (lf 2056371)) (node (node (lf 9887797105876965343236) (lf 17046757502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593337364) (lf 972855591482097678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076869) (lf 7969930269934786052116) (lf 51133264076869) (lf 51133264076869)) (lf 115457101795695841518534718)) (node (node (lf 14429642899) (lf 1144052852273938478) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 127558583386138) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553297944780) (lf 8560262131081817030716) (lf 138553297944780) (lf 138553297944780)) (lf 3408175)) (node (node (lf 88521357582479) (lf 9298140903429819285568) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194036617376) (lf 1022439173015715888) (lf 869299194036617376) (lf 869299194036617376)) (lf 15638257833) (lf 3457381))) (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (node (lf 12685025451) (lf 1130481581190922252) (lf 12685025451) (lf 12685025451)) (node (lf 44535523139655) (lf 5903633721598635327502) (lf 44535523139655) (lf 44535523139655)) (lf 16980582645)) (node (node (lf 927828394321764486) (lf 8412526032412612132894) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819161239) (lf 1130504671472320532) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748167) (lf 8117414151631694954518) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 12416393367) (lf 138550545711156) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 1022435873407041568) (lf 16980091061) (lf 16980091061)) (lf 122610245099679) (lf 3473723)) (node (node (lf 35736342749201) (lf 1144026463994544204) (lf 35736342749201) (lf 35736342749201)) (node (lf 1026932878448541828) (lf 1022424880169648188) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056431) (lf 3424627))) (node (node (node (lf 1171591) (lf 1144027563976278094) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 1130512367516958732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 6051252710184853962766) (lf 122609573945487) (lf 122609573945487)) (lf 8121032761)) (node (node (lf 14026940559) (lf 981871586225848350) (lf 14026940559) (lf 14026940559)) (node (lf 12953526441) (lf 1022408384944848918) (lf 12953526441) (lf 12953526441)) (node (lf 12691760790363645214744) (lf 990899676335603738) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244303)) (node (node (lf 10805747853) (lf 9371873833230728282170) (lf 10805747853) (lf 10805747853)) (node (lf 12953575583) (lf 1022438072698765348) (lf 12953575583) (lf 12953575583)) (lf 843875) (lf 3490125)) (node (node (lf 1351717) (lf 126457662455886) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1022435875420307518) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523735087) (lf 3539325))) (node (node (node (lf 1384581) (lf 1144034161180262490) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 1022408384407977998) (lf 12550840499) (lf 12550840499)) (node (lf 1513254010118275088) (lf 5903633724897170210836) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1007675)) (node (node (lf 46732801122323) (lf 927847081589604398) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550665770) (lf 137999446966298) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350219) (lf 7231970444888118886438) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 18144022454295) (lf 7896134310629814681664) (lf 18144022454295) (lf 18144022454295)) (node (lf 35737953509409) (lf 1022439172344627238) (lf 35737953509409) (lf 35737953509409)) (lf 1099005867797004452) (lf 3211609)) (node (node (lf 15503532199) (lf 119861129461846) (lf 15503532199) (lf 15503532199)) (node (lf 5302214723) (lf 1130522267014070342) (lf 5302214723) (lf 5302214723)) (lf 958563) (lf 105562176487470)))) (node (node (node (node (lf 1138821) (lf 12483354682) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 136354877866086) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 6051171644292049518604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1126034062429536434)) (node (node (lf 1187981) (lf 1135032459483644004) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 1022438071222370318) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 846759197344481302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555359906676926)) (node (node (lf 1677910037) (lf 9371783757939645825076) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1130500274231050272) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938719) (lf 8117504248913009967172) (lf 52232909938719) (lf 52232909938719)) (lf 3211569)) (node (node (lf 122606352326799) (lf 136352327729216) (lf 122606352326799) (lf 122606352326799)) (node (lf 13356277955) (lf 1130506872911527992) (lf 13356277955) (lf 13356277955)) (lf 1117020816129425576) (lf 3457383))) (node (node (node (lf 106501) (lf 1135012668274344000) (lf 106501) (lf 106501)) (node (lf 12685025421) (lf 1022405085738827788) (lf 12685025421) (lf 12685025421)) (node (lf 61029271347279) (lf 7231799294908138962958) (lf 61029271347279) (lf 61029271347279)) (lf 16980549813)) (node (node (lf 2214731791) (lf 864777995511398430) (lf 2214731791) (lf 2214731791)) (node (lf 104465954029718) (lf 1022425976996937748) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311441649815) (lf 8117540252421261557782) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 14563877013) (lf 9372080995515052818484) (lf 14563877013) (lf 14563877013)) (node (lf 35738356244511) (lf 1022439171941974048) (lf 35738356244511) (lf 35738356244511)) (lf 140202699579599) (lf 3547567)) (node (node (lf 1297071879269629968) (lf 136353133035596) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1630279) (lf 1130517868296405052) (lf 1630279) (lf 1630279)) (lf 1859755) (lf 3252619))) (node (node (node (lf 139271) (lf 138547525812308) (lf 139271) (lf 139271)) (node (lf 11215908654132681310224) (lf 1022438071088152588) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8781650092566125297862) (lf 7231844330904412749838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641238713)) (node (node (lf 14027071633) (lf 119857371365406) (lf 14027071633) (lf 14027071633)) (node (lf 16711622809) (lf 1022424877619511318) (lf 16711622809) (lf 16711622809)) (node (lf 16644776150) (lf 6494001599448057430048) (lf 16644776150) (lf 16644776150)) (lf 3178773)) (node (node (lf 14832377997) (lf 119859250413626) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 1130500274633703462) (lf 17114325179) (lf 17114325179)) (lf 1859779) (lf 3178833)) (node (node (lf 10773348921001831055364) (lf 8486529207877977800782) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 1130512371275055172) (lf 5436416071) (lf 5436416071)) (lf 1958095) (lf 3441023))) (node (node (node (lf 756688309946728580) (lf 15436128358) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1466531) (lf 1130504671069667342) (lf 1466531) (lf 1466531)) (node (lf 114912791199888) (lf 882786895388688404) (lf 114912791199888) (lf 114912791199888)) (lf 2056379)) (node (node (lf 12147925139) (lf 1116998268757737518) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 103360737280026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967399051466) (lf 7969822198936891752496) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490079)) (node (node (lf 18144022421519) (lf 9150512907644345892928) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115691421873) (lf 1130504673351368752) (lf 106115691421873) (lf 106115691421873)) (lf 57731273252903) (lf 3359067)) (node (node (lf 2751782949) (lf 136353804124246) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1130525565549002822) (lf 14698520779) (lf 14698520779)) (lf 974931) (lf 139646903238702)))) (node (node (node (node (lf 1138823) (lf 1144016568860000314) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 7231979437793722482700) (lf 121510062301325) (lf 121510062301325)) (lf 8121131093)) (node (node (lf 43433863667727) (lf 1144040758115811430) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 1044959917650018318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 999881586956779542) (lf 52232775721031) (lf 52232775721031)) (lf 8389599297)) (node (node (lf 2214797333) (lf 8412580087702768582708) (lf 2214797333) (lf 2214797333)) (node (lf 12953559221) (lf 1130506871300915232) (lf 12953559221) (lf 12953559221)) (lf 69825364418639) (lf 3375413)) (node (node (lf 122608365592727) (lf 9298185939426093072448) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161600707) (lf 1130512370469748792) (lf 14161600707) (lf 14161600707)) (lf 892971) (lf 3441003))) (node (node (node (lf 1155205) (lf 13691314252) (lf 1155205) (lf 1155205)) (node (lf 103365905563788) (lf 1022413881831981068) (lf 103365905563788) (lf 103365905563788)) (node (lf 100949364644900102929465358) (lf 720654007852548110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800679)) (node (node (lf 3288473613) (lf 9371810767442782191646) (lf 3288473613) (lf 3288473613)) (node (lf 66524279119897) (lf 1022439171136667668) (lf 66524279119897) (lf 66524279119897)) (node (lf 999917878962176198) (lf 882793492458504218) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326217)) (node (node (lf 32437673615371) (lf 105565599039546) (lf 32437673615371) (lf 32437673615371)) (node (lf 69823350956063) (lf 1022418281489170468) (lf 69823350956063) (lf 69823350956063)) (lf 1144036915530088654) (lf 3342661)) (node (node (lf 106113677910169) (lf 9372062994310682837068) (lf 106113677910169) (lf 106113677910169)) (node (lf 98530627489893313900199942) (lf 990895278759051324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1126030763894587562) (lf 3187075))) (node (node (node (lf 598041) (lf 1026938371845161046) (lf 598041) (lf 598041)) (node (lf 1450129) (lf 1022398488803180558) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125265038) (lf 7969822180245194080270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905574121656)) (node (node (lf 1812111379) (lf 138549069316126) (lf 1812111379) (lf 1812111379)) (node (lf 136901614280873) (lf 1022435872735952918) (lf 136901614280873) (lf 136901614280873)) (node (lf 52233044189211) (lf 7969822190140798730272) (lf 52233044189211) (lf 52233044189211)) (lf 3326229)) (node (node (lf 14832607381) (lf 138550948364346) (lf 14832607381) (lf 14832607381)) (node (lf 35738356260897) (lf 1130506871703568422) (lf 35738356260897) (lf 35738356260897)) (lf 57731139018789) (lf 3342673)) (node (node (lf 15369314469) (lf 1026938369496236116) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 1130522266879852612) (lf 5973286981) (lf 5973286981)) (lf 16040927409) (lf 3277185))) (node (node (node (lf 2885787659) (lf 16643981319) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 1130507969604599822) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 8117288049742616723476) (lf 6107619411) (lf 6107619411)) (lf 8389369917)) (node (node (lf 10256524826167014998022) (lf 1144027563506122798) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126004373065261234) (lf 124807857881114) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 51133398294605) (lf 8560136028093227171896) (lf 51133398294605) (lf 51133398294605)) (lf 3244321)) (node (node (lf 52228882915351) (lf 1035933474257272896) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115691323553) (lf 1022424879364341808) (lf 106115691323553) (lf 106115691323553)) (lf 1071984270166999238) (lf 3490139)) (node (node (lf 3288670245) (lf 9372081014206750490710) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1022438075651555408) (lf 13893197963) (lf 13893197963)) (lf 679987) (lf 98961684070407)))) (node (node (node (node (lf 1204363) (lf 105562042433600) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 9372081021903331885156) (lf 1400971) (lf 1400971)) (node (lf 990906280989769868) (lf 7231790287708884205582) (lf 990906280989769868) (lf 990906280989769868)) (lf 8389566517)) (node (node (lf 113810124955787) (lf 1144052852877934716) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819308711) (lf 1022407285298987028) (lf 12819308711) (lf 12819308711)) (node (lf 52232641372183) (lf 7231844335302459260950) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 5972959257) (lf 1026919677798547508) (lf 5972959257) (lf 5972959257)) (node (lf 16980123837) (lf 1022425977802244128) (lf 16980123837) (lf 16980123837)) (lf 12913148743045081579550) (lf 3309881)) (node (node (lf 999903581619609750) (lf 9372081002112122585152) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 97926090784102505085681668) (lf 1130524465097834552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811051) (lf 3285391))) (node (node (node (lf 122887) (lf 963883579015348302) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 1022420478901846028) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945547) (lf 882783596853805070) (lf 122609573945547) (lf 122609573945547)) (lf 8121147497)) (node (node (lf 5436219409) (lf 9371864810638310735902) (lf 5436219409) (lf 5436219409)) (node (lf 12953526453) (lf 137998775828502) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 999890383049900058) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260685)) (node (node (lf 10404224882845061103626) (lf 112162668904506) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216607263) (lf 1022424878559035428) (lf 69823216607263) (lf 69823216607263)) (lf 1144036915261587614) (lf 3293511)) (node (node (lf 2617548835) (lf 9298122896727891165262) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1022424880303865918) (lf 118211393151171) (lf 118211393151171)) (lf 8523735143) (lf 3416479))) (node (node (node (lf 1253511) (lf 14630821978) (lf 1253511) (lf 1253511)) (node (lf 3959857203) (lf 137998238957582) (lf 3959857203) (lf 3959857203)) (node (lf 44535523155985) (lf 8117540248023215046670) (lf 44535523155985) (lf 44535523155985)) (lf 2056315)) (node (node (lf 12013723795) (lf 12080021550) (lf 12013723795) (lf 12013723795)) (node (lf 9150449853405299277976) (lf 1022439171270885398) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 104576584825608357357895706) (lf 8117450185926272122912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 120958896832660) (lf 112163071557696) (lf 120958896832660) (lf 120958896832660)) (node (lf 4362575929) (lf 1022431475763118118) (lf 4362575929) (lf 4362575929)) (lf 134705812644037) (lf 3490133)) (node (node (lf 10846892702916925472774) (lf 15435874388) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 1130525565414785092) (lf 7047159881) (lf 7047159881)) (lf 15973810352) (lf 10604306462))) (node (node (node (lf 13624270987) (lf 16912449543) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1022425976594284558) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 8117396136133673811988) (lf 14430134419) (lf 14430134419)) (lf 139104999932092)) (node (node (lf 10671562903) (lf 16643981358) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 138003205521434) (lf 1548349) (lf 1548349)) (node (lf 139103053766861) (lf 7969876248729490063420) (lf 139103053766861) (lf 139103053766861)) (lf 3260709)) (node (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288670369) (lf 1022431476434206768) (lf 106115288670369) (lf 106115288670369)) (lf 66527500755045) (lf 3342687)) (node (node (lf 7046832169) (lf 138553095848026) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1022438076188426328) (lf 51132458688581) (lf 51132458688581)) (lf 2007251) (lf 1026919680013271092))))) (node (node (node (node (node (lf 286739) (lf 864793391962521658) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 136354743648356) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 1130525567025397852) (lf 51132458639373) (lf 51132458639373)) (lf 1859795)) (node (node (lf 1207006482650996740) (lf 1035953267547095140) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 93091568025196665124454420) (lf 1022435872199081998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076821) (lf 720658405899059222) (lf 51133264076821) (lf 51133264076821)) (lf 140204511707358)) (node (node (lf 14429708439) (lf 7084387492795500675124) (lf 14429708439) (lf 14429708439)) (node (lf 12953559227) (lf 1022407286104293408) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 8191345264005464424508) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 105014166282391) (lf 9371927879724791709760) (lf 105014166282391) (lf 105014166282391)) (node (lf 869298094524989600) (lf 1130525564072607792) (lf 869298094524989600) (lf 869298094524989600)) (lf 16712016101) (lf 3506533))) (node (node (node (lf 1597603) (lf 1026926277083037760) (lf 1597603) (lf 1597603)) (node (lf 11879669901) (lf 1022398488668962828) (lf 11879669901) (lf 11879669901)) (node (lf 52232238784583) (lf 6493929531958414721038) (lf 52232238784583) (lf 52232238784583)) (lf 16712114405)) (node (node (lf 927828394254614662) (lf 102265185058846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 104465954128038) (lf 1022420479438716948) (lf 104465954128038) (lf 104465954128038)) (node (lf 119311441748119) (lf 8560136009401529499670) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 14563877015) (lf 139650057355316) (lf 14563877015) (lf 14563877015)) (node (lf 2072765) (lf 1130522264463933472) (lf 2072765) (lf 2072765)) (lf 140202699612367) (lf 3506491)) (node (node (lf 10625612834976808763408) (lf 119860458373196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125357547602052) (lf 1022425979681292348) (lf 125357547602052) (lf 125357547602052)) (lf 1958091) (lf 3473779))) (node (node (node (lf 1237127) (lf 1144027564110495822) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1022431474018287628) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 6493974567954688507918) (lf 122609439695047) (lf 122609439695047)) (lf 8120901689)) (node (node (lf 11879456909) (lf 10603888670) (lf 11879456909) (lf 11879456909)) (node (lf 12953526425) (lf 1022413882503069718) (lf 12953526425) (lf 12953526425)) (node (lf 12691900403601495359512) (lf 990910671452045338) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260687)) (node (node (lf 12684894357) (lf 963872580610719802) (lf 12684894357) (lf 12684894357)) (node (lf 17114341567) (lf 1022439172210409508) (lf 17114341567) (lf 17114341567)) (lf 811075) (lf 3440975)) (node (node (lf 55528894275619) (lf 136353267253326) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575865442438) (lf 1130525565012131902) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7449731119) (lf 3359103))) (node (node (node (lf 1253521) (lf 15301640197) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 1130494775464869902) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 7231799298206673846292) (lf 14027448525) (lf 14027448525)) (lf 2072827)) (node (node (lf 10182836929063844724740) (lf 963875879145439278) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 124805575901210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 8117414160427787976742) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 18144022454287) (lf 8043708263219759530048) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543153) (lf 1130525563401519142) (lf 4362543153) (lf 4362543153)) (lf 1099004218327990436) (lf 3227993)) (node (node (lf 15503515811) (lf 9298140915524447191126) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 1022438074980466758) (lf 6107553867) (lf 6107553867)) (lf 958547) (lf 1089582)))) (node (node (node (node (lf 1204357) (lf 1026922978548154426) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 7969633027961332547596) (lf 114912724082885) (lf 114912724082885)) (lf 2007157)) (node (node (lf 13758505101) (lf 1144039658604183652) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 1130524462279262222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 882787994900316182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523849849)) (node (node (lf 2214797335) (lf 7527136372163099492404) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 1022418281220735008) (lf 1548475) (lf 1548475)) (node (lf 69825364451407) (lf 8191345269503022563398) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 122608365609119) (lf 138551351017536) (lf 122608365609119) (lf 122608365609119)) (node (lf 13624713411) (lf 1130507972423172152) (lf 13624713411) (lf 13624713411)) (lf 909421) (lf 3309929))) (node (node (node (lf 172037) (lf 1144019867394883648) (lf 172037) (lf 172037)) (node (lf 12684927117) (lf 1130491476795719692) (lf 12684927117) (lf 12684927117)) (node (lf 52232238784527) (lf 7969669057857863204878) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829)) (node (node (lf 3288473615) (lf 8043645194133278556190) (lf 3288473615) (lf 3288473615)) (node (lf 104465551376534) (lf 1022431474555158548) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976631495) (lf 792721498568917018) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 12416458905) (lf 864793388674187322) (lf 12416458905) (lf 12416458905)) (node (lf 69823350956091) (lf 1130525562998865952) (lf 69823350956091) (lf 69823350956091)) (lf 122609976598687) (lf 3359043)) (node (node (lf 10625612834976808763408) (lf 138552156323916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 47834058006599) (lf 972880880249536572) (lf 47834058006599) (lf 47834058006599)) (lf 2056395) (lf 3408249))) (node (node (node (lf 204817) (lf 139646903238740) (lf 204817) (lf 204817)) (node (lf 1369129474381381648) (lf 1022439170599796748) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8191291231262545068174) (lf 7969714093854136991758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641107641)) (node (node (lf 14027202705) (lf 125354929586206) (lf 14027202705) (lf 14027202705)) (node (lf 106115288703145) (lf 1022425977131155478) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564376728) (lf 7969741125347505913888) (lf 14564376728) (lf 14564376728)) (lf 3195157)) (node (node (lf 14832607393) (lf 125356808634426) (lf 14832607393) (lf 14832607393)) (node (lf 17114325151) (lf 1022418281623388198) (lf 17114325151) (lf 17114325151)) (lf 1859747) (lf 3211601)) (node (node (lf 88255274414891845003001860) (lf 9372062995410194464846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022431477776384068) (lf 5973286983) (lf 5973286983)) (lf 17114718439) (lf 3473791))) (node (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 846754801915494414) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 990873288056193044) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 12147957909) (lf 1135012667535654958) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559987) (lf 124807186710554) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020867820241098) (lf 7010609525898806263864) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522847)) (node (node (lf 52229017165847) (lf 9298086860234290741312) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115691421857) (lf 1022420481317765168) (lf 106115691421857) (lf 106115691421857)) (lf 108203214782563847118798918) (lf 3391835)) (node (node (lf 3288670247) (lf 138552827412566) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1044959921408114758) (lf 13758980235) (lf 13758980235)) (lf 974899) (lf 139647037456430)))) (node (node (node (node (lf 1204359) (lf 1144016568994218042) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 139654889193596) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 5534689832924518449166) (lf 121509793800333) (lf 121509793800333)) (lf 8121131061)) (node (node (lf 81604190059559036492267526) (lf 1144040758250029158) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 1022399588717477908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317923927) (lf 6493974572352735019030) (lf 65427317923927) (lf 65427317923927)) (lf 211114555015232)) (node (node (lf 3825410069) (lf 9371810779537410097204) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 1022421579755667488) (lf 12953559221) (lf 12953559221)) (lf 52232641437727) (lf 3424565)) (node (node (lf 122608365592719) (lf 9371972915721065496640) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 1130517868027969592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909387) (lf 3457387))) (node (node (node (lf 1220741) (lf 1026932874152804428) (lf 1220741) (lf 1220741)) (node (lf 103365502861452) (lf 1130500272888872972) (lf 103365502861452) (lf 103365502861452)) (node (lf 100949364644900102929432590) (lf 792711602964217870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523800663)) (node (node (lf 5435957261) (lf 7600977379558972555294) (lf 5435957261) (lf 5435957261)) (node (lf 11511056563710483300376) (lf 1130525562193559572) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 999917878962176150) (lf 972865486348091418) (lf 999917878962176150) (lf 999917878962176150)) (lf 3178765)) (node (node (lf 50031738740763) (lf 8412580091001303466042) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576082975) (lf 1130504672546062372) (lf 34638576082975) (lf 34638576082975)) (lf 1004422578034032798) (lf 3211591)) (node (node (lf 12953329817) (lf 9372081008709192351820) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 1022438074309378108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389501029) (lf 3219847))) (node (node (node (lf 79791760605869320014184452) (lf 1135024762902249558) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12953460905) (lf 1022399588314824718) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092016033906830) (lf 7969840194643703595022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905573990584)) (node (node (lf 1812127763) (lf 139648580960286) (lf 1812127763) (lf 1812127763)) (node (lf 136901614280857) (lf 1130522263792844822) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909905995) (lf 8117396142730743578656) (lf 52232909905995) (lf 52232909905995)) (lf 3162391)) (node (node (lf 14832607373) (lf 139650460008506) (lf 14832607373) (lf 14832607373)) (node (lf 4362592313) (lf 1130507971215212582) (lf 4362592313) (lf 4362592313)) (lf 107598678076773038304280644) (lf 3375445)) (node (node (lf 15369412773) (lf 14630469716) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 1022438074846249028) (lf 7047028805) (lf 7047028805)) (lf 16040730801) (lf 105562042269703))) (node (node (node (lf 1812062219) (lf 16644104312) (lf 1812062219) (lf 1812062219)) (node (lf 31339638579221) (lf 882783598934523918) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107586579) (lf 7010501419716539875348) (lf 6107586579) (lf 6107586579)) (lf 114852565098911132447113276)) (node (node (lf 84023517438318590189256710) (lf 688174) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004373065261226) (lf 124808529051674) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 68725718605909) (lf 7231979464182001549372) (lf 68725718605909) (lf 68725718605909)) (lf 3277089)) (node (node (lf 34636696870927) (lf 1116998268757901376) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557171377) (lf 1130511270421233712) (lf 106115557171377) (lf 106115557171377)) (lf 1071984270166999206) (lf 3539291)) (node (node (lf 3825541157) (lf 125358956118106) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1130524466708447312) (lf 14698504387) (lf 14698504387)) (lf 111830139851395718072385586) (lf 98965106884660)))) (node (node (node (node (lf 1335435) (lf 963875882433953856) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 9372081023002843512934) (lf 12550758563) (lf 12550758563)) (node (lf 990904631520952460) (lf 7969660050658608447502) (lf 990904631520952460) (lf 990904631520952460)) (lf 7852564565)) (node (node (lf 711647915559436422) (lf 10603577374) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819308695) (lf 1022408384810631188) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151174) (lf 7969714098252183502870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 5973155865) (lf 119858847760436) (lf 5973155865) (lf 5973155865)) (node (lf 16980123837) (lf 1130512368859136032) (lf 16980123837) (lf 16980123837)) (lf 12913288357382309134366) (lf 3359035)) (node (node (lf 999903581619609742) (lf 113263388508236) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 97926681115941660810297348) (lf 1022439173552586808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 614443) (lf 3482023))) (node (node (node (lf 188423) (lf 981897977524863054) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 1022421578413490188) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 972855590743392270) (lf 114912858300559) (lf 114912858300559)) (lf 66528440295513)) (node (node (lf 9731956877) (lf 113260301500446) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 1022405086409916438) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 828759092217905178) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 10404368998033136959498) (lf 9298077849736501100602) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575611) (lf 1022425978070679588) (lf 12953575611) (lf 12953575611)) (lf 9371950412022486253726) (lf 3342663)) (node (node (lf 11208532131) (lf 119860592590926) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1022431477373730878) (lf 127008023109831) (lf 127008023109831)) (lf 7449927759) (lf 3441021))) (node (node (node (lf 1384583) (lf 14630838362) (lf 1384583) (lf 1384583)) (node (lf 3959840803) (lf 1022405085873045518) (lf 3959840803) (lf 3959840803)) (node (lf 12396576851988690042896) (lf 8191327224318187470862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1024123)) (node (node (lf 14161207443) (lf 918836583665713198) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1130525562327777302) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 8560262115688654241824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293463)) (node (node (lf 120958896832652) (lf 9150503900445091135552) (lf 120958896832652) (lf 120958896832652)) (node (lf 35738221944865) (lf 1130517866820010022) (lf 35738221944865) (lf 35738221944865)) (lf 134705812644005) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 16643981396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1044959921273897028) (lf 1663051) (lf 1663051)) (lf 130857454665904) (lf 1134993976576671774))) (node (node (node (lf 909820592747806859) (lf 16912539772) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638464533) (lf 1130512367651176462) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 7010609506107596963860) (lf 14698569923) (lf 14698569923)) (lf 1139548161054572732)) (node (node (lf 118208171548823) (lf 16912449582) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738222026805) (lf 124809334456346) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853197) (lf 8117450201319434911804) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 86441664369572614550798350) (lf 9298122889031309770816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 869299194305118384) (lf 1022435874480783408) (lf 869299194305118384) (lf 869299194305118384)) (lf 13282196222757367775272) (lf 3514795)) (node (node (lf 7046897705) (lf 139652607492186) (lf 7046897705) (lf 7046897705)) (node (lf 51132458688525) (lf 1130524467245318232) (lf 51132458688525) (lf 51132458688525)) (lf 2007219) (lf 1026919680147488820))))) (node (node (node (node (node (lf 548883) (lf 864793392096739386) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 138553766936676) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 1044959922884509788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859763)) (node (node (lf 1155211) (lf 1035953267681312868) (lf 1155211) (lf 1155211)) (node (lf 103916265447589) (lf 1130522263255973902) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 792716001010728982) (lf 48933972254741) (lf 48933972254741)) (lf 140204511707326)) (node (node (lf 7895918115861830975622) (lf 102266661453876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559227) (lf 1022408385615937568) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 8560280145480326545468) (lf 52232909938767) (lf 52232909938767)) (lf 3506479)) (node (node (lf 122606352326807) (lf 125357211287616) (lf 122606352326807) (lf 122606352326807)) (node (lf 4765294659) (lf 1044959919931719728) (lf 4765294659) (lf 4765294659)) (lf 136904835899561) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 1026926277217255488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025445) (lf 1022399588180606988) (lf 12685025445) (lf 12685025445)) (node (lf 61028331806791) (lf 6789077437138304417806) (lf 61028331806791) (lf 61028331806791)) (lf 16712114357)) (node (node (lf 1187857) (lf 9297996769550045495326) (lf 1187857) (lf 1187857)) (node (lf 104465954128022) (lf 1022421578950361108) (lf 104465954128022) (lf 104465954128022)) (node (lf 122610110881991) (lf 7969876227838769135638) (lf 122610110881991) (lf 122610110881991)) (lf 3383707)) (node (node (lf 10805780629) (lf 8486529193584326639668) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1022438072430329888) (lf 1564735) (lf 1564735)) (lf 122610245034143) (lf 3522875)) (node (node (lf 1297054836638023696) (lf 9371927886321861476428) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1026932878448541828) (lf 1130512370738184252) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1958059) (lf 3506547))) (node (node (node (lf 1368199) (lf 1089620) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 1130517865075179532) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609439662223) (lf 6789122473134578204686) (lf 122609439662223) (lf 122609439662223)) (lf 113643491687329514818043960)) (node (node (lf 14026940557) (lf 117658348077086) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 1022420479572934678) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601361141784) (lf 999920069864292378) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293455)) (node (node (lf 14832378005) (lf 12482936890) (lf 14832378005) (lf 14832378005)) (node (lf 140200686117023) (lf 1044959919126413348) (lf 140200686117023) (lf 140200686117023)) (lf 1876195) (lf 3457359)) (node (node (lf 55528894308389) (lf 138552290541646) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1044959920871243838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958119) (lf 3383707))) (node (node (node (lf 1384593) (lf 15301910628) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 1022413881966198798) (lf 12148170899) (lf 12148170899)) (node (lf 14027448465) (lf 8117243013746342936596) (lf 14027448465) (lf 14027448465)) (lf 2089211)) (node (node (lf 10182981044251920580612) (lf 12885426222) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 124805710135322) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 8117450189224807006246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 34636831121435) (lf 113262583201856) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362543137) (lf 1044959919260631078) (lf 4362543137) (lf 4362543137)) (lf 1892455) (lf 3277145)) (node (node (lf 1035920284480454790) (lf 125358687682646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1130524466037358662) (lf 13893214411) (lf 13893214411)) (lf 958515) (lf 1105966)))) (node (node (node (node (lf 1335429) (lf 1026922978682372154) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 139653412798566) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 999876089398640652) (lf 121510062301387) (lf 121510062301387)) (lf 8389599349)) (node (node (lf 1679501) (lf 1144039658738401380) (lf 1679501) (lf 1679501)) (node (lf 9002857885867424759972) (lf 1022439170734014478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 972859988789903382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523849793)) (node (node (lf 3825410071) (lf 864790090139303988) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1130504672277626912) (lf 16980091067) (lf 16980091067)) (node (lf 52232909873183) (lf 8191345275000580702288) (lf 52232909873183) (lf 52232909873183)) (lf 3260721)) (node (node (lf 105014031999119) (lf 139650862661696) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161584323) (lf 1022424879901212728) (lf 14161584323) (lf 14161584323)) (lf 893027) (lf 3359083))) (node (node (node (lf 303109) (lf 1144019867529101376) (lf 303109) (lf 303109)) (node (lf 103365905563812) (lf 1022407284762116108) (lf 103365905563812) (lf 103365905563812)) (node (lf 52232104501263) (lf 8117243010447808053262) (lf 52232104501263) (lf 52232104501263)) (lf 8523817079)) (node (node (lf 5435957263) (lf 105563719991326) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1022435872601735188) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 828750296124751898) (lf 122609976631447) (lf 122609976631447)) (lf 3260681)) (node (node (lf 14563942553) (lf 7896071256936496496698) (lf 14563942553) (lf 14563942553)) (node (lf 35738356146207) (lf 1044959918857977888) (lf 35738356146207) (lf 35738356146207)) (lf 140202699579551) (lf 3195205)) (node (node (lf 1297071879269580816) (lf 139651667968076) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 56630687899719) (lf 1022435875286089788) (lf 56630687899719) (lf 56630687899719)) (lf 2056363) (lf 3424633))) (node (node (node (lf 335889) (lf 139647037456468) (lf 335889) (lf 335889)) (node (lf 1450153) (lf 1130525561656688652) (lf 1450153) (lf 1450153)) (node (lf 8781587041621250719886) (lf 8117288046444081840142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136904835801273)) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (node (lf 106115288703129) (lf 1022431474689376278) (lf 106115288703129) (lf 106115288703129)) (node (lf 16644776088) (lf 6789194540624220913696) (lf 16644776088) (lf 16644776088)) (lf 3277077)) (node (node (lf 12684796045) (lf 126456320278586) (lf 12684796045) (lf 12684796045)) (node (lf 1144019871287689374) (lf 1130504672680280102) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1876069) (lf 3244369)) (node (node (lf 12148056227) (lf 9372081009808703979598) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 1130517868833275972) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 3506559))) (node (node (node (lf 1006739467) (lf 16643981317) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 1022420479036063758) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 6493974571253223391252) (lf 5839167571) (lf 5839167571)) (lf 8389501021)) (node (node (lf 810731505810817156) (lf 13690830894) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559979) (lf 124807320944666) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126021967331868874) (lf 7231970454783723536440) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178785)) (node (node (lf 52229017165839) (lf 9371873836529263165504) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691389105) (lf 1130506872374657072) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118798886) (lf 3440987)) (node (node (lf 3825541159) (lf 139652339056726) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1022435876628267088) (lf 13893198019) (lf 13893198019)) (lf 811091) (lf 837768495797583924)))) (node (node (node (node (lf 1335431) (lf 918839886025949248) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 9150621013826612281444) (lf 1400995) (lf 1400995)) (node (lf 990906280989769924) (lf 666610811921399822) (lf 990906280989769924) (lf 990906280989769924)) (lf 8389566565)) (node (node (lf 81605370651179753903570950) (lf 1144052852743716988) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857885867424645268) (lf 1022405086275698708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 6789122477532624715798) (lf 48934106488855) (lf 48934106488855)) (lf 3162371)) (node (node (lf 5972893717) (lf 112162266251316) (lf 5972893717) (lf 5972893717)) (node (lf 139101174472885) (lf 1130507970812559392) (lf 139101174472885) (lf 139101174472885)) (lf 69825364418591) (lf 3227961)) (node (node (lf 855771900802154638) (lf 9298194946625347829824) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 1022435875017654328) (lf 1613893) (lf 1613893)) (lf 909355) (lf 3506539))) (node (node (node (lf 1351813) (lf 1144026464464650316) (lf 1351813) (lf 1351813)) (node (lf 103365905514636) (lf 1022418279878557708) (lf 103365905514636) (lf 103365905514636)) (node (lf 100949364644899552838074382) (lf 828740400520052750) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986798679)) (node (node (lf 3288604689) (lf 112160789856286) (lf 3288604689) (lf 3288604689)) (node (lf 11511308769138242289688) (lf 1044959918052671508) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 972895731106496662) (lf 990879885126008858) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195149)) (node (node (lf 50031738707987) (lf 9298023806540972556346) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705583) (lf 1022420480512458788) (lf 69823216705583) (lf 69823216705583)) (lf 1144036915530088606) (lf 3227975)) (node (node (lf 12953329809) (lf 13825114190) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 1044959920737026108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693645) (lf 3375485))) (node (node (node (lf 1106053) (lf 1144031962022789206) (lf 1106053) (lf 1106053)) (node (lf 12953460881) (lf 1130485979371716622) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 7969876223440722624526) (lf 1712209) (lf 1712209)) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 8486529181489698734110) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 1022438071759241238) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357961290) (lf 7231970441589584003104) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 103364831641740) (lf 8486529196882861523002) (lf 103364831641740) (lf 103364831641740)) (node (lf 4362592289) (lf 1022424878693253158) (lf 4362592289) (lf 4362592289)) (lf 107598678076773038304280612) (lf 3424597)) (node (node (lf 8412526037914533249156) (lf 1026940568519524436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1130524465903140932) (lf 5973352521) (lf 5973352521)) (lf 15638077617) (lf 927828393717252126))) (node (node (node (lf 9597722763) (lf 16912449541) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1022424877082640398) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 6789194534027151147028) (lf 14698602707) (lf 14698602707)) (lf 139105000128732)) (node (node (lf 10256777027746147745798) (lf 14630469678) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126003273486450858) (lf 138002668584986) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 8560145037491505184828) (lf 68725718605901) (lf 68725718605901)) (lf 3178789)) (node (node (lf 52228882915343) (lf 1135012667535818816) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171361) (lf 1022425978875985968) (lf 106115557171361) (lf 106115557171361)) (lf 1071983720075411622) (lf 3162463)) (node (node (lf 7046766629) (lf 126458467762266) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1130525566220091472) (lf 14698504331) (lf 14698504331)) (lf 2056437) (lf 12080685108)))) (node (node (node (node (lf 1597579) (lf 981890280943468608) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 9372081032898448162936) (lf 12550758539) (lf 12550758539)) (node (lf 990906280989720716) (lf 8117234003248553295886) (lf 990906280989720716) (lf 990906280989720716)) (lf 7852564533)) (node (node (lf 7600770206283894702214) (lf 1134993975837835294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416508055) (lf 1022413882368851988) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151126) (lf 8117288050842128351254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 10268893333) (lf 125356405981236) (lf 10268893333) (lf 10268893333)) (node (lf 1548469) (lf 1022431475360464928) (lf 1548469) (lf 1548469)) (lf 122610245099727) (lf 3391803)) (node (node (lf 8191210140627843072142) (lf 963882476215369804) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840311491) (lf 1130525564609478712) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133264657432618) (lf 3359091))) (node (node (node (lf 319495) (lf 13825531982) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 1022424876948422668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 990869989521309710) (lf 122609573945543) (lf 122609573945543)) (lf 66528440295481)) (node (node (lf 10805715087) (lf 9298086841542593069086) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 1130491477466808342) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 999895880608120858) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 10404369013426501148690) (lf 9371864826031473524794) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691405471) (lf 1022431475628900388) (lf 106115691405471) (lf 106115691405471)) (lf 1859683) (lf 3375437)) (node (node (lf 11476967587) (lf 9298140911126400680014) (lf 11476967587) (lf 11476967587)) (node (lf 963883583311200390) (lf 1130517868430622782) (lf 963883583311200390) (lf 963883583311200390)) (lf 7449927727) (lf 3473789))) (node (node (node (lf 1187973) (lf 1135026961925505114) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 1130491476929937422) (lf 3959840787) (lf 3959840787)) (node (lf 1513254010252525584) (lf 8191345238716696985614) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1040507)) (node (node (lf 945853788350218387) (lf 12482723886) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638710399003) (lf 1044959918186889238) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 7010591500505180471332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326231)) (node (node (lf 120958896734348) (lf 9298077853035035983936) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575921) (lf 1022435873809694758) (lf 4362575921) (lf 4362575921)) (lf 128108474179749) (lf 3473751)) (node (node (lf 10847144904496058220550) (lf 16912449620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1130517868967493702) (lf 5302231115) (lf 5302231115)) (lf 15973613744) (lf 102263507337262))) (node (node (node (lf 1155085) (lf 17046741118) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 1022431474152505358) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 8560136008302017871892) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 10671546515) (lf 17046683694) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 124809468690458) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 8560172059089269456956) (lf 16980353243) (lf 16980353243)) (lf 3211559)) (node (node (lf 86441664369572614550765582) (lf 9371909865326282195008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 869299194305118368) (lf 1022438073504071728) (lf 869299194305118368) (lf 869299194305118368)) (lf 15638257893) (lf 3375461)) (node (node (lf 11342766245) (lf 8486529214475047567450) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 999917871176597592) (lf 51132727140421) (lf 51132727140421)) (lf 2056419) (lf 1135006071204577332))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12483338298) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 139653278580836) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1044959923018727518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1728691)) (node (node (lf 13758472331) (lf 1135032459349426276) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 990869989991612430) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 828744798566563862) (lf 51132995510293) (lf 51132995510293)) (lf 140204511576254)) (node (node (lf 1253401) (lf 8412553066105004310580) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 1022413883174158368) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451415) (lf 8117459212916736180292) (lf 69825364451415) (lf 69825364451415)) (lf 3522863)) (node (node (lf 105014166282383) (lf 126456722931776) (lf 105014166282383) (lf 105014166282383)) (node (lf 97322144410151951708749891) (lf 1022420481854636088) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16712016041) (lf 3424615))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 11879620749) (lf 124803965206540) (lf 11879620749) (lf 11879620749)) (node (lf 44535523106831) (lf 6936651389728249266190) (lf 44535523106831) (lf 44535523106831)) (lf 16980549861)) (node (node (lf 1140973581) (lf 7527136360068471586846) (lf 1140973581) (lf 1140973581)) (node (lf 101167016493206) (lf 1022424877485293588) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610110881943) (lf 8117450180428713984022) (lf 122610110881943) (lf 122610110881943)) (lf 3178761)) (node (node (lf 12416393365) (lf 9371972909123995729972) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244527) (lf 1130524463487221792) (lf 35738356244527) (lf 35738356244527)) (lf 140202699612319) (lf 3350935)) (node (node (lf 1297071879269629976) (lf 125358016593996) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 125358017388676) (lf 1022431477239513148) (lf 125358017388676) (lf 125358017388676)) (lf 1859787) (lf 3539315))) (node (node (node (lf 1630343) (lf 1106004) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681310224) (lf 1022435872064864268) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 131406606491791) (lf 6936696425724523053070) (lf 131406606491791) (lf 131406606491791)) (lf 136905641238745)) (node (node (lf 11879587985) (lf 9298122870339612098590) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 1130506870629826582) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 6493992592248802672672) (lf 136903762043033) (lf 136903762043033)) (lf 3326223)) (node (node (lf 12684894349) (lf 117660227125306) (lf 12684894349) (lf 12684894349)) (node (lf 12819325087) (lf 1022413883576811558) (lf 12819325087) (lf 12819325087)) (lf 1892579) (lf 3490127)) (node (node (lf 10773132748219717271556) (lf 139651802185806) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1022425980218163268) (lf 4899528773) (lf 4899528773)) (lf 2089199) (lf 3408255))) (node (node (node (lf 1384601) (lf 15301927012) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 1022418280012775438) (lf 1532083) (lf 1532083)) (node (lf 14027432081) (lf 720657306387431444) (lf 14027432081) (lf 14027432081)) (lf 2056411)) (node (node (lf 83418980840614172431630340) (lf 1035933474257109038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178115550791936065562) (lf 124806381305882) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967399051474) (lf 7231952435987167510576) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408159)) (node (node (lf 52229017165851) (lf 8486430120989594075200) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362477601) (lf 1022418282294476848) (lf 4362477601) (lf 4362477601)) (lf 65427989127239) (lf 3342681)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1022439174492110918) (lf 13758980291) (lf 13758980291)) (lf 974947) (lf 138547525812270)))) (node (node (node (node (lf 1597573) (lf 1135009369739460666) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 138555109113976) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 6051252709085342334988) (lf 121510062301381) (lf 121510062301381)) (lf 8121131109)) (node (node (lf 1171471) (lf 1135033558995271782) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1130525561790906382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 990874387567820822) (lf 1761367) (lf 1761367)) (lf 8523817025)) (node (node (lf 5972893719) (lf 105565196386356) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1022420480244023328) (lf 16980091067) (lf 16980091067)) (lf 69825364451359) (lf 3309873)) (node (node (lf 122606218043535) (lf 8486529200181396406336) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624729795) (lf 1022425979412856888) (lf 13624729795) (lf 13624729795)) (lf 893003) (lf 3391851))) (node (node (node (lf 565253) (lf 112159246417996) (lf 565253) (lf 565253)) (node (lf 96768433094796) (lf 1022408384273760268) (lf 96768433094796) (lf 96768433094796)) (node (lf 100949364644900102929465414) (lf 8191029986742780477454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147479)) (node (node (lf 2214731789) (lf 9298023791147809767454) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023605) (lf 1022438071625023508) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 846764694902669338) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 14564139161) (lf 8043645209526441345082) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956079) (lf 1022408385884373028) (lf 69823350956079) (lf 69823350956079)) (lf 140202699514015) (lf 3260741)) (node (node (lf 12953329823) (lf 9298185946023162839116) (lf 12953329823) (lf 12953329823)) (node (lf 56630687948871) (lf 1130522266342981692) (lf 56630687948871) (lf 56630687948871)) (lf 1663147) (lf 3449251))) (node (node (node (lf 598033) (lf 14362402902) (lf 598033) (lf 598033)) (node (lf 1581233) (lf 1044959917515800588) (lf 1581233) (lf 1581233)) (node (lf 8781650092566125297806) (lf 8191075022739054264334) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905574121688)) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184565) (lf 1130517865746268182) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 7231952427191074488352) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 14832279693) (lf 136351925076026) (lf 14832279693) (lf 14832279693)) (node (lf 1581121) (lf 1022420480646676518) (lf 1581121) (lf 1581121)) (lf 59930430971941) (lf 3260753)) (node (node (lf 12148088997) (lf 14362001492) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 1022435875822960708) (lf 5436416069) (lf 5436416069)) (lf 17114718415) (lf 3539327))) (node (node (node (lf 1812045835) (lf 16644087928) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 1130506870092955662) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 6789122476433113088020) (lf 6107603027) (lf 6107603027)) (lf 8389500989)) (node (node (lf 1237015) (lf 1144026463994478638) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 124807723647002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 7969840217733447778360) (lf 1810525) (lf 1810525)) (lf 3211553)) (node (node (lf 17044242358287) (lf 12885590080) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115691389089) (lf 1130507971886301232) (lf 106115691389089) (lf 106115691389089)) (lf 131407143297191) (lf 3473755)) (node (node (lf 7046766631) (lf 8486529212276024311894) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 1130522267685158992) (lf 14698537163) (lf 14698537163)) (lf 811059) (lf 864790093561856052)))) (node (node (node (node (lf 1597575) (lf 927847085414924352) (lf 1597575) (lf 1597575)) (node (lf 1532075) (lf 9298194966416557129828) (lf 1532075) (lf 1532075)) (node (lf 936861435992506508) (lf 5903624714399380570126) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389566549)) (node (node (lf 81605370723245044590043142) (lf 1144052852273938439) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12819308723) (lf 1130491477332590612) (lf 12819308723) (lf 12819308723)) (node (lf 65427317907527) (lf 6936696430122569564182) (lf 65427317907527) (lf 65427317907527)) (lf 3195139)) (node (node (lf 3825475609) (lf 12080283700) (lf 3825475609) (lf 3825475609)) (node (lf 1581245) (lf 1022424878290599968) (lf 1581245) (lf 1581245)) (lf 69825364353055) (lf 3277113)) (node (node (lf 999887088878010510) (lf 9371981922920320254016) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 55531042086981) (lf 1022438074040942648) (lf 55531042086981) (lf 55531042086981)) (lf 811083) (lf 3539307))) (node (node (node (lf 1613957) (lf 1144026464598868044) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 1130504670935449612) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 846754799297970190) (lf 114912858300615) (lf 114912858300615)) (lf 2039929)) (node (node (lf 5436088337) (lf 8412634118803669221406) (lf 5436088337) (lf 5436088337)) (node (lf 94300641436780481642561560) (lf 124804636295190) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 999917878962077846) (lf 999887084514967578) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244301)) (node (node (lf 50031738707979) (lf 9371810782835944980538) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705567) (lf 1022421580024102948) (lf 69823216705567) (lf 69823216705567)) (lf 1144036915530023070) (lf 3260743)) (node (node (lf 864779649745617040) (lf 117661569302606) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 98531217821735768226848774) (lf 1130531062436134972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8389501005) (lf 3391869))) (node (node (node (lf 1187975) (lf 1144031962157006934) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 124804099424270) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 8117450176030667472910) (lf 44535523156041) (lf 44535523156041)) (lf 136904768684216)) (node (node (lf 14161191059) (lf 9298194927933650157598) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1130524462816133142) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357961242) (lf 8560136014899087638560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 120957017686156) (lf 9372080998813587701818) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738222010417) (lf 1022425978204897318) (lf 35738222010417) (lf 35738222010417)) (lf 107598678076771388835266596) (lf 3473749)) (node (node (lf 1368103) (lf 15301640276) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022439174357893188) (lf 7047094345) (lf 7047094345)) (lf 15973810384) (lf 981871589245796382))) (node (node (node (lf 11476787339) (lf 16912523388) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 1130511268139532302) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 7010591491709087449108) (lf 14430134467) (lf 14430134467)) (lf 139105000128700)) (node (node (lf 10256777031044749778950) (lf 15301640238) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1126004372998078634) (lf 124809065988122) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556749) (lf 7305793462074738245692) (lf 68725718556749) (lf 68725718556749)) (lf 3195173)) (node (node (lf 52228882882575) (lf 8043744292016778559552) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557105825) (lf 1130512369932877872) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 3318163)) (node (node (lf 3825606697) (lf 136354072559706) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1044959922079203408) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 12080701492)))) (node (node (node (node (lf 1335443) (lf 12885991488) (lf 1335443) (lf 1335443)) (node (lf 11879669925) (lf 1022395190134030348) (lf 11879669925) (lf 11879669925)) (node (lf 1695823) (lf 675618011176157198) (lf 1695823) (lf 1695823)) (lf 7852433461)) (node (node (lf 927820697673220230) (lf 98966650126366) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819259543) (lf 1022418280415428628) (lf 12819259543) (lf 12819259543)) (node (lf 122610110882003) (lf 8191075027137100775446) (lf 122610110882003) (lf 122610110882003)) (lf 3416479)) (node (node (lf 10805780631) (lf 136351522422836) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 1130517866417356832) (lf 16980091061) (lf 16980091061)) (lf 140202699612375) (lf 3440955)) (node (node (lf 1318945) (lf 13690896460) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 1044959920468590648) (lf 112163408068740) (lf 112163408068740)) (lf 1958115) (lf 3391859))) (node (node (node (lf 581639) (lf 1135020364855738446) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169870) (lf 1022425976460066828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 999877188910268430) (lf 114912858267791) (lf 114912858267791)) (lf 8121032793)) (node (node (lf 11879456911) (lf 9371873817837565493278) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 1022407285433204758) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 972885277557686298) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 10404369013426501148682) (lf 113262180548666) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200686117051) (lf 1022435873675477028) (lf 140200686117051) (lf 140200686117051)) (lf 827491) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 125358150811726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 972881979761164350) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523735119) (lf 3506557))) (node (node (node (lf 1253509) (lf 1144034161046044762) (lf 1253509) (lf 1253509)) (node (lf 1482931) (lf 1022407284896333838) (lf 1482931) (lf 1482931)) (node (lf 1513254010252492816) (lf 675621309711040532) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1007707)) (node (node (lf 1220629) (lf 1135009369000722478) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 124805307432986) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350227) (lf 7010609514903689986084) (lf 122610379350227) (lf 122610379350227)) (lf 3162395)) (node (node (lf 1302559) (lf 9371864829330008408128) (lf 1302559) (lf 1302559)) (node (lf 4362575905) (lf 1022438072832983078) (lf 4362575905) (lf 4362575905)) (lf 1099005867797004484) (lf 3178841)) (node (node (lf 10847144907794660253702) (lf 17046683732) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107537483) (lf 1022435875957178438) (lf 6107537483) (lf 6107537483)) (lf 15570960560) (lf 105562042269742))) (node (node (node (lf 1206973497100812292) (lf 17046683655) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93091568025198314593337380) (lf 1130517865209397262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380672499858) (lf 7969885233938512265236) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523604031)) (node (node (lf 118208171532435) (lf 1035953265466703918) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860085) (lf 138003608223770) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 8117459208518689669180) (lf 16980353229) (lf 16980353229)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 119859653066816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194305052832) (lf 1130524464560963632) (lf 869299194305052832) (lf 869299194305052832)) (lf 16712016103) (lf 3424613)) (node (node (lf 11879653543) (lf 9372081016405773746266) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1044959922616074328) (lf 44535388872717) (lf 44535388872717)) (lf 2056403) (lf 1144013270325116980))))))
set_option maxRecDepth 524288 in
private def p24586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c392879b0f5e1ca43c987a10f9e16742f984d30d010b5e2fe85a10cd217d424582d70ee2160c2ec85d70abe19442b0820b019600dc0348d55008e15cc127880b0fda201441387fb05fe074c3f747ed8b4217f42b980470cca19a43f687fb0d1a224a3f6c30105fa074c3f6480b8b4217f42b980470cd2223c40788290ff60bec0e987fc8ff72edc5a8856917491fe62c385d88ee3373c3b847c3819201a23b8c2d7091619942fa86510b0e1f0c5c4877106c60d945b6880b16211dc616b85f50ca2161c3b887f9110e22246de89908ff319946ef8dc68ee3122c16b85f50ca2161c2d085dd0ee2221c44489910ff601a23e1c48b05ae17d43288587101a1fe43e182ff14092036332835d06be0d645b48b0d1017031c6e4868d110e222403447f98b4219a4499880d1016376c41280688f8718042d685f50ff21f0c14748258bba1fee06483828f8700cc2d687fb104a01a412887c290c706d41c147fb8b5a093c1c1814104611fe63fd87f9122201a46de87c3811208c216bc78d0b060b5a3c6c5f50c9e04bc32842d78916168416b85dd140a19941278dc685af28143328a070d1a1e3416b89848f1b17d432886530baa04b41c189848917199c33285f51b8a28146e8865309161e34263812d0f8637644f989e513ae141c2798b2b164e14c423185008f8717d432986510b0e19942d085dd140e1a346f189848f1b17d46e886510b0e194c6e28a050cca16843b885dd0f1a37243468de3104637323c6c2551ba91dc62fa86510afe161c33285d51b8e377406483810ee2281a245cdd11b8a28143328dd7140e0d3c0cf85f50ca215fc2c3865305f216846f185dd07020c942458771864a199c32c866912962804432886713e616e4318806908ca119c4df89a70a160f8c2db84f50d021f1c3dc878d042623da245c4bb0cce196433484c71296280443189f313ca275c2dc86310a0e11b430b84f30d0235043b887c304b204cc6b087c50ea6122a6f1c60106d2377c6f0c1230549377e12a8ddd90ca219c0344ddb901a202c6de4dd98cca281a6ebcdc5140a37563328dc69ba71bdc3544dd19b8a373e5028665058a371e6e38a069b9b3724034868d10491ab626280530d5a1d926e5c25100d13726445888d00d1371e34689849b8b17f42d085f50b06176411285609b871994334834c9b830304034417981de05e26dfc12f00d11dc6319850708e2135c3b8877b0e461f3417285950d0126e628589b89b7b095412980689b770b946dc84dc85e7368c27585b108fa11ec10c8215004909be18582f284db09bc13683ea9b731c9439487729b6f19942e586849b6b031c0db475b8f5e1d6a6d9c77b0e8d36c606580689b5f1ca43924dad8f361e226bac59d1aea1c826d5c3bb0ae136a669d87b49a93198419481331b4e0b8c2cd8d489b4f0ca468d4da5817e02726d1c5a70c0613aa6d0c3af0ad5367e10582d88f1f118c226478d8ed61e3c3c64d158cd2344c17a8d1504da09bc6c446df8f621b7a6cec6f31b371ab40294d138cd216bc10d821d1a2536663d487148e331ddc38c4d978f2616726c3c5c70d051ede334860704da09bc6c384ec8d3f1a7c3db4d95811a08c23b4c7c50ed1364e187866909fe19e26c8c66904ce0d1c1784d8f8b9216c21f6c3f107da00926b7c5470a9607923c6c4d50bda1672203c4071ade1cf42f686a58d4a1e342ce46a18d421dc26c6c08d0465362e3dc876a9b130fd46c3c3f300490fae1f583e7004934e669c876a9aff35fc3e44d858a92152c0124d8388ea1484276473f8f361cfa6c0c46f09e21352383c10305491a8e35187069aff1ebc3c34d7d842608f268fcd1f0b3935ee18c8d448ebb1e243cd875c9af31a046b3823c9aef16743b78d758f361e4a6b9c4750a4235c608184b89adf135420387690f8a1cf26b6c7690f8a1ed26b5c79b0e0535a632e8213066a09043408d678e061e6c3e54d6581aa03b238bc2b500a61c5c356c7990d59358e1c483be852b00d40fe81bb03a90a2e14585fb0529358608880d101c6069c3658d5f8f661bba09fc47509cd04f609f80010279357605781a285df09841774d5b84be0a926acc49f0c1115be019812700d10ef62a3856f0b610e3e023838f07ca0ef2687c045042a0792221c44307860f0421e83890829110e2218d0e9aaf19a410b85b09aab011410080689aa707dc1ab82b29aa30fa42d84d4f8f661c22255c4ab0c11353602380689a9705040a382928def1ecc37b45e58cb6178c26c82e30ed2179435287b50ce5178e32d871b0e461a9435087b50ee2135c26c85e30b1e19ca0bdc333012205ea6a4c5f109b5351e10b82f49a8b198c313867685ab0b5416b80689a87185c32e863308da35066a086730f6a1a9438d879d05c216642f94d418b1a16442f982e11a7f1e843d7871e9a7b018c2654d2388ea199c69184ed07e60efa69dc7c50e3534e634f87c69a2334442764d37863208c269ac76908de0e5c3528753091134ce167828e9a6304cc1744d2f836634b60e780689a57199c23a851d07de1392694c66708ea14741f784ec9a4f1f1c38ec7b90e39349612c82e085e7085c1794d2387de11d42764d218b3a1f1c68fc7b90f1d347632f846f09e6135268dc65f02660b9268cc7c50f85345e35087cc9a2b13ac30382f49a2713ac688c47b08fa0092687c38f0789) (q (ReplayFast.packedGroup 6 0x2dfc593836710520e5c1628958905304643338665056a274c4da89df0ec6142c3d486c50de214dc0af81aa8e2b14c438a48258d6a353c1254715903a2fa215ac3d10989092644386a8821b1bc40d641078baa15fc2c3854d0cce18dc3268107014a031406480c108ca119c12483a70a02043436283ab104a2dfc5cc8a8b164e07dc0b6811703560ad4378410d894e043425283ab17c904361d5803f104a2f5456b8b7f173200bc1e3810d0e1707dc38b46c598060eae475897a8493029402b86670cca14c41e1881d149a20a45ce8b8317d22cac547802900da07dc01f811707562b6c0b48249046e1c2c5b142498492024c38787770d891c2e01f81e500461c5c1d083c717b10eae1d58239046e2f0c1508b62875707dc05282490e160ad63d487150569041e32685d50afe161c30a85b30cce0eac280854d074e18dc46b8069020e131c096812312ba24044bdc66712d7274c27b89a292bb23ac480cbd515ae2dfc5cc8b27016a240401d882503ee00bc0f280230e2e0f041e38be49203180415348eb89ea13cc4cf48d78c02235a1d5c60108c60eac46bc043008a0a9a3e8c0cf01e50eae33386650c6e01a408384c7025a048c0948531078620745ce8b8316562b6c5598be911ae20a43e8838107060c941d548d793ea26ec1d789e087570be4015803b016a07dc40e86650cb219a446383ab136e27041d68716875700ac1f183ab139e251c4f384f308de18c42f28d4102c209646b043ab80760eac38b48c7938e27b41d78a0c903b199440e88bd917a271c28289ec917b141c28589b6903b199c332880d93f61ff64dd851113c11f9e3338665131a25fc28389788fa3199c5ce8b8316562b6c5598be903ee02d401d802b0d26300c20787d117b11a4e4bf84f312dd15b63b8857f0b0e0b5c33386650b4217d42b685dd0ffa194c43d86930fce22f403484c7025a2074231880c917b0324233881c901b14c41e18829101a265240ec54d0cce0e9c280881d104a223e4fc89ab09e227723f3c5f50ca61f9c3328669117a01a4232888f069922f626388bc911f140c30085ff12d6040c25c82a712ba0efa40ec66710391a4e1a785f50ca621ec2a688fb0d2603040348107098e04b4094888f117b199c3328a1313f2141c4f5488f8cce223c2318441074e14045598bd91806121c4ee488f8182199c332809f014211a4298806b00ea057c1fb8b8316562acc52680b50056217604081a30e1b357c35a46938bea194c3f386650cce21ec386834f0a9a18dc349888f117a01a405280c50192119423388c7046e2e0c29884a5074e2172463c03d0cce199431b8a5d14d22a3c510811703da14c401484a5074e29ec3e88a76917b180445e488f8bea194c3868601111e25ac2328069117b048c153488f8cce131c03480c508ce0e9c28088bd046e2dfc5b9888f146522f65108a8b14ee223e20189aa90bb00f45b48b0916e62ddc0f68117005e1f461e387168e1b199c33285ff0b56168415081e50682008c3e88537077e1c3425c896a8fa3119403484c70a6a0f04229470d8cce19942ff8537077e2a3c56d8aff09722fa40b788c711ae0ebc45e4693969a2d2453181f70c6e02ac34987d10f321c3412547e78bea194c42e8b6f111e0e0409680c900d201040228a7116a608dc3f3488f8bea194c42e8b8b16de0d8c4c5485d8c020c9442e888f1bc201a2447c32501920e0444747fd8ffa0b14447c6650cd2223c4ab88df065e24d2447c88f066a0cac475488f92020c9c4cc485d864a1804429c043008a0aaa3fec2c50ee219342d0856d0bba15fc2c382d70a9a16b4164898b0ffa0314118897b045d1ff6326853f0cce199432c85ff0cd201a46a6804310ba2264407888f096a16e431888530a0e11c415f86810ffa1f2412c89818c3a1e863d787a10be525ee33386650bfe0a140ea8023002a01a4064846512f60efc14d84b512d614c4414481d903a26024f1c7a90ec527360d289bd8ec626e63d486f092f72dbc1b38b14905320a4595496b8cce19944b589ff139a14144f8496b92d626e44f1496b8a0e14444de482986ce2e0a406c6670cca26644c0896b12f6142c406456d8ee20b5c2fa856d0ca60b2441449918c6216e425a89910965279631885b9089e11344c8c50307521a046bf856a905317d432982c50b0e15fc2fa865313220afc2ea85770a7e19642ff85ab0b4219a412880691a9a010c020880f111e1f9c41487fd096a11342dc8631065e084c17d825910a620fc1708da11b5a1c824c8c665113225d61648dca8adb19942b68a128ebb18d424d875d0ad5257601181e491131d2c443c7b30d6920965cc8365164d20764ba895d072e13c45ea480d875e2fa22b6c6670ada27e23c4c0bf00d115b63b8864d0afe161c2bb82d70a7e1964300866912a2282c2dc8631101a131c09189eb0a0e093c4c5832b0d021f2c3cd87890ada075c153480d90f6372a405c4c71b7a132c1a687fb82060a9a3f7c12d0f1b031c034477185ae16842fa85d90bae19443c6820b01961dc443b887b00d11dc62fa86510cca1dc416287ed903e1a3443e47718c2a16cc06585f50ca2082c3c6853f00d21fb416287708fdb19943f0c68d11011dc62d085fd1aaa15cc105806909a7209c245c665105a18c42dc8667103a19a440286590fc20cd410982bf0fde0bfc12c82e10e42) (ReplayFast.packedGroup 6 0x18542c3853f0916117402883650bfe06ac0af86670cca131405f8069098e1f9c29a8bf4898b29fc0b18af483570d94456811706ca161c33281ab0d8a26320d5c57f0aee199432c85ab0b4219a453f80a903561bb43d886bd0072131404b46c58cd202fc03484c70fce24c45fa819311ca0cd45de45ff85ae14fc3b8856d0c2a041c2d085dd07560074245845d00a2045c1b284bb0afe161c2bb86670cca16ac05b85ff017e01a426387e712f225944c6897f130e11c42dc875d07520f24224845f0a6a1d3c0af87990de606aa2ffc2d70a7e1dc42b68615020e16842ee83ab003a122c22e805106ca15fc2bb86650cb216ac2ff445d8bea1dc42c385a1020e177416b856d075625d432943a188be11741ea83c9079e0fdc5f08bd107120e82355c0bf12b909d63d486ab00a501462bf85870aee1994334864d172602dc13a8069018602fc51b8a69007201b4362835517160d340af80950d7a1ec43768749034a014422f46c58cca19642d585a10bff19a447284c592ca26344c38931066a279213ac6670cca19642d585a10cd2131c094890104ea23944b2898d0fce261c4988335173a2e2c4f281930a6909d655086670cca196430086690bea1a341af835513da28344a989fb171211c431a84f3044a35041488b3304ea248a245c1070b42109612785dc8843014c6e981c680471dfc3d787ba803b007401140f7824201a200ec41f05ae1dc42b68107075616842ee857f0a9a199c33285ab0bea09546de82d50ca6131c1e18531103a1c545fa8427151e027c00e80750746105c28086c48047107c2fa87710b0e168408385dd05ae15b41d586b50afe10841df801d084a2c7c0118da515ea29fc0b1874c804715fc6b18bcd0bea161c35a8b1f0786123c1df8023003a199430086690c6e057c24581e516b600f4262865317de04641e884c30ebe1ec4369829b01ee2b3a262c64d1015122e0af8b1f091e18dc5de8355091629fc05484c517de1294254819c898b04641e881ab137a130a212c41f0ee215fc16b856d020e0eac21083bf003a16842ee8425091702fc04f44258ee2161c2b681070b42177416b83ab0842107c2bf83c3077e007421284c50e9a0b5c29f87710ada041c2d085dd075610842c3841f0afe0f0c1df801d084a131405b848f0aee199c33286690c6e1d8c25284af0bfe1a3443f895313f61e345698af9021604d40d2848b01e51e3605b83d502321e322ffc6650cb217fc334898d130e24c44c88789866a23923b1c5f50b0e1ad408181968e9b1994456853b8d1a234a262c4c50856059c52c44c5898a2a3c52c84af02c22952262c16902c62ae42578afe884b107c2fa86b5098a10940af8da50a751ad63f787850ca514ee5958ae114ba12bc0b78abc898b17fc2fa8503085614ec32984b30f0a0484262453b8fde131c262c78914b910962fa84250ca61fbc2528b2a884b123c31b864d0f0a2c8c59583d5095e2af401d810f09861d7c3d886d301e6034c570442185ae1dc42b68107075616842ee85b30b0e14fc4028421084a1312269c7b10da513162fa8653098a108c213841f0cce199426980bf0a622a3a269c5f512ba194a262c7850c6e2fbc58f895d02320f2c20f854d0cce199405280c3017e291453f802900da10b45fa853b02be069437786f10f661ea435a8763010213141fb8397074e2f32212c7710b0e168408385dd05ae15b41d585f50a7e16cc40284210ca61e142ff8637091e12d40908069014a030c05f842517de2c7c1e5811909861d8c3d486f1020e1dc42c385a10bba0b5c2b683ab0f0a2c7c0d681a506aa057c6e18bbc884b15341e48427150a2974510811909861d8c3d4874d08c20fdc1ff83a714ed10862bf85870cce199432c86690c9a1fbc40b84c700d2029406180bf09a6206c21384250842108c52e836512622404472897f1a3a084c6bb481b883e199c3328b1f148a29fc1b28117005201b4216869317ea2fcc29b850102be0fdc42e4817883e1994463868d12f20ebc4c3480585ae1dc42b68107075616842ee857f0b0e15dc29f86670cca201432687ef17222c6c1b28987131a25fc48085bb0c62142c1f18d1d0ad636b43b74805820e2f7416b87710ada0eac2d085dd0b0e15342ff85f50c6e194c5f083d50f0a2c6c05b8119100a123c25a84c302421d8c03487a901861d34520846107fe0fdc1d38bc8900b107c38a478d939a130a38ac6670cca1c523c2c12b0f190eae2d085dd0c2a16cc2bf85770a7e199432c85ff0b56010c0208047089a0eac17c88d70c9a0dcc25a8805104e16ec40b83af17ba2f8431a8da10f0a1f143be87b50aa619cc1ca84ef07fa120420a882e8f3f1ee43cf85f2902f215c346881a900b1994421868d102d134e5c9842714d10eae02280430c020a9c30a85b30afe14fc33286690c9a0b141d584d310261a3440244d385fa134a1d5c5ff0086011c25a85ab008216842268ba9175e29bc5d28ac7084e125441c410785ae15b43b883ab020d26e60d2848b93721b5a083c5f5020e194c30a85b30afe161c29f848a938300bc15ac485056a03944cac7610d971ecc365482791261a34413497b85fe350a245c66512ba21ac3f082c50915257616480689203277c414c68d12dd0eae2fa82d70ee215b408386530baa15343338637014a03242328467074e14041d58bfb17aa))) (q (ReplayFast.packedGroup 6 0x3c30c865b10461f7c40185b305fe017433987b50f8a1c6c1c78325066a122c415405d8b4e00c401b84ef0836205427b8818801f1f8c43b8301077a00342a3803700a200d400e805d09161a344488811064e2cdc5dc888b0aa2003a02ec8770d1a003401883bd10ee0eac2d3853d0a8e00dc028801d07f2052c6d1841b00ba16dc2d9883280bb0c94180865b07f60d2c02e43fb9122217c41a83df0be90fe643b83bd006e014443283250b660c0430c865b006600c40ab84ef0ce61ed43e2871b071e201a02fc3e31a39017602f805d036d0ef6006830b075716a401880350465003600683a18ada1fd21c7c2131a490ad664a8c4502de32b202ac57f05ad0036006805510ed003600e800d10fa017c02e8d870916062c0db423d844216c2006c03700a200344324061804e075c121823c80ab1a3440f40278afe17142ec400d90ee0034262802700aa10dc3ef8335100501562d9853f0c32196c01880370d1a1f7c40185c105fe084c12c82e10e361c843e2879b0efa1ed43c984a10aad009e00e8877001a1314013848b10561fa44088301064e0182013c877001a13142d9853f0c32196c02e80270012015431b8325056a1f4c3ef882b10060d2c17f821304b2026c17083ab0e361f143be87110aae155413f828307a6044c0fd8716856b0c9400e8877001a131418080611b0e0c042d9853f0c32196c15a85770aaa0e3c3be42b5856a171c02e8033006211742eb82210cb101862d9853f0c32196c3f4881104260964170871b0f8a1df438887b50aae0a0c33984871095003643b85b30a7e186432d8031006e0074006848b00c220ac3ef85c104de200c17f821304b20cd4170871b0e421f143cd87b50f2619cc2ce84ef07b6106c40a83fb07f23042030c48b00c209bc2d683010cb61a3422e8243091600dc3f48811064e0ef411083a119e916b62bf868d112115963cd874480c30c04245826f0d1a1fa44088061064e11742bb800e886f0cbc19587dc80c30c042d9853f0cb600dc3f48811064e0184007822107431544679400d801a15fc434800d0aee0c9443b85b30a7e186432d8031006e0e843ef85bd098a200c17f821304b2159417043a190ee131418083250b66186432d80330062055c27786730f6a0e3e3e2871b071e0964403438f900e1f8c10982e0856b00cc0188154801f16cc29f86190cb600c401b88110bea1fa4109825905c20f6c38d87c50efa1ed42a9867309de0fe420d8834801b21dc00e800d103e0ad42a8845d04860c9432d805d060213141c7800e856b207c22e8243064a196c02e8301098a0ad41c7c2210d1a0ef46c385c70bae16c421c886908d215c416b83a1071d0ef640888910fd2084c12c82e10b8a15c416b83bd0e42175c21b81d70f36210438185c304790ad601b8cd506ca33b414c82d710d1003619288770b6614fc30c865b006200dc00684c5056a200c3ef82ff0426096417085bd0acb1c6c39087c50f361df43da87930aa61286339859d09de0fe41ed841b10290ad622e832510ee16cc29f865b00ba00cc018801d0602003c110868d0d56018601880370bea0f6c2d885c90ba6210420b8600801f017c0198027006e18dc66b8cfd18fa0d940888cf105360a5c65180cf056a340432586090fda361c24f84ca801b1544262881f00c20154006856503ca21dc0078037003a0c042ff8ce10b5a15a4327865119ee0a5c1e084a10c1117fe22e832500ba00cc01882210bfe1aae6c385c70bae19662d8843908d210340ab45ff860216cc29f865b006200dc2ff85a30b92174c20b868d0bea2104300c3dd106917fe18085b30a7e196c2d883db0d1a17d640887e90426096417085bd1ae916b62fc8565006201540078035006e08cc66a8ce10b4a0d942b485d719da33dc325829b07820efc21e84b28adb18942b645ab849e16aa262c031006a13122d5c317046916866b587208ae734fc2f9456d806600d412f82bf0521157e0f48b648493092402944c5842e0c2c11943ab875600c401a8c09015e31021d5c031006a0eaa245c5c70d09117601880350bb2169411743ab8152029c60743a19b0e36dc25282990cad0b5e2e2857284e714b46c341ab858a1942028c54500a1041e3c387af0e85014631185830abd007600e887700a20074346866510f9014600e8031006a1dc42d680510baa08ba04bc79b0f01014600e85a10bba093c40f401d8b42041c2ee824f020e17d43b885870b42177416b856d07561ad40288b1f003a18542a6809702be06ac13986531b96131c09486010bea0e84147822505210e8633386650cb219a44bc898d12fe24c448088e5121e18cc23884f3066a0bfc12c8d4084e7161c13941ab82be17d42c386b5163e06ac1a98273161906ae0af85f50b0e1ad42bf81ab04e719344ae80a5018602fc1d08a2b14ba1d2403680390f621af404a41ab8bea1ad43298b0d1b960d64588868d0cce199432c8669098e04a44f68a0d12a627ec54b89010c6a11c42798d4104e60c74491409780a200742fa87710b0e168408385dd05ae15b41d586b50cca19a40d5868d012e0d3458a40978bea161c35a8b1f0cca19a41a98b0d0c9a2c8c1ea86ab14ba02b422f87490f621af44a9803906520c9c04b41ab8bea16842ee86b50cca370c58a898d0cd224c419b88ac80a3007416b87710ada041c1d585a10bba) (q (ReplayFast.packedGroup 6 0x1f7612f87dc86070c0c1784a6f8c5219da534c3250d09298e3108652862b18a418a867694bb09a40f24a598666084c3c04a55857e194a526c33304261dcc6d78780948b16443394a4184be0afc1464a378c561822041c0af010528ce09982e693cf0d2413389e70d0928ae1628652944311bc26b4a01872e155a184c1d305250bbe18482ee93ff0f8c2e1843487db0fb42d846a381220f74120859d8d4616723f3c62b0fcd209e2e6882693e3165c26a49e78b4a0bda4f2c0750049270604681d3046926f62db8672893b12f424e49918b6e1f7a4bac1d30ac1240604885c3047d235e6ce81a2918f019c266488b8c4a34ca43ec3e30122170c21848698bc60b8a432c12d099921762cd84dc8f270c2c3c9484b8d961a9a420c1d30ac520e603184cc906b11b4244483387d213ec275482f80fa102203bc07701450bbe10b82ee904f0eec2244823871a0e7a40ec08d0831206e30f87a090330e5c2da876f012e154a40bc5770c9d20561cb8489080a1cfc3ab460f8c1e11c425e870e80a70e64398805290171f1c6c587ae900f197419b82590d021e7c3e3470f872e1c3a402c12f0999200e18482f48feb1f7c26c4725866e1c943ae47ed999615a466d47a78b6a1e9a387c4f10e1e15aa3f3c1d305191f8e3e38d8b0ad51f7e6b686728fbb1894147469d81ea134c34e47d38aa61f4624487c58eb21e0a27cc4f90ce91ee606080a08f6713fc33c47b189fe19d23d7c47109ea0f7c26a47ad88de1ea61f184d48e1f12243aa876c84971aa4387824a8f4f0e5c2a947a58b6619ca3d1c21305d11e762e786828f3702fc050444b8b46112a3ccc389078115ae1ef856a880f197c20342f38cce0bca3cbc6611b751e5632e8d788f2719a46a347918cb6350203cc04100f11e363338d108f1718d46d047878b8235a2221c04708851e160238d228f03198469846018cba18021c7c661071d1dee01d87d084e71994139474f84161e122b5c65f1b010b9633082e48aa714fc2a940e38056038a1cdc5410ad5072601681c8839700b40e541c7805a071a1ccc02f073101fe017839a805300a403f408180520202041c029010503d601d80f481e700ec07940f1807603c2073c02b01cd024e01c8092812b00e404a41db807a076a0eec03d03b9076601e81d883bf00f40ef40e5805603921d9c03f07650ed601f83b4876300fc1d843b7807e0eda395c7c50e550e1e3e283868d371e6434d472f8f321cba37cc7990df11ae63cc86b88d871e6436147378f321d3a39ac7990e6d1a663d486988daf1ea436b47298f521cd2375c7290dd51d663bd87588e831dec3a046e98ef61ba23bfc79b1b2d1de63d787ac8e271ebc38947558f5e1d52393c7270ef11cc639387308ecf1c9c3b347518e4e1d4239dc7270e751dde3bb878a8e1f1ddc38746ff8eee1bfa37dc7770df51a5e3d986968e5b1ecc39646e18f661b8234ac7b10d291dd63d887748be71e9c2f947718f4a17ca3b5c7a30be51cae3ce85f28b3b1e5c2ce46b18f2a1672357c7910b390e1e395838680a71ac402946a98d5e014a353c6a900a51a763538052800f1a74003469b8d36001a34cc699000d1a5e34b80068ec70e5c2da861b081201f411981c10aad1c9639287290f9e1a023aec50f066e04cc17185f10cba0b942cd85eb0b2a1a043a6c7c70f721dac26e42e18cc20b82174c66105d10b8e33082e285cf198417346738cb619ca340c65d0d01136632f84d889bb197c26e44d58cbe135226bc65f09ad136e32f84da8aab14fc2aa45578a7e155a245c66509150b5e2a382d68943118c250401d8cc60072137c66904dd1d1e3328d868e8b00cc6b24743808e358a38dc6671b0504fe333813e85df19a417741e5808a07921e0c04707810f1602383c4877f011c1df43c3808e0f0a343c6650d0d1a1633286848d07199434146898cca1a22274c66709d1139e33384e685ef19a417b44ed8cce13b2272c66709c913ae33384ea837f152c0df43938a920e4a04fc041013d028e02080a28aeb151c2ba410580860412050c0410141026e020809a813b010404e40ed806603b22b0c5450ac115c62a3857083ab00d40ea439f806e0e7a1d2c03707490e8e01b83a2874f00dc1d342f18cd20bc217ac66905e9158e2a285628cf7198c33d46798cc619e233bc6630ced19d633186748877010421d464b8cb6192a00ac03500291c5e3338da28e2b01146b747038266178c68d46958d2a001a03cc09b00ee01e42d84391878215241c88608843b182406e86d2843716a410e821b0c1211de23b847900491b4e2d486d28de704544e046d38b4e01ec6c246c58546064415346bd99fe15a467146ab8cba16fc21886811a2e1d1a21dc0c108761aaa35ac5f70c9d1aae03c809c8cb327e428788d08c97197c32e89fe8adb17242a3857f1b5512de2b68047096d18062de86310d0117fe12883aa88bb0b2422e45f5938a14444f545ad8bf2194a2b6c4b709660e441df44c58246048432944a18b920f94227445d858e01a221bc587058e194200ac05b002a07521fdcc49193205bc65843f9996a32740b78c4c877b172423185dc8757172423285dc87430b2407c82a4801b01740064283849e08d202ec031006a16aa02ac6150b6614fc32d877d0e221ed42ab8283090e19ca007c54700a900361d083bd001a21dc01b8051003a) (ReplayFast.packedGroup 6 0x1ee2049c1630125381e2d2822c9c0b08346d84e0384c60092700c0cb08d137fe22080c108d11f0e2e483e50b611cbe08f87c287331cbc1cc4b6989fe2da26fec0bf00f120d627b88349bf70f742024df9840e0dd411a49b7917614b44db4df78afe195a6fac26706760c0a06dc11f01b6041423e84e481b7047c06d84ea9be711d428f84e49be3149c34346bf819e1afa5adc10916b537be6cd8765098527462a889d08477019c265408180da02020efc23b03bd02060538080834b069404046d78dae03c204ac073012933ce0c78cf283bf15a40ef4ded825a1294265400b825a002a6f5c0f51bd32e0c1da472f8e5e13026f3c12f0995002e009800b0f8528de12f8a3687130e241cf4de5825a132a3a8c0b307fe020235dc06f0101118635d875108c126e60858161137203ca6a7c20f00d12d3622080a08d7f04245a68d4e8857029c1ff842b0d7d378e2c185d897532ea40824de1870a12641d84ddf81aa06340824ddb852e18226ecc2091a992dbe01f8b6e9baf002c00980689bab002400880689ba72ea46d24dd1819211a21d2c38b0749014e01f838500a52d4e0888b529b9f048c25384ca812b109c04a4b1182de2c421d9c3850ad20eca6e6c5cf0d11371e17d8327071d3716294879c9b770c7c5b4496b871a0e92447cdbb12d6223a6ddc8eb111d36de24a80f29b57034413d80e29b4b048c25381049b471bfc0ee49958216034c0b089b901e112b607289950981036e25680db0209072e0f481b90395368610782070ac1367608480cf02e22d426cbc1e50036027a049c0730125189e314862703a92aa62fb83230ced2a6e54d85691551361e24a8adc9b0316a46c04d5f857e3352598c043008a2caa54fcd5f16622e1c13e8a9e9b0702a453e4d8184662c9c1184d7f952a04545904d798212353e06780f0968b1814155885301fa1b4a0c0c605030e06041554b2f9a9e2f6c1e78bf68abf2cbc2af8b4495c309f45704d75823204445564d6f815e35b60378028964f15142a58b269ad304a42664d65817202ac53e4d6384fa24626afcd5f154609dc54c4d5f84f209ec59a4b2f83ea07bc5974d4f87ae0f4c5e54421837210825c2c0af016e290a5b2c28919a900e601e803914c107e60fc8b8503d62d920fcc1f903de2d1a6a3caa9092a2a4a386c0af00de1c32488c0d10de524362688ad492172434488839712153506057806f02c21c3601481a58e1a069269fc3fd0902267a699c5450a8e34c6107858899ab15142a58cd49a4b10fc1df4d238aa22c5a68bc10b01e5344601f803b1595340630185470a9212d4259843d077d33f62438918973f2e7c31f864117292e7e5cf864317fd33de2a2854b041207523e9c5b5072e1f4a67acb17090a2c82679c441013933c612885dc8eef15142a483a28d531ddc3544ced8a8e152425283c099c703142ee4cd78c0a151c2a58cd699c303142344cdb8c0a151c2a58067025e335e0f282a699ab081c0ea47fd8cfa22f43fe4ccb96162c0c13d8a94996b32d45858363160d32d61b2836716cd32c60ff81e4994717dc33a4c9d8ee636bc1714c99875e2faa4bac5cf0a5e1a223a2c62b12e91cbe39787648ac704743a2439d873a158a63ec0c901960dfa626c0c30196105a3dbc6070f6d31261cb8be498830fa42724a8f8c422a3a4c8c5c50afe175a3d7c7af09ea2642608cdbd0bbd303e2a0878a9813188433b433f867e1a123dbc4ed07ea1eda258c3bb0961043613a810c98070fa438d4bfb8c56074c188828c8e13079415142478162091c01488870e112fd620284550bad2fce2be85c50bad2fbe31f848897d3025c3b74be58aa610145f0c7410f052f760998aa097b319945eac25f0c112f460968bcd819206da5e4c2bf1ab52ef609484ca894711d4419429f977a048c08284a3053e2eda5e1c587001a01a25dec0d901b62ede323860883b308ec0ec4baf84f6071a5d4c0db01b21822363c73b0d8d2e960c0809a973b038c15987190d9d2dce1e3838501ca2dcc1cc41db8ad2076a5ccc4d301e22e4e0af809a972316bc20c4b8b86be06b25c4c62b0ac52e0e39d86dc88a3037c13d848505222462225c44b08a12dfe2e5868896ef0e6439886ba96e71cc43684b6f879a09d25b6c5af04592da6314867a96c70454067849501e902ee05d8b5d80ea027a5adc0cf01c9156e2ad81d496a703440724b518ef62d3636a86cb01c91b8e26886e296931bec3674b378372077235fc06d0d7d2cce345898a95a7038c56980f280c7018c23446bf812a2ccc35f46e381a604ec07986d70dc52cce44380808dbf01bc014813b0dbe1aca04ec07501760272595c605054d2c9e10281d49647031c5844037806e01a258fc9d909e627d258dc29905ad2c56093828705b12c460398094961b07ac0ef4b09825606da57fcbdf16ba15a45ff47278e4e1b7257cc0dd00492bd6109823e95c306e40e34adb956a09f45a24ad7842e2a3c2fd82f483c717340f1857495a71b2c36a4acf86722b1e2e08680860f0c1c1784abd8c2e26f2178c26706760bc255cc26706920bc2559c5b514012a8612c82fb05c52a5e1ef8408951f0c3433b4869826621a23eec2bf0fb921a617e832910d12a2e1098d1a902f12ec40b4a558c4a2952542c3190ced1e562e0879494ff17341dd857094f7166c1744a778bd61a02538c2ff071d)))) (q (q (ReplayFast.packedGroup 6 0x2da44f584bd0c5e142447d82130dd6118c2eb8577103a13bc510876d0ee61de46d7864506b2369a375c3290dd53a2e7458e8f8d22279c74489509d1b3a244fc4e8b89160c946e286910dd63a2627f8e1a8dd727e44e288fb08de04cc10986ea9cbf397c55088d89d0f01dc6a84e858a3e1a0a741c34b0d093a0638e866105f60964194879f8b321e7a5eec32917b938ee17c830115722412452c89b1b8e227a250c9b709f622942918e3b0941316e048851318b539fe1a482ee936f149c70948a588c62292297c52f117614a4462452f82be14bc4db4e3588c60f9420b46eb9c6a14346bb8e370ee60d6c375817a9aef0f8c09983290a1a1e5a40ec46307ca2072357c34b0d1116f64d589eb140a0f7c73d88d1026638c43b780970e7e1d8c10888fb0b6a14fc32f8e311aee1dbc2de85c3012e282c35789c49cfb16dc4d34e7b869614b43444e51826638c215ec12d036d03ae12f80eb057a0a3a357ce7314fd11e61ef84f108de14fc2da839708f21aba724c46f1c910a2e11a814f05151c3e237870e971324e42788948934b0fa420c44798eaa1222184c10108f203720e9c1d31712394418448038242367a132c4f709e62692130c5a70c11086e31282610436200a131c26304c939e630b865b1cef11b472345998b3217bc17046b38d2a1aca73ac4f3144138a62798e28834b05840d2480384c2200a739c5770f4d39c61e88dee9cc30e5c7304e6f87ba1dfa736c5c30efd352669d876905fa13cc6a44e6b808a011c2ba4e698b5e08ba733c50d0f5938fe2378e3e91130cb4480445b9112116a0d2c06f015e06923a4c51b0eea1d22732c1331c69391e2a08e469cc71f142ab4e61891a2a5c06f807d02a929063128a409cbf0c9c10982e49cbb36b456b4be197c22a5a72dc4890eb21dc272ccdb905c9368623a8608952f13c454b47e7863a18ac0e983090fce368411a80890add395e13580249cab136c729c59b05c910761d1841c9ca30e5406f848c9c9f037c0ae4e4d85ce38c2725c5970f4139267218e309c8f18d43d041bf84c606fa722c2110efd390e330876d0ee61e846d7859905d138c62788e309c830e7446f4e3f87c6136a6bbc4f107be35da0dfc215037d38f62d782329c77022c043809a867f11bc09984f107be0cfc68d48df9082208c51b449d8c5e1272452c3e50831227646f88a5064e227246fc329065a237a184c62b061138e62788e2e9aef35dc7184e37920238d46c587009c6b11bc28683e309b938be30d83971c5e38c62378e309c67025c39f87629c630f7c26d4e2f97d2155a1c5c38b073d38b609480ec9c57168c2764e2988de136a0cec04300820672713c0d5020938960e085549b13090c2ef45558b6618542aa42658c0e09946c484ec9c47388c27384e908fa0fd40124e2388f60fcc2724e1d87d23866046841a837f07340df4e0d84c21e4a6fcc3f307ea0094074815896db2db4275406180c2003a3fac3df09ea1fd25cec65d0b82084c19a877f0e421dbc17485f109b51a8e2e186a2880f0f7c203439987a20e62029c3c700a519a60898b9c843719a410d4391808e0e421cec31d073920d630b88349373034c4dc41df83de077a392c50f0e491c3e30d870e9ac300ac6b0472f80861cba6dbc20b1bf136ae0898daa812b02b404a43b387a60eca51bc545146d365e0878db695c307a45704d41821635025d7c0bf1b2d076e0f781da966707cc5d745438d1e2cca1c3c543070d377e2208e0c8abb08242ae4b6986422da22adc2090ab5336e08e8dde981f048c66d4ad78b76303a186c30d15ad1dee084877a9c070d2c4ba48418c562102434c2651c050cfe39186a109b509b61368869128a0c2c4eb85b50b66267c3d989dc84db21a44a2830b042e19a442388450a8a0cfc4ef85c70b6235144ee85b7133e09b43c9433f9c32276c19f868f12dd38664348945067e25bc4238845151e27742d98e1d13ad21a619f896f108e2114434832313ba16cc4eb8e191c3b36347084e1990d20c8c4ee833f0f171e2c4b744ad822a12b2434c8691c3a277c70d89dd0b66275c19f896f108e21143c58d8d8b8e160c3118a6f9bc61944128845c90d329bc48b82591b1a140c19f896f09de38644ee85b7133e13ec4e9886911861a34710c9df1c3f0d2c2454e1989fe38644cf487d8a1a21f270ec33f1c3a25ba6c6c33f12de36343a389df1c3b1a344ee8e1b864619e26c6ce1b067e25bc27f89dd0d1a1d1c4ef439d8c56074c6c6839d04320854012826501d20a4a70dc99f0b6e27741918e198b6a35144eb4e1387d213ec2744a6f9c26277418fc31f14dd384e19f896f0b66275c3a285830f152706348896e8f171a444ed433f9c26277c2e3878b067e25123c5c78b0e4238644eb8e1b13ba093c70989df0b8e16dc4cf85911382387453482e08f17386c4ee8e1913ae093c70989df0b8e17642be89d90b6e267c1de89b50aee177422a858d0b1615946d6878b139e1d1c28f82730a06274c461887d11e5384e70d89dd1c32275c3458e1313b5387612c8bfb122d270617c82ff1382245a70dce191af6275a70cc5b50b66267c4ee8e1786321eca173cdb905cd38560dd81e497f7097c15c8bfa9c27160c31181aa9c231a344ef4dbf841636fa707c43d078538360c787b89c1707bc2a881b90391158631185608abb15740ea4e098882) (q (ReplayFast.packedGroup 6 0x1f1441a44e993da234c47e89c70a720f7462d859d10c602821c0c3e909f6207429c84e8806f1a2c308838108ea084c3458881055e2634333865b0c220ae41898a37140e14fc2d98879049e0e0c0d981b5006e26b41cb8d29138e0f740e7877d0e7a20bc71d41cf8b860f74352403789f62db470e81cf006d21e623a84f71c4d14f619282af0c2218dc37589b706861e042e38e85099225e423684bd0c5e14f443c890e8a7b22b447289650122199c32d82ff04b229c43c8871f09ee1e844ac853d1d0e2a0243cc8ad11ca259404882131042207c333865b10f226f44ac85b707ba167472085dd130a0e9c3dc839718a9167604885c304861e6c4808a810b3926f633384fb17f23a1c62c4879915a23944b280910cce13dc3388c5312b1206634582af10f23a6c345866f055e21e42458e99103227b431784bd08da18dc26488d30cb6184447e8333177e3a3449182590ae629c240cc61111a623f41998e8d0703248c17f8a711b5e1f0425189ad09ee26f2161c2c303660e02337c68b055e39fc3378781131a0cec4a9478186860d24498466f864a1a2c157861105b61e044c689fb068223f4469821302663a5c17f866f1246093c5fd8a070a7e2ebc2e483bd0bb226b42bb88191c612ebe4fd865b1d16271c5d78e6d0edd3a5e09984f31a361c8c6d786a10f823a5a3c0c3250cb60abc3088343069623944bf88ad042611bc27981330e8e140c73a876f0eda1dcc3aa8daf05ca1e0453882f90cde17bc12b890f03a6261473689650a5225e425e860f091225641ca808d1c6939b61f18e6c9cff39fc157868b10f23a6e245878712a539fe157868b10f239fc74cc1af1d2b0c5c127837e9cff1a2c74c8e95066639fa74cc48b11a53a563458e7f055e21e43088e9514e20bfc3918daf0d421f0424589fb09e604cc74bc6730b1e38a274ac48b12463a361278e5e9cff122c47e4e5f85720c4c1bd48798916263222bc21311a2284c43c887508ea115a3c3c2670605115e6948833138a2f544d5809112020f743c386ab03d6115c22c824a9caf14fc23a88331a5226ac4e285b507ba347a722c5a50461310627d8c409c77155c0e082829c4f20cc4d64df386260ae41be4805900a12ca5d5c61108da12f43178bab0f4133e627d8e1c975f017c73a893f026622ea545c1330bc61c9a519cd3b1465237e0ff8bae8f570d0c245472786662a2a157c2af0943099c3c942af89421a441578950894318dc39384c90942184434787ab1d0227b4491846d097a18bc47e825905f619846e3871f0f420c8c5d542af91120aba3d5c727055e1bac4db88890d22128430889eb11a211b425e87aa8e4f0abc393888986461d8a134c2691cad128618f8e81063e389c15786670942237c18e8e7f0dd626dc67c8df31c761a441ae8a0512a223444e2853f0b6a198410983dd0b8616744444cf98c6e13242508691135628144f583a7072e12f467c4e3b92720bf44d54e27855e33bc3934df391ba0bf447d4cef89fa36ea393cb891d011466393851897eb0fbc29284e8827f148409f4bd59426234428b89c49713147c3a348a589fa19ec2fc85fb11492c6e6b5888893eb37cc2d18e84914b13f417a85af09d522763148bd48ec713f433c4695823a389a157c2af0d2a0c34740469593ce0abe34782ae867f1cfc04b853f0b6a39143b1425d872e247212dc25d04b61a5437a81c6855f0cfc1578953064627ec237865f094226b43088d45140e0e5c2da86770c52248c12c85bd0c73371c47e45bd8a7e1c8438f80970f4218e42a942af855e0c8c19f42af867e12843088d450b7a0abc5c489491272252c2f9c5b5072e0f7c2e387470a0615ac3b780970e7e2fd43d342af8c5219846a284a10c22171c3a3848b113a268c48d89f311ea0abc17d82590a7e371c3908daf012e1e9c2bb86390c7e15e42f989f508da15c458d89e1094a33ba44ec46f1a8a171c3a3848b1c3e19e4281832509de229409984d7113a1dbc17d80970e7e245448e87a707be0e5c2da8bf58aee2fd2452c8a5116a1c8c350856a913b397c6dc84d68b7b19dc19fc5bd1d020be419f45bd9d0216f419f8e8d1c76254219fc4a10d22387c4d589f912a223ec44e833f11a116f62e386650942237c44786110e8e140c34889ab13f22544502860f0b790cfe109833e9d27142c3d64d91861e36423cfc6610e3a1e7a748c5c111f5128674484a09a7334e43d444a189423a02747c32f11b93a2e7458e8f0a2e143c4dd4e8f93f614344e34e8d85fa0bec4904e8b91a6232428588ba9d030d3c2a18691142506ee0df81bb1c7937c6195832711f91abe29386ae9a27147c34349b78a461e72375c34b1be113e62968686894312842e386eb0d22199427c84fb10ee21ec4a88d130e2e3542250c6eb0d2213ec4db84a11c3623426d3c325091512866d386eb09f6171c74286910c223a2c23684bd0b8e3a1427d8e8b09421eac27cc4f90bf220ca3d5c62f0652198449088fb138a0abc12c8e810426371c2e180910e021eac38f82410c8a391c0eb857705ae282a745ce1b13d5369e37586910b8e2da443d887709f60fa41794c53863a2eb47438c528dd71a443758e891c3e2342375ce8f1d161a443088e8d08de1bac74481330652198449089eb11f6096417d8aa10c5e1424109871f1c961e5a375c6911d1a04cc74585c70c22) (ReplayFast.packedGroup 6 0xe5c22a8dfa8b7b16fc28886808b3b168c2ec421f843e16c22cbc53f072e396a2aec09113fd14f610984bc8a7334ec1c742cd80260b32274c24f1b2a0b2e2d282ca88f30c5c12782cb08f2176225fc23119c2109225ec2e11b5219ca24ec5c509d1126e440868b10f50b2e1278425062e023423382cb050634bc1c1428b85162db223cc24f09f602346ca8e1d050608542ae42cd80b203b2165c2cd059636f403484670bb9115e021804103290cee26684b4864313f41dc430789de04fa0d4c7bb0f6a1e843b489f0834f069c02581a8856303ec26642af8426073a11fc24f0779023e2bb84551b1100de11f808f0c5a00dc19082af056213fc19d830711ba0e0416088a28703143c3f18ace86770c1c49c42af8642023c31682af006e08fc4988d91115a23942878acf0f8e362c2b58d9312b10c8611f8037055e0c8418d8763006e08fc1578321060e2522190c97f12620c3c45242c386821c1a11fc611006e023c3168381047e0c8422b84ff09360cec24e853f09de11bc18d865d08f209643d0872b0e3e1df43a982c3049e23b452c88b506ff06bc1a0837e88f300dc1c0823f0c22023c316832108ae13fc24d833b093a245446c85b507be14fc32e86110b82084c23c86a50c7e1df43d3449d923a269c24e833511ed127612c8e4902660b04465449b806e0e0418a823e86770e0419d823e88af0e0401b823f07730c6c33c4381911200da19dcd7b006d0c8642c885b006e08fc18d808f0c5a197433186110cee19e418f8d450bee13bc27f891b13e6268c12c853f072e16d41908325068223d446485c104260cec23689e1049e0e043be8d191a761a940e7868105d20f6c4dd850302e205d42e485ff074e01e42d884531852085410c83b9020200921c0c5b514021e9c0e085771c0e176219dc5b5072e14fc12c862d0cba18443b5872b0b7a025c3a9838f140209f42464321863619e433b824f1d2a0dec0a48db7050634dc10a862685870e5c5f787a6847f00dc19182af12fe00dc15884ff12b2023c161832112f2141c11f4321855e243c12c8037056213fc4ac83df09de11bc047862d0cba184419089850a7e16d41cb876b0f42025c39f876d15661e9c20484050ad63a4c0e0857900fa11542818965130e38f441343219a8a00da161c31f006d0ac601b83230cf200da047c08f05620b061a08e9885630ac401b808f0636234c160833b12a623f4161876313f50b0e099831b0cf20c5427f8923135a09645268e3085830ac401b808f05820c1c4a942c18562234c01b808f0636351433c8a0709de13f427f89fb135a04cc2da8e2f0382093c74a814904690ac63d5808f855e263470f8037055e22b424583250f0223940478979056222244bf42b18c5e11b415786110a1205e412c890f16d20c844ac823f8c1e35144c241798266198452c8e430e3e392c26e408f855e122c4728781011e2e244bf408f864a0abc45681330426171c6e289651cca38dc3b782430aca177422a887c806f00dc1c08a13055e262c16088fb0b820d04468833b12a218b43088637011e24840bc84c913d611b425e8515100e14fc2a08bfd140a282c29c85c50afa2fcc21e857082f300dc157898b05820cec4a8808f124223ec1a088d1064a05e41c08a130c5a184431b8475047e0ac4156829b100a140c28e8acf138a1f2c3e480911ad61de44198457135612fc1ee86450d5615dc22a85de856334a447d8a1311a218b4157898b0c6e27145ea8091159e1f2c3e38d6b0e3a0e3c17c838308ae06cc0da84bf056202842668c50847f0cec4a888fb04260d04192853c811f00dc157898b05820cec4a888fb04260e04509834111a205e431686110c6e0ae41898597099227ac23684bd0a2a2b3c3e587c9012e1d6c24e849b011e0e0c0da823f0b920ef44d58bfb0bb239cc502423f93d6234447d89c50a72028462d408f875223ec509834111a22b3c3e58d6b0676254410985c1064a090c1b882c30f2a08fc2e483ef03ae023c0b48575089a282c2ea87ec8b2f284c47d85c111a2199c32e8475146e28146948bd5159e395c3e3453d848634a4161c8d1142627145ea89011ace2b3a160c037055e262c1608df512a10b0601b82af13163a6401b8381142618b4308863711a20cdc29e8921058213244f5846d097a14545df8e91100d0b060bc8d29006e0abc4c58381142618b429e892111f6084c12c88d1066e21ec43b89c517aa2b3c3e587c71ad61c7448082e104860be41618e9506f606d416080688a7b00dc43d8877055e262c15c83131cbe0df40d98dbc82f300dc1c08a130c5a0abc4c589f908de05e419d834112a223ec4688659159e04cc3e38d8b1cca15ac26b89c5135613bc40e4179806e0abc4c581790f0e25420bcc03713f211bc1c08a130c5a0abc4c5861102f2248474c825913f2234432c83370266390c26e85930b2e201a0bcc9f905720c4c72f837d0486067c0d788fb11a2196419a821302662b3c3ca87cd03ae1ba40bc82a887030abc01b87ab131500de33788190d1614f4157898d068223f419d89530c6e0c9432d8611006e13244f6846d0c5e0e0449182ff04b229c438f8bab1c8e1e841b48a0d0a7e171450384e98afa17621c0c68b11fa00dc4f684bd0c6e132410982af131a196c30882b906260e044d685b709d217241278bfb0bb2281c2bb83970f4e))) (q (ReplayFast.packedGroup 6 0x13bc18389c3103a1f8c4d443078b820c344a78213062e1984439886f0a2e2efc52689f70bce11e43bf89a8837721cc43783951082280c1cb89a9011a106c0dd83ea84c70e541cb88411405096e183852110e621bc70989a913b61c6c2db86170b4e19cc3da8d3b04b6247c0e7826314b1096e2908e13061a253c3168a7111f109162d9876b140504c630b89da81f304c450780f913121c8c186894f063e247c6e388f8826303e44c4830d129e1c8c17e85eb0cd61c143c1866110e621c443688790b8e27c470f88f90b320b9417088cf1b8e2f8412b81330262247c12182450fce29ec2ec8a03138615dc2d985550b86096c1f086b08bd70c344a7821311f112fe2da8615058713d433940f991f21f34391830d129e1eac50885c1066a03e44fb82c317de1e8a161c30d129e095c2f582590d02247c283850f057227a416188ce81f30c344a787ab14220cd42e087cd049e03e42f582590d02247c15c831106f60d0424ec8cf0a2e145456789c281f3093c186894f0f56284419a85c104261f34391879f05f203e450485410c621804281849d09da16bc2d183ef07d212fa24ec30d129e19842fc846b150a1dc40d8c9db0c2e283a07cc24f0f5628443e6887310de171424e85d9140616045b689e90b7a18cc4e186810bfe140c28a8069119e03e40d8834103312db6186894f0cc234a423a89c316da14fc2da83dd0d612fbe186894f02660b044674be1861a253c70f88cf0266240453d89c297ab380c4674bbf8c22179c73645e98ed2346426c84d70b2617a4340430d86162ae46fa8989061a21e25d5c5030e8d2dfe2778a2113b529663338da0949b0cdc28b868093e328dc70f88ce8c5b186417f8259135216dc31686730fc713dc4ed462d8c5a27c4508462d8f76198419288f9064e26243168333119d18b629387e30c5a2dfc4f4846b1c8e282251bc33311f127c619a88f88dcf073c01a80330521108601e84208563198437341cf839e00dc15846298b8e175a158c2b10c52073c34887ab12dd2786238813309b91b9e286813307c62ebc390876f0dce2962314c62913b91b9e2f884dc82f704cc1f1817b0dce362c38e84dd0be21e8a357c0911cce14344f842af8cc20aba315c41502a6105a312c5d71c021762158c2b1039e183e01b89de8af716d430744b18f0a35ca181c1d713c10ac60e780370c52277434581ce851714ac15841cf839e18941458a1085971434559428b8c4a0a2c25889890622093c437887306060b2c1184303811a0a2e51b8a4d0c4a276c4d484f710da21c432d86af0c52182c14589f70a020f7c18188cf0a1e15ac2bd876f0b2a0cfa181c62b0c4a12c44c486af149a276c4d484f7074e0f7c1cb85b30a7e09c430585fb02be0c0c0d7894f11f233645ce87631ac21d5c53b428b8c4a12c44c4824f146e21bc43985f9175606d40d982b91a5a0a2a5d5c24f05720e0a567cd2913d128de31284b106262622258c1cf0c4a18a443c41cf8d5e29342d986250c1617e451b8acf17560bf44ed89f711f2073c3da867309ee2db20e7cacf0c4a1abc5268a3713ee16cc32d853f0bf2084c41989a9039e12c25b6c833135112c625889c2946f2db45d58a370c4a29345b486af0b66196c29f860b05fa19cc3de8baf11f12eae3128baa975f084c7364a37946e18944678e030c4a270a51bca370c4a37144e14a37946e2db4237862515a629345b486af0b66182c09984d70d421efc33982fd17571eac4c44b6d8c4a38344a74b6989e6276a569c50913d12b3e31289e7129d2ace02f84f30fbd2a066dc8e648e0311346fe83bc811f16d42e0865d0a7e02441ee81cf0a2e1ac468f877d1b661c042c68431011e240253bc46f072e13c4246477f8cba16fc1ee877f0e421f2c53b82e08af70f7c278846f0b6a0e5c32e853f137a15ac387876f0eda025c39f877f0eaa163420484050b7212340fa83d7016604542bd4a7f872e2f8419e49ff868227fa53dc9b713ed29be27d8532949b18a43128a0e946f18944ed402389ee16340118672940311bc73046af8c4a18ac3578a028963148c25846af806e18ac4eb462d8d5e149c71544b187de13b2158c4b1056218b24ffc1af1be527c63b7856513fd27861218d7c817b02f404d46a9849e160c2ef457b8d5215ea4dec56b17d20cf24d3c4fb1a5525de18b824f1b292476127823091db160c53747b18c421ec246ec34b0d0d22963108a84884307a4210489d817e37f42e480a090f33a04507868d1421218e310867481cf045406880e690b316341cb8be090970f942318414905f11c428287a8849309246b7482787be1dfa40cc2ff05fa244a402c66311391e9e3338d508b7b18cc2de433d8c362aca181c33d0605163630d87a688a30ab4228457d8afa171453f85d90bae095423441a988de13cc0d486730b1a163c3d0876d1a3911e612784788fdb171c21247e3868a344a23ccd950b4a11e2274c31309d11f266d9870489f30d1427c47c5819e2b4a3cfc21305c11e562bb84550bb51e0638e8d8b0f011e1e2e4844c87db17241f6478194f613723bcc5b71cdd1dae127849c8ec719842e082130efd12c629584b08eb71f8c34047078c22142c69c46799b5e1f3c39186a108e2141c340859309b9039e42580e68cdf1a2c4ee46458f3e1f1a316c3bb0971189e28889768c2316fc28586808c1f) (q (ReplayFast.packedGroup 6 0x4cc6bb84dd06b62c6c3b741bb8c6619e20d8c5cf08a505f628384710cf21e0417487c70b2a1a02098c2590c3212f207cc6330a2a1a02051c66704c213b2047c13113ee096c09889f701f227a469480f913d205f409889f70146276c27d81b1119e270c0dd8a11048a26244d485b711f216fc4d483dd07760c344a786610426023c501857d141215046908600837704c44fb831501f304c44fb80a309f626a44ed84ef0362233c1dd830d129e06ec4e181bf03a60bfc07c891e83a716dc30b830d129e19cc1c684090f6903e62db80f90e820c344a782fd1312098c6fd84550fd906fe4e183dd08da16dc30b830d129e198407c8759142216f42df87cb0f8e1a7c33982f905fe247c12f833f03a6280a0ddc0a313b613bc0d888cf07760c344a781bb142206fc48f825912f506fe12289890626073c051887310de03ac12f82b9051e05146de8382837704c453d417d8a0605f43a38a1082fb04c44fb81b10939036e3188680814706c446783bb026227dc07c86e9061a253c439886f01b60fa41f789a9138606ec48f88f907e60fd4434831d0b6e0fbc33082130122028c0f186a303ae06fc7118df9004a140c271819f01d20374077817c83c72a1c3388a6a83770c344a782ff0c32096409889f701b60fa44d485b707de270c1fa85a307b606c446783bb0cc203e46d9887310de0c1c74289e90a261a0c47c80a309c6084c048838f0b86078c25e84310e421de422a83fd0a7e29cc2eb85591405036e09889f709d6276c30b847d0c0e11ac2fc81b1119e03e43ac830d129e0f8448f82bb063a26a40dd84f701b6123417e80df13120ae414743e1826227dc27589db0c2e11d44f4846b0362233c1dd830d129e1984439886f04b20bfc18388f9071e1c7c7238a090b960bca183c245060e26221ddc30d146e253a0f1c7170cce13ac1f983f504d218220d8c1e30362078c305813113ee0d1627e867483c704c44fb81e3123e0d146778a0e868b0d140f1891f048a27fc4c4434582621bac4fb4315971227a20f1c13113ee078c4c48315026227dc33e824504b7222450741e393b604c44fb8321141e096c18b81e284b704c44fb830d129e0bfc12d89e904b213bc27d862d1a860c563758a1083c704c44fb8321141e0c344a782ff04b627a423681af04b209c45fa81591386078c23e80ed024e0df41928345142218cc32285bc83c704c44fb830d129e0bfc12d89e904b220cc27389a90c5a149c27b8d43142104c607c87590e8204c450781e313b60c5448f861f0776233c1f0831b1c2e06bc6a289a9140616d450043e183c604c450784ef07710eee0f18131141e276c07c86a1061a253c72883e0851711bc40d41e393b604c4507832309d20a2c1f58a110a16270c28788cf0a06262423784db13d204c4507830d129e1984439886f020623e40f18a090a820eec25984cd181e201448f82590c3e15cc6e343bb8262283c2fc867685170fac508850b1386143c467850309b627a4439886f0c6228240f1c3bb03c61734145847707e2026422944e993b604c450780f90d4215ac74489a889b70fac5088131141e03e435085070646276c2b587b3135111e610989010b42346a1f5c131141e0c344a780f90d420fac1f189c31c061e74467850302662dfc70d43eb81f21a84186894f08f2270c26d89e904e60faa26dc131141e03e4350882f092313bc70d44799b8a2f544f4847101f21a84186894f02662b4c26e43eb919e39944ed43e19c2e26a21cec087083504c61ce88cf0262262470f8244873b0c344a78131131204cc12280f90d422eac73a89da848b19ac43c4131861a253c098891f073a233c47c833304890e76098891f035e0c1c1928e94871b17b42f085e70bde1e42098c39d071a26a41ef85b709ea04c45088bef01f21a84186894f09b617b45ce88f8873b133c1f083eb13510e36186894f05fa0bfc4c483e1123d04c6186894f02620bf41ce8988826313d41ef80f90d420c344a78131119e04cc1c6413189ea16dc186894f026219cc3da8d3b08f217c423889e90a5a1a1c47c83250f3d11e627a83df01f21a8426a850311b90fae1fb866b0a02036a1cec39d119e13d407c86a107d6270c41784f913d10fae1a28974873b03e4350830d129e39444ed438d89b2140c286879d13850aee1f082bb13ee0fac47c42bb99f20e5427d81cf063a19dc507886f10e60e745018615061a253c4c482fd071a0aea1f5c1cf063a19dc507886f10e60e745018615061a253c199821307c2262417e8e9713b50f86439886f09d10e364378873073a36ec5078b6913ee33e41d1838d10650aee4378873073a280c2d9808d063a073c33987bd012e155c0e0823504662e44065825f01d60a3415d806881b70c744ed861701f21d641fb85b709ee19cc5d887b504c633ec1c48cff01b601f41f58479138634ac4fb846f07c111e6186894f08130abc47c43eb81b601f430b84f701f21d644f4846d07c3393c24640db89ee16dc30b80f90eb21d0454b840913ee0f6c1ee89c31a5627a42368835091a124424a80df1a06328429280db02b10dfe2a385450b110c1e47c8245861a253c5388daf0f9e0c5c439886f0f56284418385b7049e09144d48a09077a11e431889c30c2227da183c3170f562844186894f14e236bc3e787c10e42186417f8673049e0c1c1bf88ce860f) (ReplayFast.packedGroup 6 0x5bc52d455786b615f2289cac115ba15a456544f995362ad2273cb19160a15a459644db87a60f645e744bf978e154459d448d8e2e223a226ca3d148e1214511440199ea2a521aec55716590b1e1ae835f160d0ae630d84f88513136c5bd41e3830e2c22011caa9004504062cf85d91a6632d204cc20d06fd02262cf85d6810728f42008bca804702244c681010046083c2a28547058a1622011c089020215c4144802313320ae425f82c71769008e080860501061e4c01140838b520ae412784bf19aa08b2011c10100460afc20440238ae22c042b88089126e20645da810119aa20b42d48023165a051c22640238ae20a2455a80d1176a040466a85450112264c30a85b3105620b4088848d1162026456e81e30d7e03c411480230daa293c4438082813302244158547132e20b42b885a70b52152c2a4810301fa25f4012808500f602641e28c9912d912360b28161178a0a6c56e428982020a2425f84e7091912fe2cf83730bb112360808289050e335404485a9105a0534226c22f0a861232144c089020215c42d48605176a0a2466a82f5089a266440c8936889b16a4127822c8513022408085a905720a24119882d0b310b660428024858f335456d89288113113404488990a2604042cf82c7097e030c67142c78112040415f89291abe144c2b8859f058e2b6c2ca8bb4858f022408082bf1252144c2b8814d0b5218145da82f505f6255a044c1010ae2144c04482d9057e0b1c09380ed029a375c061857285b334cc2cf82d90416176216cc127069e16a43028b1505b22ed417e859905ea204a2ccc031010a03a46c2444d869e1022044c5130b3e0224226859584521762226c5130ae2167c30285f7176a0c0417e844d0526089c2ec444d8c0a1e4c48440898b52181404482f50a26167c2268595045217722cac1010a2600c406287e108b911366998100811310c42268101041e144c03e80310ae2169c30185450592054c046808909d611746e48861109a20dc2d98858889b04042898d330ae6030c22645738202357c2f04513869e144c20444f98b66008a246c1010ae216a43028cd51a6608cc11784f90416367c58a812f02422ad45ff82ab15ba0d340af86bf090a1232289c10109ce357c28985a9045e11342b988990a85113608082bf0ae2167c2d386030a8e193425f85d500860104023880111261fac409844d096a371c42188571cba1c822b9c1010b52357c11785950a8700342b9451384a216a411744bf85922f0a080c5bd0a2632d42a185130bc20c74080436b956e295c0b48ade83cb080c0f2410186d620ac2a185130bc22cc408081e38c0616a4302854b0a9208bc0a6808515f104061b589131332196c2a289930c2a20ac2a389970a86144c2f082f9166216a42a58549045e02341858153010a257c49b8717004a09644c18101097e25f40f187ba8a2716f41b58543166216a430285f70ab2144c14685991056244c54f80d51b0a021411945998b322c2c1ac8b0e8b330d7c2cc4513861618142a1822909f20a8c192855906d6169c30185470a260d3437388950ffe22443f488110d8a040c32d861914e2096427688550e3e078c42f45bd8a8e152c2de8cb10b7a156408f836b0c0a173415145bd86d62cc42cf86050bba03242de85eb054e047c23e45eb8b3e17642a285470bee17bc101812d0ca616222decb310bfd0dae59886050b7a0dac30285eb06e20a8a1b5c1b306d617bc151436b8b7a150c2d4836b045917fe30282a50546047c2f7c59f0a8a151c2ee85d90192080c5e185888bdb18141b482a30bd7151c2a5825303c916f618b85bc8bcf167c2ee45bd849e0e0a2a1c0350c0a150c2ac8205049e1c5415185bd02061e4c1a6459986ca2e1a2a1c5430afa08241bf45438a8617dc32880351662167c2fb858719e2177403484c50ab1150e01a8b310bee17942cc80c9025a150c1ad81aa8bcb17dc32945998b3217dc0d58cf70baa0c4618883828b3317dc32885d5196a26322b8c5f70aee15c432885988a8700d45988605019204b403481fd0a860a8a2f0c5a90459173e01a82051b9512a62a3854909520f022e6c0c708f916f62ac8b310c0a17dc5938225044e0a3c06a8cdb0da516662cc824f0811144e5988605049a08a438a8513054516662bb857d8b3e17622b8c5770b3e176412784090ae215dc2ca800d0af916562fb81ab0fc220b22bec5770ae7167c2eb80cb08b915c62bb859f0a8a151c2fb8a191132225450d8579143a175c2ec84370ca2032c4ae45598a8e152c6588b2a8aaf348c581454388fa0a9a289c60509f20a9c1a680fd031a1b4a27cc5a9045e13a61268714873b169c1ce44e78c0a1e4a271c25905fe09fa26ec2590e55136e54e848516e112f62fb8147029219ea24ec2030e29060e30186050bfa17dc0c1821c891b1ddc5ed447d830606da124cb17147a2bbc0578111049111de2fb865508732e7c04744318c1e023a204c87913190fd62a1808e87e316942ec43eb806e19ba1f0c03712dd0eee01b808e868f1a344ee426f868e09ba1adc58700d10cfe2fc825a862b343462e84271a150c3623a825a83630fbc0d843078b92011c02083e50f1d0ba62e58e6a8577172421c85d684c715fc2b84261806a376212dc043008e12e2122c691011d078e2388e4683a7394c2f241bf865214340bd83e30426))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0fb81f316e2191459c40bd817a2f2c0418b8d0226042456480cf034628f40ec80e301ea02e42ac8b7083b3020c5c6827b04f22ce41158ba08347042456480cf007602f45e58083171a044c06f802b016603d4071827104f62ce43228cf716e22cbc1b1824a81eb033c01d8bcb01062e34089802b0a8e152436486cd09a6366c1e48bc70782123c07a4109817a2f2c0ec81a30d9a04240418b8d022600ac2a281f116e207bc59c8aef01a2038c1388279052a33dc5d08b5517b608ac3168a3d110e07720f7c1a30d9a020c0f78b8c83e3020c5c680df0c8a2ce40f7cdab15dd076605280ad016602dc53a8a3d162e01d45d241a3817a2f2c37c81a3017209845b884e916a9068e01580bd179604240418b8d0226366c01f8bc70e6e151c2a481d9077d04261ea83c90caa2f3a05ec08301be18142fb8109052219145b88b8d06c62bbc0688083171a042413880bd0cd1042657780d101062e34089810901c61b2c37781ef162e07c45b88361016a068c0b3816102c62f5c5648ddf14e907c60f78b1701062e341b2808315de03445c681130212038c3678719017a0ada0f7c083171a151c2a581ef054632c45aa41ef95de03440418b8d0226042407186cd0d722dc40f781dd147907be5b88aef01a2020c5c681130212038c367871901062e3408981471aa62e82084caef01062e3405e811301be00ac30186050bfa15142a385490bee09ec13c8b39174200d43228cf7002a0a541158b7117b62d5451e80b1007a35b435b827516de19bc5e38d25043902f60fd81f703dd024e3788d99022607cc13d82b28107020c05e888715de024c51e81dd16e207c42ea810917b507c605e888715de024c51e80d10d9607c40714109817a221c5778093147a07740848b7083e3012c6b641dd816235b2084c109162e09c466a8b3904fa2e841ba857702562bbc0498a3d017a221c6cf8d6d014e29d40208aa90a8504265778093147a02f44438d6e81272bbc068847d010602f43658109162e0444071827119aa2ce40ee809303e207d40f7cb710baa2f6a0eec0830a8e152402781dd03be2f6c33783cd159207bc5e386d9077e1b0c20f843f162229d20eec0c500622f3c26d81dd07962f6c0908bc7041e3532084c1090c1e034405e86cb01c609c413e8cd5167104260958083018a00c405e86f702122b246aa872f16aa081c1778b3881272bbc06880bd0d962c5c08880e304e2335459c827d1742024c1148b7081272c5c0888aef005602d413a86c1040229d4049823704722d5414c8bb8840300ac58b8111016a2bbc018808301be180c302854b0a92010403a802501ba33cc5eb816706ce235a0ecc41f08bd020e2f3808314ea076451e806d017a1bdc1008b5504c2221c01441d98452089c59c820116aa02f437b8284810702f437b820116aa0984365804106da2ce40418b170222076401880751b0a03341148ba103d309f407141d9805608045aa80bd0dee09841b68b3903d2076401e808304910db605e8887044e28f46b68aee810702f437b820116aa2ce41778285147a02f437b820116aa0984443814b15de2f4c04186ba85df051c142cae1174109865e580b9016602dc5b88a3d162e051c1138ba115c22ce205ec0bd0403080438a41ef9592151c2a481d903ba077c5ed83cd178e0efc1e0843d087e123c5eb8a7502ee1dea0efc20f0c9a0dfa0eec6050bfa151c2fb8bcf0796340430341d98a8a151c5e583d5165e07745e740bd96aa167c1b6829b1772180414d8bb90dfa15142a381d90222045458b8bcf1bda06146d28bc7003202f45ed81dd8c9a34c205ec1df017a29d20ecc29b17721bf4015836f03de0e445ed866f0c5a07640dc8b3919aa0a141778ba103ba29d405580a704c107762a3854915de0b744a68569178e111425783c483b307640ee8a750ad2063c0508445178d0e461b7829b1772048402186fd041e0e4459c81b903b229d40c78dd501350e46107803500d1098651e822716e107be02681e903d607bc59c8b7117b6089411385d504c228f21b7c12100860dbc0f481eb1672173c5b8436f814a0a6c5dc803d0dfa15142a386a70cde2f6c6988d5f0c9a2ce45e781b907aa07645e580c114e90db65aa803d0dfa1b5401586050bfa151c2fb8ac9055604240678d7901ea123c1b68b7103d61a1c1b780a50c160e443538a75178e08dc1d68b0c8d0f042406780f5091e18142fe85470bee04bc1c88bcf16c62f1a305c6050bfa151c2fb80a501820e4430586a686df057c1b78b170cf30584577436f86de06da33ac48f0a8e152424c83c1178d0db60af836d0cea29d405f8aef02c22c2458b467582be05a45918b168c5b00f40f786a688fb00f401d8b55053a2b22130c0df17421d2c377807d17162c5c6c080c702562f2c30285f7057e0a4c3168261178e127422f841f084e29d40c0879a855b047c23e42a3818e0ab40eb86050cea0a8c153847d86e211f233ac2ad023e2caa305cbcb07922f1a15bc60b056d19be26d83cd0cab12a45e346458c0a17dc112828f164d182e3058637013118b604c8b2e8c1f051c5d0460b8c822f6a303c391178d18065eb85ff8d1217be33f80228bd702a405a8a648b9b280c34789848b7b080c1bf45718ae205840b18a528b332b0c06a8a9c8b2b17dc328865302520d6a2b9c59f0bba03245e145719576) (q (ReplayFast.packedGroup 6 0x368a1c8c0a901060b1c0ec822714be00c42cf85a708a60e446e78031010607642a282270152297c16383910086107c53c80670baa2a442a8804f014a18142fb8a83075a29840ff829d00d2299c08e845114a10eb603383850aa20ecc39986f70e5a072c03f8271090a158c5284391883e02a453c80a914a6019c1c281d90baa2a442a8804f014a15142a383911506340424a83b113de214439985690e5a298403f81ff090a1564034812714a10e46054806703b20134052837514c20ecc2b487390dfe2cda1bac04503b5069e025804f034d0b1e0ec80a5008e042404e843d058e029405481d90106019c2ea8a91044e297c2a88109013a10f41ba84a91506019c1c88485029e29421c8c54513ad0dd6546804700ce15145448d2b058e12a452b8a8309a212044ea42c78062180c25981db9b7e15620ccc43f013904f613e87c4810701d40528083013d02762a38549077d020e0418041006201d46c280cd03b2175411380a50b3e107c220843f013a04f456e81c70d1217bc5e2413d83b2089c03a8083083e110421f80a5027a13a4033859f0b5218142a38ae515c62adc57883b30372071c2b487390d120bdc576894d0dfe008c19a81da827b076411385d500ea01040188d85019a020c20f8441087e027430285f70c06028c27480a50332071c09e809a838f063404d419980ce180c30285450a8e037455f8513029e154448689fc827b01d402080311b0a11040cf80fd0331027630285f70c06028c0ec84e900920294033802f0b5215142a38b6116862bf456c8be7180e06e45c983850aa215a41d988d513fa1ccc0c6869705ee04dc4aa40838106057c0b0816b013a110457e408383b201d402080311b0a180c30280ef01ba053411380cd029e020c274804b009e0294033809f083e110421f813d16c22d5c1c28499034f0b1c079413d819a012c07881d9009e013436d86d50db2134c37d86e10e6a1bb41ba839117ce2cec5d184d10372069c09e82fb038d0e46033838507620ecc24c85d5180d0dd60338afd1bc22bc21b7c38507610bbe1a881a68107029457d8161013e03bc025804f00ce107c220843f01062f8c0798385058f1b6439a83b083b302d405b86030c0a17ac1778b79008201d40188d8503b203bc1638b7d029e0372163c0b50bd60bbc05b8b7903b20b1c020803100ea3614066804b15ce0dbc20f8441087e2e045ba84d109321464079436f85de17ac0528b5c858f057c0b5809d08822e020ecc041006201d46c286030c0a17dc2cc8ac319e62b9c0518b8102ce07645a986cb0dde069c1638b7d09a203f446042c7833e054c1638b6a83b32b0c30285f70c0633cc0518041006201d46c2859900ce121c5be841103b1091e2fb824686db29e46768a8c83f307e4113855e86c300f414e8d108347010c0d142ef816a02bc51842b78232042c568403d807e00f45ab40f581ea2f8a159c11717290ab605b8d82854727642bc89d6850b00dc48b40bb8b3e169c05d809b0326112213acbff1b0e2faa130c20f0add091e3288641011d019e3bb8066846f07ac11b824684970fd40114249953e1fda11cc41f0ff907ce51f842d149507be0c5868482e703240b9816f14760ab451240f597f2125456a40d58ce22c3a041cc0117c6126456a407b866a008a033c083154e03d4033848f03de2f3c03d84af178e0f2c06a8145029e2bbc58b8a3d023235bc35b89e3017903560418aa700f6035408e806703de08ac5e9871703e508ae3018043008e12d20fdc4eb03eb169c2fb81f483e700cc6c280ed073a36ec44741ef80ce03d4253807b959201ec2fb81f30cf607bc5e985a71c32223a0f9c083154e050c0a68b1703e62bba0f8cb1f1415019e0338083177a2a9a033c083154e019c34a8ac900f61c5c0418aa700ce1a54564807b17a6169c2fb81f1162e07d60a08143045507c60418aa700ce1a54564807b179e2f4c07a85470cf2230c46488c509e2125445a8443178d01ee041807b154d07be0418aa70e2e01ee0a28aef162e19e40f8406781ea020c55380330b4e180c2d485f700ce010c06a818f1b0a01ec043814f029a2f4c27581fa80cf020c5538ac915de07bc033812719ad07be0f78083154e169c2fb81f5028a05040a18bd30457106c0fdc67b111d07d607a8083154e16a43028b1703ea05345d082f503f62652100c04113c907ee0418aa70066151c05b80b501522f2c5b88a751c1e01040c98441178e38145dc88df17b60b745aa8569129907d658b81f39a8228f20f8c10b01a6020c553814f147a35bc36b86b683df057c0418aa7099e2bbc38b80d3028a053c58b8a3d015e1b7a0d1c0d51b0903d655485a701ea068c20d8bd30c06139444741a397ae03d45e98aef09a2169c30184e501062a9c2fb814d174219ec33889f881eb2f5c0418aa701ea2f3c0a2814f15de2c5c51e816702321c32084c5470a920f0207ac10917ae020c55386030252132c12d80f501062a9c0a78a3d0252132c2478aef099a00cc0b380af13722b2406a85630da637041688b8d022e1c32084cbd71796042458b80b715de068c56486751371068e30285f70c06028c0418aa70066169c02180d51b0a068c03a841703b32aa428041a381062a9c06a80330086053c36941098106051455340f5828a2c5a06fc8871ad902f626080370985020e05e8083171a) (ReplayFast.packedGroup 6 0xc5ba8b0715862dec24a8033029608c2019c067072a169c20d803316f9000e274807b006a17540048d010212001c025804f009a0294033804900fe2c8458284e716320e1424a83b51bd61ce40018da280ff1754302812b06f22c2435a8d9f05560c7c1a5824a809301ec00580a7000e02943028abb0092294a03dc0350012175423b407586e236d2004c009006b002c05980b116f2029c53e84e9000e2c740528605006a01261bc81e3055500d600580b3016215645bc4009801602c405380a5009204b401a8a65008201d443285570012027a03ac035001602c40538a65033201240968603088212e426540358092002c05380a50baa01d402381991522156409680a500ce15141058dbf006a297c2a88ddc80eb01ec2ac84e90baa01d45488a790ad2298203dc4e90ab21754096854700ea2a4443580670a8a151c6df85cf1106154452f4075825a0de40c081b68093002c05880a7000e029403383950a8a151c52d8b07008206642ea84e909ce15646df803506ba220a019c40309022672005c00b147e001c5148033009233b40c48a1f015a290c035cd0102110126019815f001628fc0238a25000e28a4033859f0b4e151c2a585490212123c0248a23077e1dec36d86fb00ea287c22780ab14621754527806b030632c401a8a2f1c1628b2035ca4b0b3e01aa03aca4b000e28a42cf818700d717fc51d4049800e28a403383950c0618142fb80a3028a07d45244033800e28a403383950b4e180c019814503f62922019c00b147e04240338395001628fc0198a4b19da11345118a25091e033c0258b5b0d92134c0798a27014a05bc50f8445014100ce511800b147e28940038a290096029403386030c0a140c084848f096604b40db8033090e1334524814b11163602019ca23019e2d6c36484d301e605c4513400b944a180c1d4800b1446033c01985030972012424c8a2702e22312024c4990a06019c1c283a9000e28a42cf86030c0a17dc0af81a703e6287c0c38689014608e40114033801628940038a29149600cc50f81890092290c05c8a3100d604ac2ac406b9446033c0038a29009a02940db834f06f20ddc3228a35153e19a2024ca4b000e28a40198a1f031202945a640338016288c0338385144a013c05680ab148628c42ea8a4f00660124524806b0aa228b4112815c80d7019c243807f0e621b445ad4049800e28a40568a43015628c4511804b0296289c51c81730f8a09c413e8b27145900ce0038a29091e12546f28a46801728940038a29024a002c24784950996291a005c067070a28940058a43144e034c0198a4b084605c40d34033815a287c05c8a31000e28a409280a5031206dc1bc85588017001c514803300ce0e14512804b009e012450f80ab146217545278a2701a605cc07986d90dba1cd43b383b50ad228bc02281ff0da6002c05e8a468093001c5148067070a28940528a2701a601240d3841f028a019c1ca85a708363742024ca2702be05c45a68a4a800f013c03380af0152076403a8b85143e17542748a4f145e066451f83850ad2001c5128a2701a60584024806b076a2e0c68b406b833228fc2478495177a291a024c075015e001c512804f170a02a450f81d909d228bc2ea8a4f033228fc2b48a2702c20124033838500820294511806b092a076c523406b9bd21dea024c0670a8a151c01a806b1105001e03a80af03b202a450f84e9145e2e142ea8a4f033228fc2b4804100ce16a430285450a8e289c0038033023a012451c82f5129a0b7451d818d1bbe292c6e08167040a2354035c5511459012603a80af03b202a450f84e9145e2e142ea8a4f033228fc2b480670a8a151c1128a2d0aa201240c6836911aa06844c74049944e167c2d486050a8a151c51d82f702ca253446a818f0d1201ec47f4007815e01d451381d90152287c2748a2f170a17545278199147e15a402080a500ce15142a38083044a28b42a880071106071c6c28a3b02ca03f446a400780ea02bc0ec80a9143e13a45178a2d0372019c5c285d5149e154451180d1033228fc2b483850092013c01785450a8e01ac05b8a3b02ca001c34d88d50e761b940c783b3076a04ec2828a4a816f019c2ea8a4f145a154451186050a8a17dc0c68ddf0536292c51a829102ce09ec4504083833e055203ac1d9016e0294018822701060ab41148b3d00ea2e9c57980f10346071c5558bbb04fa0d440b28d6081e302dc0418acd03b2019c1138b3d039215445fb82ad008200c403a8d8504522e9c05286030c0a2bcc06e816101e2134c37680bb05de2eea05dc20d00ea00c430185470a92026c05d81930782353409484b281e3020c1568041006201d46c280cd009603c20e4c0b703b2089c0418b3d055a13a45ac8041006201d46c280cd04522e9c02581c90dea1be436682c7159a068c0f48aaa858f012c0528b98839306e402681c88107152c0ec8547196202a4041839115060b1c53c806703b217545488545044e297c2a885470bee29842b483ad0c9e28521d6c5d50c7e2a421c8c0a901060b1c53c806703b217545488545044e297c2a88031014a151c1c8837514c215a444281da87230e4403380a901060b1c53c838503b217545488545044e297c2a88031009e02942a38043024601a40ff8a610ad227241d68dcf0e8e1ce454680230a220ed21d6c1b9009a))) (q (ReplayFast.packedGroup 6 0xed61cb87d10679020e12c8082846b141c4fc40d789d6035c07642078416081c11a43b38ea20ffc5bb43b18a1e135a1d6c5450c4618221cdc25f039501d60c5807487231a3c0474381866a2b1a171c5f105c5036e2dc80da86eb396471f42e789e60f8c0358e3f0b220b9a0fec1fd1c2907860f0858105ad0dce32f882686df1af468241b3836a06cc1ad436d8b061d12006c00d0b290d760068dc0830700340c1435b801a0d6a1a8c00d1b190d1600688ec867700346084315801a0fb2134c00d04d1086e006821a861300346df42f7801a2d12179c00d0f6d0876006821c85df003436942dd801a117216cc00d0e9d0b5600682f2859700346de42c7801a3452156c00d1b090a66006878c852700346a64025801a0092034c00d00d10a4600682d4851f01640db428d8c2a1e92145c00d1b6106a632d81a88157186c05542898cbe0a2a02ec25900b904c617f813082fb18cc0be426b866611e20bdc33302f5098e01684208497185c16542478cbe2eba11cc6171565081630c84e284030dcc2f641ff8b7e29320fdc521096107d630d8a7683e716d442c41e98b6a29fa0f1c5b51c7103f609580fc83b70f1c1b741b18a4606c20ecc26b061103ae0e780ea83ab073c5ec41cb839e0a320e4c1cf0525071e0e7828e837b073c2ad41b9824e04a432b41a78c36165a0bcc33302f1068e30b8e968343196c3bc419f8cbe39b2029c02f00a50646006820d0fdd063e2d482f682cb1a3c1f040498082011c024844b02ca14d41f7878682eb330c62c816f195105ce310867a82e3058c616416582ca0124695888110b620c42e48e6b10d618c43ec87e50702211a0b2c307009105763108059008e010c2fc833a827b17e425a4049809220f442383bb027a02344d2413d802e20c41cf886310f613dc09e8397028f0144433413d808e01046848c57084e341a024c5371102012409e868d0d1e21ec4318872827b208442d883d027a051c1dc887a828f13cc423413d808e010418a413b8ad62fa42c64031837200c208ec1910209041e0e7829081fb0de46da40f7939a02f2079c00d1a9d03c608980931ab903a61cd8107085d03961548a5d0549038e1fa840881ab08d411880d3837a0752068c00d00d236fc1068650819f00340658e051b7e194205dc5830ac102e6006804301ed01ae30b84f30fbe38a202ec61905fe14f2006c05d103e0034035869110dd01ae0358876801b01ac00640b7801e15fc24582990ca101ae054806a815f18841a240ad8b8e1762055c4f10be502a61918c08814f171413140a5866a29c204fc4f30c2e16dc3ef856a813b18543d7403b80761a72041c53f130102062db87f480ff05d40b78c9e80f7313c0b88c2080e7327426b406b87762112027c61b0fa501360e7825f14b1012e6a48e970f6a2912024c0490a1e145c41d40498faa142c3eb40358a1e216a019c081084e116a018cb33169236aa004c5b51891000e00380670c0618142a285f70006002455d81490282051c56a8a9301ba2b14243803314a602ac0188ac315ba089c55f8d4b0aa2358a018c009015a02ac56685d51585002e21e809c8013000c00380a500ce0e542d385a90c0a15142fb80090282053c0a68adf164a19ec58782f50016089c0188b1d082a02b41fe8a5b01aa24ec4d782dd06ba02ec5894031800e000c00481410016089c56f814d161e17dc0a7867b164a019c1ca85d506ba00c452d857100e600d433885450a8e152c50b8cb109cd00d6003804b0212027421e848f0dc62ca2018c545044e019c1ca81410baa0d7430285a9029a0bd458785f7029e19ec2a384e90066066427380e9129a249417f8a168017000c00480070282053458380ab14b600cc07485e116ca33dc58582471659002600480030062001c02580a500ce0e54301860501ba00cc0058a9514b62b7c06780ad015615c458e8b07044e17541ba8b0306ba2c1401a8153161e09f40718b49039500d60038a9500ce2c9424386be8017180c30280dd0012000c018804b014a169c2fb812d0292051c25e84eb001602b4055804d0996123c01a82270baa0dd46a58049155e2bec5d98b4102de04f2024c067072a151c0f8888f07ee0e746c2804709f2011c03380cf090e2dcc3f98ba304fa2cea01ac06715ce2df454e80d302de121c5a8400b8c06169c0a484eb00ce12f40968033009629445448a57019e121c44784cb07ee123c5b98d9d06d90026001803100ce180c302854b0a9217dc0048227006a037402481471a96002c5418a5114da297c242827d0fe60b62005c6050006002401a8049028e05242fb8545044e352c25e8067015a01342ea800b17fe2ab459f8bad17f2154413e8cfc809b180c2d384eb00ce0e5420a888f17e1002e0018545044e019c68081090baa002c5578a991a8e2ad424089d08017019c1ca8545090a002c5f58ba3167612fc6b1400b819e002a024c0070096019c5908a9514b62b7c24280cf015a15c40728b1d0d92340408484d31b2e2c6201ac0030c06181406e80328017125400540098006180c30280dd006600240248a83092a00d2024c48f01562dec084849516e900d65328a7900d63592004c04f001202ac52880cf00162a0a019c0310a961524100400b809e019c24284ac8013019c1ca8b7b153a0a2406784ac8007001c2d4800b0162002401a8d010212) (q (ReplayFast.packedGroup 6 0x4fc18b82df13bd04fe10180af0616080c204841904ce11d4333813f05f20e3421083310d1a26ac4a889c511f60f7428b85bf042602440eb8a0b0a82036c3bf87c70b6a1c7450283ad0f3d075e00780a703ae0ea412087c908690e3610184090832099c09f82f91426234c4e389ad12a6185c25c85b706520e3433987b5055e23f21d6c2570759099e10184750cce04fc18b82f9131a262c4568617081211744ac84190b6e259433983dd0f7a1cfc20f893104ce0eb45db89850af6177a20fc337071a1d8c47244098946080a1a3c5a30bb9080e09f8317068e107c101830f05bd080e1a3830f062e04fc1a3841f09660c5c09f8347083e0be420484210a1e0cc4101868d138a15b41de8a0b1356138e2dc86310eb5080e17c8317027e131c1a3841f08121084198850f07c61a3443d84e309de223c04580270bbe282c22a86310d56024410144e386621a3423787070c62282c05388fb07521aba20fc9df05f20c3c4fd84bb08de284c469861709e6107c4e383bd09c5107e279861708de14343d482390eda16cc3aa8a0709120e540284347827e0be41a384e5004e25144e988c3083e2762273c8a91256107c4b844e5868e04fc18b832301cd12f64568931130e107e2dc841e81cf039c259c9f908cb1a344bf40e78cba131c17c84bb08121194273888f01cd1196210868d12a22a043ae44218d1a2342204c98b085e22b21f3c421114d0dce19b8934868f277c19184bc8097185c279832900950b7e1a3896e827f09bc19184b3027e0d1c4ef413f827e192c25984c7097612f41f384e7111e1394073c68d01cd069e4cd8397137d039e4d5895110f627142e4856d141615042dc8631034e28142c180e70bb6119403441a788de186c1cb85b50812069c24482df06e61d5a273c3bd0d1a27121d5c3ab06b50f9e25e84b307ce223c27384e487cf0f9c272c68d13f10f9e263850b09ce13bc1c484f30116254427287c70e3a080c6e383cd1241022e2c1835b08ce022c1f344e78a163a4c35087cd09cb1a34013895114160cac06d44db864e1e7a25ec4c709b6271c1de82f90b920eac2ec84bd11320d6a26dc4c705f212ec509895313f6185c279846f09b6138e4d685b70ce61eec3aa8489072a0e5c0288a0689b722040138a0d0a82136c2ef846700d223f412380e7140d091e14685b3048e1ef226dc583140e0a342d987bd09af091c47e42d185a201a226ac35b0bb112ce19184d5062e04fc0d4c1a912dd04fe23a8521180604fc27681530716014473484b3001e1e146b841a992fe0c74237898b09e6185c49882f9121e096401389870c6206a433f879089ab0c5c4c644d3813e22cc45b84d18b6608e2260c5d90bba119c1ad437582660dd225fcd27070112f62c185870aee0d6c6e482b9106d12e627b89ac8833061c69543e787ce10620b8c04102e110760968db487cf0f9c20e43e188ea13b20c6c4c7019d05b6315850082d7010c07f818d05dd01ee0478037133d001603d800507c205ac0b644b3863a0a52039c13300e5061e694850080670f240194183830e060a204c4f108110746286855c82f714340bd418f8c0a063a073c58503a100ae01580e681d316ec0744033816600ca258c8d1119213cc46142e79262262c4bf896502660b9a1c4c84710f613cc42d419b90460e2425c4195832a129c0cd44af811e059421844ad8d26262a254c20311e50aa6295844a840723d427988fa83570aa410181aa89330cbc19588da8223044463c41d183a21582039c46f00e512562d08af4835b230c46884f71169024e04981ac8353185c0d4447d8bee1814301821c86d715c41b54445811a055a0bcc47102f110b606180d0884322a4457809f11550fee1fd844502c6058461443f9885a0fe40b1816118450fe6621816f192505c605f80d081df1084077817107f111e63bb84158b4e105223bc5a708351126302860308910a6610a829888bb25644c584f712dd116e02c84ca884303bc647420d841a1082119c5a90465114611185b0889f18742a985390ef908a60ab822902b111366558c6d199a331c0188cc8889303741564445987205a4645416d82da307a13cc44504f110860208420888b11140b1816118251116630816f182d0ece1c1812d036a01a213ccc1518ce05a462f41db8b4e105a04ac427012a1b1c0ed417784f209f466e41678776274c28788c280ff311c657816f192d01ee002807f02c2059c6174005800a01fc03d40059862320c0bb8cb680031bcc2428001000a0eca221c863029630220f7c1ef0d0510fe09987691a76217468d43458c460d12219c3af15ae1e54219443d82560324079442f8a1e13cc30b842f087a1dbc3508d6b0f7e1f3433980db0b22162c4c3866b0cfa038c03088e4887b143c217846f09e61a2c30b87ad09aa166c2c785930ce61ef43da8d6b1a32036c07c843f12d2259c030843c887f19ac4bc89870cfa15b4071443d91d22384471856d11cd10be19c88e486bb01041ae4261808e098203fc16300fd10b66198cab02d23212077c0ef07f205840b48c3c884302fc034441f8c621c92101c045040601a2204c61b1a6a38c2201c61b0c3e249a1fac8bd10190fb630e82590b6a16341cb877d17ca34ec2cd82e087c332440b48c3e84f7337c675827b18f50f360e782bf0ca10f2e12c82fb05c10f1612f82bf020d) (ReplayFast.packedGroup 6 0x46608c82b3164100061e7863700ce2c8458e80011529102618e8cf6879f019c1e783d117d910060b18a8287f335d46bf4001800228a21f5c067072a100208dc63700ce2f04552891115d9046608d81191615043e590810f15750a8e047803705450f9e04788670af221aa18ac59f1a6617620b0c05b06fd02be24c88ef064e24f200dc5d10b6100660578019188a05bc64a401982c6058461240118036004400c821906290f8604789c113b904c62db813087a732240b48c3681b3047c06c43bb878e0f445ef430f87de018a082c3a3061d0366082801f01b21c2206acd4501a90eb60198652875716b425a41138936023a088c113022e0442089ccd3022631c213bc067155e2bec4888bf882ef05dc639827718ed0a16142808e87530f54261439b884e32021bdc2cb06f5022e020804701150e361c6850b0a0e25821c6c62712c5091e29f824687030eec4b742e385c63952177c619010103a61d780e882fb09640be42eb85d60bbc6f88e8e86ef0cd425f838e840f0e04693820686d316cc195c32700b90c3e1f4841a85df24c43c4898c85d723f44c6832712a50aee15d8786846f2bf40b08ad880db01b411b42e7849e17620edc067072a076a147c057051d077641281dc85bf032458441e58afe0792169c25f038d0b463248608853339142ed425782c60584613424b8cce0fbc14c8d8e843b093c1628382842b194c31183a6841b16cc73e41cd839a0e6a069c0d30705026e04783bb0135081e19a87a281a7093c1418231040e034a101c6170c2a186448c41d98baa0e0a0ebc0e5111d06a64c2896f072e2562041c6610105068e21088d2833b1a2c047419585a60b420c7c35b0c9d009610a8024831b2954487417187c61d34308416d89e6277a0b5c16b027e24c417f890e82d7254449082fb131504fe17e83011209039e2e484630e0103960338395011a11da068c5c70bb902be6438c3502d232b204dc3eb13bd022e2e4845280cb019c1e983c717d500ce0198065194601942a28067011600cc27f8095908e219c1cb883081170194019808b09fa1c5a045c03300ca328c019830f114a01942cf86030c0a17f42a385f7098e0be40a8814b09fe054c045809500460da404d817103b20bba04dc59f0bb2193465a4095898e37143a38625094e161c0b6821c8117054c0a5815100ca167c2fb84c7011605c43fc816c8117180c30285fd0bee06540b5821c806701943bb80670b4e180c2a282f9006621ec423825b10ce140c2d98397106218ac231883d0472026c42d403381160194057871705f20c5c019830b012900ce38b84c70eee034444780670bee129c25280e717c605c40c6842d15122fc452483ff006502563a3819d01c9022e03280af0e2e1ddc2cf84c7091e39ec0688317111e2bec04a818f0116129c0c5800315aa26e45924095812a129409f40af80ca167c2d386030c0a17f42fb84c702a2054c057871b07c2026c69484a7043a37fc0d1820d0bb903462d385f70352313406841a98b3e176410185dc834737fc3cd85da82db05c41ae85dc811717dc263808b02e2034421680c702d9022e2cf84c70bb217742c385730756022c670835d02db05ac0cb40e78a06167c2ec85dd0c9a15cc0458dff196a223c54483e715aa05a459240e580ca008c07382de812b057c03280670bee131c24780e502e206341738a8917e22bec04a8be2827f0194301825b02be019c2fb84c7015e03940b8818d085a0b9c5448bf1149210ac60040e580ca008c2cf84c70bb219342b98cb5035102be03287770b3e169c2fb84c70a0205b4233818d09a902ae2ea8650813713ec38b406580ca02bc0328b89027d0196032830f00ca0c140eb887b1042279c3f0406581560be404d8503093e0bac0d18663114a1884431860909de095c032848b064a075c40487d901ca216a032c49f0c12095c25284a70a0614dc032888110121f6442d882106560396039884680cb172426380a701a2063403285d7069a193407241a385d6026c05584c705f20ddc2458529064a02b443d88090fb2216c423883d03461644125437785d6026c25280a701560be4127837713a6277c4ee868d09cd0dde04d82eb0a6e140c17c81d710f6216c183809f10610bae191809b0a5a04fe05581d710f62204346824f1041026e19180ab098e04fc04d841d03ae010c02082ea86d312f44bf409b86ee095416582531baa026c02182eb800a1f6215cc041008e112a09fc4c7015604fc15c42e7898e0e2405642b98e8e075c43d888104cf1a3441041d78156067626380ac827f0ddc1b4819d059502b6126825100d102ae09f86650156171c245874705d6127c5db85d8815704fc3328317098e0be42e3874704e63a1425381d70c42110c0568d590bba19342c3825706ba099c2e385dd015a161c1ae864d0886378c05588c913e625fc42d83f909820d8c1b383a713460e5c66740ab90c613bc22187470a06122c19282b9056a171c6f187d91196130405588b4857322b4039893083af04fc3a384a7093e140c6e285c71d0a378c1398665062e131c17c85d90bba19342c38bb717a20d7412b81d704cf274c4b788c3128a0fe4099836306ce32b20ebc57703ae27cc42d89f905722f0c23389a283af075c13382b587f20d8c1b382b484cf23443ec84d30407119c5e141d785ce22b209fc203015e)))) (q (q (ReplayFast.packedGroup 6 0x38a005c0030b3e002c18d8683000212ba005c00d0402002a011c00302a600042cf85f70d0619dc04d400d8006167c34185e7001a17642fb8677000234cc0ec80e2801b0c5c00180010a8a04042cf86830046019c07185cd09fe05944b9839712b5002e00180010b3e1a0c0714003800600fc001824d00ea002c607828a8017000400180750baa10e4001800b00ea167c2ea82e6801702140058b65029e08ca005c08502aa000c03a803907f202142ea800b00ca1044006408580ea000c0a88153063a13a400086050bfa200c155847d0882064c3dc403f828a052c0a4803f01fa00f203ac0030112000404c403d8002181432281c7153e0a1201cc0cb061100ae0158b4703ee2d2a001c003007216a40a7823080730544001402f800200ba001c57d0002000c017c8c706fd000e2cf85d900060004302831506fe071c1048a9f00020a12001c59f0bb2167c2ee800b02a6052c01c800102020fe41bf820903ce16f418a83bb007a00bc30281071996000a017c067005e001c086400d8c0a15142a58227039200040338547010a11244018a9f121601d4658800c80eb0d641af8b0a801b2c3c00382628003003459886050002021c00680590c06077c2be8de504b601d44294087801a021c07280c2810f17dc32780010b52052c0a480870baa08c2043c0010292019c006854503b60252018cb9716be2d04557803115f50036000800d0bee021c09680cf017200040498087025a17dc33b85730ca102e6000800d0192167c09580f305b21762006c00d0002179c0c8808881572ecc5cb835716f900fe2fe803e8127021c0198de50001021e35a8001001a17dc21e8652801b17dc0068652807f06240c2847c801b179c00085f7018e04ac0c740018172024c01f86050bee19442ea800d0002072c11381db018500060068001002638b40498b270172003401f8248801b024c05c8001007e003430281c7039604a42e7400d812617dc05c86510baa00fc33b800100ce0e542d380ab189a105c0068bc30246021c22440ab81262c9c05c803f000203140948a9f0155031604985f701721944000803f0c0a10b424e81550ac60a9a061c0670a8a025205cc0c3007e17dc00086770126082c09780c50196033c1ae8de701720b341b582cf0fb2208443d82730fc1030e01f80930c0a030c0e4822701e1030e06180e5012617dc000812f00ce15140628095019d030e01f80c3018a10440aa40c3812600fc593823301260004061803f0bee19dc0628469030e379a049c09301ca00fc2d480930bce104411840f1807e0552055c0670a8a245c12e89148127167c2ec80010a8a00fc3268cb5070606a4033403f800200cc5de803f0156000401985f7012611e42ea80f08127000401985f7012603c66f38650812702ac0008863007e08943268717111e2c940498365172d00fe01f800100662ef201fc001015600cc22d84cb024600fc0338395073a112201fc0ab10c612340558b7d000200cc592859f01e2176403385470a920f045f183c7007e001c31b802f0c9a2e5c08b870a81e32c941b38b7c81272c945cb8aaf168204440038092815705442fb80f501fe02ac00080ff0066167c07886830d0a054c07b8dff0882064c53740f181ea32d42fb8651000203fc0198409021e22940a98067072a169c30184cb01ee048c08484ed0a0238d41fa80f0821f03d465a80670a8a043c27f81a8821f17dc07a8651000203fc0198409196a054c0118067072a169c30184cb01ee048c08484ed0a0238d41c680f196862ca45cd8ab1149608dc07841099bfe110427d853081ff000401985e701ea132c091855881ef17f4265845b024611f207ac0010066379a04ec84f10f6219c42d809d10610316000864d0111000600085e4805707b40f58b6680072c8454a8adf07d61fc40154001823603140ad8001050e03fc08d80010ac6340408483bb021e000c1668067072a169c062841b0e2e049c2fb864f10c603cc44780c117f22c9407780f501ed031608d8001029a05cc07f80c50e2e049c2fb864f041e03cc13080b90456213c1c480f4823700040a7811a81ff000403383950b4e03fc20b81210e2e056c1438563021e02fc0338b2517e22bec5248ad507fe0692090c0ff0237046c1e780008237054400040ff80ce0e5407f8b21163a046c20a8d3f1649046e0a7800081ff000403383950a8a053c20a871710c6223c0a68bb306be0b140d44039800e2c1c0588a28800300041fc8637032a046c13b81571946031438b800700ce00bc1ca8547111e07c41c4839d08920ab4090829d01e607e411781090332123c07f80391ce212c42008af6845f019c017836107762bfc24086ac832b18dc15b80668237046c00085f70c9e175415f822e823700040338545018a104404a829102a617dc33b80010822151403380950c6e054c15985a90c0a0bd4062819502d50006000871700ce0e5420a863704ee02fe651888e80030b142f386370b52181400082f518120acc0b581c9044e0552000c5f70c9e179c0338545017e010c26284190352054c00083550536046a20cc067072a169c626835a817f179c03383950b4e17f42a281530c56025423e80bf05b908be2d48cd5045d0eee1dd8066879f2d941194263966a098c5a742b796422a544888ade8567019c5d68aa312222baa087c2b7021d) (q (ReplayFast.packedGroup 6 0x227a080c0370236228c44d821311a2048444f8a710e4235ac030899108c60402090c09b006e073c05b409b8236228c44d88d1001600dc46983350136227c17f80a50e3e36bc3e087cf022222d409088cd014a1c846b583350b82084c03041218236228c12c88d10016185c33085410c62036c3d082890a0611ac62088c8813700dc3ec81a3013622b208dc9e711a600dc54788d1024200dc547811b05e1048634688ac8237234418288ad13ce14ea08cc18b051d045e2e980b0822313dc55e410f8ad61db43aa89bd04fa07d2086c5b7040619ca085c837109a218409d888c816b02d425841018b8622ea074c5a309c21a0a05cc501111e03ba05ac4ef13e900de0478037001501f626280b880eb0c9c24a84da80d3002c19180371812023a005c00b09422512005c075016a25bc17e806900fa277c2e3826d01d2230c0058dc51d0a26d44e9813315d20ac4479400b80ea02d4034866b0016245c1f087dd01d72ef452a40e980fa388205ac07d0f56277a034c00b122e0c4c05a807500fa277c335800b122e097c2e38665039e211c1f08e1f14aa10dc341857f057e00cc0448d3d00d20a9c06ac12903fa0f1205ac0750cd602d41f0800b0626245a05ac00b079a245a03ec0751052211c005891700fa026e18982cf039e295421b80eb05960eca03ec67d00ea19ac04d407593ba002c18f8916801701d446182c1001501d603a89df0202273c28a863300fa277417f80e880fb01d44ef8101139e145405a807d13b102d600580b50642274a03ec00b077213bc18c824f00ea277c138826d0b8a07842ee88f301aa0c8470b84550b82084c03e89d3080e267a080c07513be057c005827104da04044ec85c50216277445281e111e61704109824f06320ee42ee80d50f6613bc27e845500fa267c4e98167080d042e08089d90b8a01d4005866b013615fc173410180ea277c0058271016a274c479810b136a145c080410b80ea277c19b800b04da34ac19084ef00ba277205ac07513be18c412c81330a1e081c47940758f56002e005810b0169002e4b782fb04b209b442389dd0d1a0f844ef874706a2122c2e3850313ae0c9429f8e1f11e6230c03a84db042626d4390819f0122170c6b585651b5a274c57a80610a3e090c4ec800b139d042e4b78e1f0152023c4618329021626d444489d30a1a04cc1f18aa10e461a8424884d88217184c12c8dc5139e18bc6e289cf136e1e7447989d30a0605e2080c9170cfa0c844ee809b05fe093c01389d90c6203a61bb88f280eb25bc708896f11860ca417e88470f160d446e289b713ae273c4e9861501d21ed4136867309de2074475405f8202023c290852d0a0627ec085898d00ea017c4ef89230f6226b42b587731b5e18e202fc52d021601d449185030a4214ac509898d13f6271c47e8dc70e461a8402f89de80eb14b4290852b0202042c081898d138e27ec04788fd00ea284c17e816d048e0db4503407584be0afc0e7866300ea019c1d5410b8202023c084c341020f0b140d7831706f90406296803713be0b040b240b586463024257403b8a1a0f8c2e180910e4e084c199813304d605ec39087230f2e02d46b585650dd211cc12081d110fa05fc0f583c9021600ea07fc25f14aa0e8426540f78b8a0b5c18185d881eb0cdc28784e281e300cc263837a81d311c421f402584320092073c317043902063d780810266250a072c819126e0c0448440e39016036a035c1330c2e096417f867300d61ed42cd8a32819f18d40744011849e0c42000c0010021006e000801a8197000422840c98002092a062c00105a1030e00080e6817f00046c740b980022ea2058c001047902ae000821e809b000402640a38002227204cc0011bf9025600087a6812700043e140898002374a043c0011bb5021600081d480f7000414f4079800201e203ac0010955019e0008d5880cb00046ab4053800216c201fc68d085d00f63a4845e8073090c068403184be0a9a017c33106e500ae2fd865280470aec225400d88160e2a005c5bb0865001e16281aa8007186c1da40018002000c02c84cd0016000e0018ca3000e000c38b81d6800f0034001802f000e04b4000859f1946175c2ec82cb01c607bc5e6400d800600042a285470046000c5fc800700ce00ac0a1814115f629240378031001a2fc2018c00300021754699837f16fa02ac0f380b103b900361e8800c8057000c0008d3306fe16f41048030801b0ffc05984610ea1001e00180e5000e00042a285470545001e0158007000600042648839118e003401c8bf708d234ac05f40398002019c1fe807a8057000c00380010a8a151c463800d00470a8c602400d80020dfa003c0010a8e151415180070006301438b8aa903ad001e001800100ce0e542a38549001a0fdc20a884b0baa34cc2de83bf023200ac047803713b226d4011838500a60ebc00383991641008e5ef8643171d003600180011a66328c047848d00062fe43218b968007000c0008059099a000c005c00102c2011c02185450a8e08ac42783e704e9000e2fb800b02a219dc0058151029e003400080031ad2175400083cf0871000e005814f0c0a17dc30180030071002e006800b0046052c01e80fd09d2060c0c082f68073076c0518500801b00342d48023046100360a5800b8bee002c33b8003001a167c3418001049e) (ReplayFast.packedGroup 6 0x122420280b304fa0f6401e86a7110e35b401480711c9900f603488968027277c4918009000626b41ef87690aa2070c2a7802d04b218742a6853f0cbe11bc278856b1c621cac09a813700d200f424b8493070e004c24487570eaa1cfc3dd8a9700aa02cc6b688970d6500f603489230012000c4d687691c6204dc09a82590c3a14fc32f846f0e5615ac27883df0aa2070c2a7802d0a9a00f4009848907ae1d5c3aa873f0f762a5c02a80b31ada225c35b87290d320e1c2118567076d00f6491800904b2000c2a78551135a1da42b5861d0a7e197c237872b00d2394427883df0a9a18ec01e84050e7e1ef4027403d80120f644918003038a00b430e854d007a00e43aa87bb009f0154509403d89861d7c3ba851b08b2013a001c003042623bc01e80030b3616444918259001218744ef853f0cbe11bc1cb84f103c60cf40f489bd0e56022c3c184930c761d043ac8405007202cc04383a88007000c237800a8007248c12c861d0a7e197c01e80030e5500f6491877d007a0cf44ef405589ea0bfc086403d934200f403489b2807b096417f80548007248c12c80091a76000c03489b305fe01ac17040038ed2002429f865f07be16d435289df072e13c419e81e9137a3944001878307b2124c3a08405016610a401e406b864a096416d861d099e268403489b30b66099403582ff0ce622e43dd871304fe18f44d880af020e257a02dc50913c1013e43f8dee8013277c4d6846f1246187429f865f07be13c40f9813b0b1a013c004877d0f060f543b487591c6207d401c806f01c2016c3b286e5017a142424984dd0271016e05986b9005100e623784f1072e07d408a8488800f016c01984c70c9a001c63e80388117186c7318488810f037c3b0407b80c62f32002c25500810006002800080b700140784025800a009202cc0050159015e0028344809300140d94047800a0a2a022c0050321010e00280f2808300141ad4039800a0cea01ac00506a100c600282688047001410d4017800a0bca00ac00505b9004600282d4801b00141634007852200160058005006e229443d8617000e213c236800d0022017428a802310d616e42a086331bea00c440488070fed00460908004800f0114008830d00220034335833f0016216c1c4846f002a017401a80070f8e362c68e87a907b6022c41e4007801a19f43358113004621ac002805900ae010c06d8325000d00560218011000a01040d781968023011c25d8005007200540d7800d0cfa044c00580110a06005c29b885b060e20c41cf870f028d011e0028015001a19f40238043027a28ac0894045802a21ea01cc039000a003433e8059008e010c266813d150a044a01cc0110072011402e40118022015c28e84a308d101160068005114a0104021867d01720c1c29b40398202001200ac00502ba2a12002c821008a01640088039179a005400680410086017419880050a06036c3e38d8b0016012427f84fd106215ac42d40499c360052022c11b10d500e608d886b007200c401b4039801a18c400a8d910082010c40488210fee0bec3f283770a060e4422181968047011c0534015801a099c43d400d801a00da009c5b500f500360088057008e0104009800d002a11a4431888103621e74281887b00a2011c053886b10b620c4433805b001500560068013110202343a3848b002a04640ab80310599005620d85af12ed003600880170746003444086650b8e02ec0558de28027220470f801300460054245834309de004c0088057099e140420686650b8e014c01c841100b206dc0aa82cd05d2019a01cc7470422140c245832505f20bb401c87db109220fc1ba880e80732024381805c802b133c18385008027004402b8013002e13f43d884691b8a116c23f80148047011c02080230362216a011c01100ae11a427d885a802b19943108a63010e122a008c0150916004200ac0150022008c1a1814e80470044174801500460d0c43588210fca042c2e385bb05fa3a0c018805d0fee024412c803900e9004600a804511021a3441084250b4a0042022c0150cd6044a00ac045006d0046354824f062e24741168015059e00440d7814900910116054887a8063011402180308047008c41e405b872e011c02284f30276341c2b48ce48047050402d8041008e1e1c1f780a900460c1c053832502460aa4435888110b621ec41880e3109d008e02080470f0e0fbc0118583060e0ae42948343104221ec04e82fd0217279c404405b8282011c020883d00460c1c3c3857707de016c0a5812b0286042a0a5c14b10f6053e04786911041052e1a1811280b7010402385c9004619f40898047008a016c09585750b11050e02d82e90b1218a20a0c0470082140c225883c82570c8c6a241238a020122090c1af020100c615f80308237011c02285c50ae904061a0845681f3187c73b40e58b8e0252064c5c101f10006333800101910356072895705f6266205ac0e51251026e23781be80f711bc1ef881480bb01a408d88a31136026c02e88cd0202048445680b5113e00dc033c1cf0cca122c3a382bf04be0f3452a807b00ce0a9c06a84ca816b234417e803700161f6412c8a710e3e39e4462874706a22e2429780b51196091c464412181360d0c245809a8203369c04d405d8136172c534889b11a2046c4518101116a06b42db805d0242))) (q (q (ReplayFast.packedGroup 6 0x1404480bf1296252400584d1127d0066332805d000a1d1c03389e70a0614a400c80890086006c49c80bf0102252200dc463077a024c06183e51322088c3cc84168033279c033848b064a1d1c2818035000a01741a780b500160024277881d01590026004801904b201cc47a83690139006646c80971516246a004c8f701462a2c4f9400593ce122c02987470f560084293805d0012171c3328037006a194c10a81cf016a002c002801f004a011400d801907f601fc0a8814d035203bc1b2848100de326a012c05d0bba00e41fd82b50351007e3a3851f00a6001400585230042002401b86570afe1eac32981cf016a15dc10a80350c6e0c9429385030b8e030400d85dd08aa018c670803d00b6047415084ef003e03340de8025017a25641f68984804b00941b18365089900960128367199e33443798c6e804b31d465d8ce91222339a00dc5c70cca006c11480e90161006e332815902aa03a406540058f561d1c291852700f6001408f8048800b1eac3a385270a4601ec28f8037006a00840048657001615fc1e182150082199400d805d09d600a41a38005008d006e0048747004200dc10a85230a3e195c2bf83c3005a00ac020866501d2051406e8095004a006a04ac7ab0e8e149c291807b01a1010601080090081014e0108009106601062d6803680431eac3a385230a4e171c010879b1c121772010c9e7001200dc52a85c70e8e149c3428053001602d4164803505360174020807f01da054405b814d004203bc08283a507f612040378c9b1856058c646406f80de05a406f406f9816312c6a08c3a80a70b7c07e85dc808f011c029806f0906329c660816f18ad01be6528c5502de32fa029cc1918c605bc6344047834e011c243848118360e6c63f404782ea12146328c1d02de31aa020c04700821112023c037006a1d1c293805d008e0fec1d2896b008213aa023c7470a4e017413c800b090e03bc020c03701d21d1c26f848b0a4e017400485c70cca29544f38297016a03142ec80b100fd00c604a830f00a500262e386651d0a08ec69e87ab0dd60af400480e507d200c42ec8629008e045c11181548063171c74284c90f561bac69e82bd0012010409484fb088900262e38e85099226dc69e84691322171c7428d3d099226dc2348035074e0f0c01685dd0b8e3a1426487ab0dd634f415e8747047619942eb806f00820024094803100a6138411440df82de32ca01ec939127e251c01e894c805300a421d8346818f031c04b40d9803a261c2bf80f711c9031e063890e81af16dc16140d58d1a23f204fc133013d034e285817081870f94061400d86160032022c24f0089032619c80c8805b0fcc016409f8bc60b942c881d28103027c040404b817e012a038c2bf00e1033e04d8078805300a43cd407f80fe095c1e940c194aa158a04dc089013a026c03b40bf8182383405f40c181820c04063c68d1245030605f82f9157102fe34680bf05fa254a035c04d01fe01aa05fc691027e019c0474043817e183402140bf8c32185448340bd831a023a024c5c7009102e64ac89ad0d1a01f205bc12701ad011e094804680d301a4256402f80d200ba05ac06902d502ce03484a8815f01a411a40ad80d2223a055c0690cb102a6034864a814f01a42fa40a380d22812050c0691315027603489f8813301a443a409780d22482046c0691415022e0348a12811301a44a8408780d227aa041c069126901f603489aa80f301a44e2407780d223ea002c125000901c61698695069a356a036c2bf01d601b200bc0690a2a27aa006c00d0f26138400b406f8c8e0222036c31d05a501ae33381cf009a01f45e44067839e387c05b806680b71a540ab4055866e04cc0be404f8c5e11c4725805a8073030401c404980b21772022cdc30145010e01a808e803b0074127804f01ce01240da85df07e2167405f8468807b0f7406740398142172403c40319a1e086401882a6805b11ec1c94029888e0262002c0051b69001e26380fb096d00161b88379018e094c01b8029005a0a9408f80050cae001c0d780d8805b37dc053812d052500a601585fb008a1942009c17704f500260978042800712840018009047e000c4ef80290072248c5098953131a16cc19588fc8013000c01c800313be00a400480130a9a100c50985b30ce60be4250808d005a06bc12780d28027284c23787b5124634ec3dd87130f7a025c29f85b3002612840468941010600f40e088f11b8e16ac4b6403d894225042aa82050c7a272c4788dc7021225b2009c7bd0942135c4a9400993be00a40048013117e04cc2508940802700f44ef8029099e3a2c00187ad0d421efc0098431009f25dc12780e700920fc201ec003007313fc4318430805313bc279843110c6284a009c013094200b2004c4cf0a6e3a2c4ef80030a9a331427f84a1001200a4016c0d5016900a62678e8b14421a843df8013851a284a004c34f011a30344bb8317049e0a0c03b8cbd052a30fc0368cb88007277c21880030026248c23784f10f2617ec30e8397001200a440b848880530c2c10b84f107be38cc3ab40038006254a009c003094224f2001c0091246187426780030a9e004c3da8029134201a44d9826505fe19ca014c0130f6a1d4c39e80090006154449181c50a9e00b412c861d0a9a0f7c02a89df08de13c454b81f50072) (ReplayFast.packedGroup 5 0xb6c00f803b018e1c7c12c80218512002a003c0050116170410982db0afe0f3401d87211ad60182001c0050d1a27ec0058005000e171400189c711fa02fc279824700ae281a003c0050006271c02f88fd017e2834003800b09e6091c50380510176160c081819b0e8607f425b803306de103c2098028800700142e48057140e000c00fc1cf057e0f341d680208013001400f802f0012254a017c63704de006200fc637003209bc498401b803e006c011c4a11261006e00d801f0942002200fc01b003e008c3468087015e01dc319837700da025a011c2db00da02d200fc00505b60bac050897912fe239431985070b821a043e3871d014a01b4487401b801600144fd808b13da263405484a112a601b44918003140e02ec0e0801b141a171402b401b84b2185c2798471017e150431a872b0f221c441a982048033023c00c84a10016001402e801b011627ec01c898c8037006c03680228037001402e809d010e022401780550266025c0dd807105f21d7200cc00500ba023c005801900360274050801f094200c4046856d019d00c6044813301420cc423780f50c62036c01580d30f8e01e46c5881d09de0ec200dc01b0942008e02e80b5007e119200dc05d0046119401f84f30a1e1a3417c893106da0cdc09989850bd21df40184019800a002c02e808b13f6263402584a112a500263468088800b00143d5801b006a02841398018800b001401b874709161eac00d8503064a09cc02e84a100ce002405a897f00d2027c49840358e8e14a400dc01b091500b62bf86248037001433283490696002401b874700ce14cc00d802b006a25fc05080b5005900d63a3850300ce00d40028083125e240c496893300861ebc087892a8077025c1e58088802f005c02e40398096254a018c3cd0aee3894520402d921e017409984f50c320bbc06b85030f6a1da469d82e3064a3732015c07d00560d3c05c8005005602fc00589a3006e1d1c01a8503041a08e44cd8e03001100ae016802b135900b63d58958805701f433e80b9003a0672014c05905310096333803080430afc12f806d039a07943fd401187d2004200fc0ab011500260048036803300240478691003e001400c805d013a01e4042846b037e01da00fc00500ba006433082db00120d3c04780b5003e027404b807901322f7412c86130e3e1c8c350804f007601da00cc019003f0024122401993ce0222004c019000a1d1c24583250a0600d402e806713ce007c00480790136002a004c203017e00142e3800b0012012c059866d1376246c4f985c3012209646e380750e3e090c1b187130bb20a042bb8487089d007e3a38503006a)) (q (ReplayFast.packedGroup 4 0x36bc6b587cf0d16023c0038965134e34ac01584ef0261001e28b80db01b100061378005001223944988213131a002c4c386310a82170405080030002259400380b5121e02941bb87210a060684709802a800f000c00480070701002e0048381000617140088001005900260028003001a002c004800f0b8a0044000802d095d004627d8010801f00140074009800a002c0068009001f1a345064009800a005c02e832d001a000c3468009069a0064002800f000e12ba007c0050b8a248c2578991004e003c2bf825100b20a5400a81b9004a08840094019800a171402b84ae801317140044017800a0354006400b800a003406a84a10006003400b8d29094600ac00580050b6e150405f81110d1a1ed44a982af138d00062928000802f0014006865b0942005c346895313da248c12c8dc70e3e03e4005401780da00da006c4a1000a12bc0458077065e170400180890426001c01d87211b5e35ac3e78061011a18c406d800d00ba005c0ff8d2900f1003628181fb0002029a004c00d00c9001e026806c8007001425780050c6e006400d800905b60bac001897f131a23942e0801f016a243c12c838f0e421c7c6b580d90a8218c40104003800a002416d82eb003618dc00c8003013a01dc003800501160234318854100ee0b6c17580050426) (ReplayFast.packedGroup 2 0x1003a00da000c005095e00140048007121e00040018e0d069a01aa003c005001223944c6800100ba001c4bc80c90f8e1c7419c80a114e2008a003c003009a0014004898d11ca000402e83390b820284001890f094224c410980a50e42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24586 : (runProg 6 (evenMask 217) (s24586,get4 s24586 0) p24586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h86 h87 h91 h100 h106 h112 h120 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24586 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4312,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R Z5838 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z6690,Z1939,Z1939⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z4672 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1311,Z6081,Z1311,Z1311⟩,⟨Z2147,Z7158,Z2147,Z2147⟩,Z3237⟩,⟨⟨(R u91 Z535 91),(R Z5312 u87 87),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1513,(R Z6286 u77 77),Z1513,Z1513⟩,⟨(R (R Z2395 u106 106) u112 112),Z7761,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3538⟩,⟨⟨Z736,Z5630,Z736,Z736⟩,⟨(R Z1657 u128 128),Z6482,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u120 Z2699 120),Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4444 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1104 86),Z5956,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1978,Z6902,Z1978,Z1978⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z332 u87 87),Z4946,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u91 Z1384 91),Z6128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2217,Z7253,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R u68 Z580 68),(R (R Z5401 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),Z6330,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2440,Z3594⟩,⟨⟨Z766,(R Z5671 u106 106),Z766,Z766⟩,⟨(R Z1761 u100 100),Z6538,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u117 Z2743 117),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4550,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,Z6004,Z1155,Z1155⟩,⟨Z2012,Z6932,Z2012,Z2012⟩,(R u64 Z3070 64)⟩,⟨⟨(R u68 Z367 68),(R Z5013 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1425 91),Z6182,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2264 u48 48),(R Z7373 u77 77),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3385⟩,⟨⟨(R u78 Z689 78),Z5541,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1585 91),Z6386,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3677⟩,⟨⟨Z864,(R (R Z5733 u48 48) u112 112),Z864,Z864⟩,⟨(R Z1815 u100 100),Z6582,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u53 Z2821 53),Z3879⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4648,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7038,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z450,(R Z5236 u87 87),Z450,Z450⟩,⟨Z1469,(R Z6236 u77 77),Z1469,Z1469⟩,⟨Z2323,Z7589,Z2323,Z2323⟩,Z3443⟩,⟨⟨Z706,Z5599,Z706,Z706⟩,⟨Z1623,Z6438,Z1623,Z1623⟩,(R Z2608 u118 118),Z3726⟩,⟨⟨(R u91 Z952 91),(R (R Z5789 u48 48) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1883 53),Z6636,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2916 57),(R Z4204 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4396 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5844 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,Z6717,Z1949,Z1949⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4688,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1328,Z6086,Z1328,Z1328⟩,⟨Z2157,(R Z7178 u77 77),Z2157,Z2157⟩,(R Z3263 u123 123)⟩,⟨⟨(R u4 Z548 4),Z5339,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),Z6304,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2414,Z7804,Z2414,Z2414⟩,Z3546⟩,⟨⟨Z740,(R (R Z5635 u48 48) u112 112),Z740,Z740⟩,⟨(R u65 Z1689 65),Z6496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2716 u100 100),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4464,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1116 86),Z5970,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1985,Z6909,Z1985,Z1985⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z339 4),(R Z4981 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6142,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2224,Z7283,Z2224,Z2224⟩,Z3352⟩,⟨⟨(R u68 Z587 68),Z5417,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1556,Z6338,Z1556,Z1556⟩,Z2444,Z3620⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5690 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,(R u117 Z2748 117),Z3854⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4584 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1207 u56 56),Z6014,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2024,Z6938,Z2024,Z2024⟩,Z3093⟩,⟨⟨(R u68 Z378 68),(R (R Z5029 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1430 91),Z6202,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7411,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3412⟩,⟨⟨(R u78 Z693 78),(R (R Z5559 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1592 91),Z6404,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3689⟩,⟨⟨(R Z887 u22 22),Z5738,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1825 4),Z6604,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2835 117) 120),Z3883⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z4654 u48 48) u112 112),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6060,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7060 u77 77),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z472 78),(R Z5244 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,(R Z6253 u77 77),Z1473,Z1473⟩,⟨(R Z2345 u77 77),Z7638,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3465⟩,⟨⟨Z710,Z5605,Z710,Z710⟩,⟨Z1634,Z6452,Z1634,Z1634⟩,Z2623,Z3733⟩,⟨⟨(R u4 Z973 4),(R (R Z5799 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z6644,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2921 57),(R Z4250 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4418,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5851 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1965,Z6848,Z1965,Z1965⟩,(R u57 Z2949 57)⟩,⟨⟨Z301,Z4706,Z301,Z301⟩,⟨Z1338,Z6094,Z1338,Z1338⟩,⟨Z2194,(R Z7185 u77 77),Z2194,Z2194⟩,(R u64 Z3277 64)⟩,⟨⟨(R u4 Z557 4),Z5346,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u86 Z1537 86),Z6312,(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2418,Z3563⟩,⟨⟨Z750,Z5641,Z750,Z750⟩,⟨(R u65 Z1700 65),Z6508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2725 53),Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4488 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5982,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z2001,(R Z6917 u77 77),Z2001,Z2001⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z346 4),Z4990,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1410,Z6158,Z1410,Z1410⟩,⟨(R Z2236 u123 123),(R Z7299 u77 77),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3359⟩,⟨⟨Z613,(R (R Z5514 u48 48) u112 112),Z613,Z613⟩,⟨Z1563,Z6358,Z1563,Z1563⟩,(R Z2448 u112 112),Z3641⟩,⟨⟨Z790,Z5706,Z790,Z790⟩,⟨Z1787,Z6553,Z1787,Z1787⟩,(R (R u117 Z2752 117) u118 118),Z3866⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4600,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z6030,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨Z2028,Z6987,Z2028,Z2028⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5040 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1435,Z6214,Z1435,Z1435⟩,⟨Z2299,Z7439,Z2299,Z2299⟩,Z3420⟩,⟨⟨(R u78 Z697 78),(R (R Z5570 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1609,Z6412,Z1609,Z1609⟩,Z2576,Z3696⟩,⟨⟨(R u86 Z903 86),(R Z5755 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),Z6612,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2892 120),Z3890⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4663 u48 48) u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1288,Z6068,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z7078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z514 u27 27),(R Z5267 u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1496 u77 77),(R Z6266 u77 77),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2353,Z7695,Z2353,Z2353⟩,Z3471⟩,⟨⟨Z718,(R Z5612 u106 106),Z718,Z718⟩,⟨Z1640,Z6462,Z1640,Z1640⟩,(R Z2660 u123 123),Z3739⟩,⟨⟨(R u4 Z982 4),Z5816,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z6658,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2928 57),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4430 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5862,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1974 u118 118),Z6893,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2953 57)⟩,⟨⟨Z322,Z4732,Z322,Z322⟩,⟨(R u91 Z1372 91),Z6114,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2207,Z7194,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u4 Z564 4),(R Z5376 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1541 86),Z6322,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R Z2423 u48 48),Z3586⟩,⟨⟨(R Z754 u77 77),Z5652,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1734,Z6520,Z1734,Z1734⟩,(R u53 Z2732 53),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4520,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,Z5990,Z1137,Z1137⟩,⟨Z2005,(R Z6924 u77 77),Z2005,Z2005⟩,(R u64 Z3057 64)⟩,⟨⟨(R u4 Z353 4),Z5001,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1421 91),(R Z6172 u77 77),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2241 u123 123),(R Z7329 u77 77),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3376⟩,⟨⟨(R Z620 u14 14),(R (R Z5525 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1573,Z6370,Z1573,Z1573⟩,(R Z2452 u112 112),Z3649⟩,⟨⟨(R u1 Z814 1),Z5723,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6570,Z1802,Z1802⟩,(R u53 Z2817 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4622 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),(R Z6040 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2034,Z7027,Z2034,Z2034⟩,Z3105⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1446,Z6222,Z1446,Z1446⟩,⟨Z2319,Z7464,Z2319,Z2319⟩,Z3427⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R (R Z5591 u48 48) u112 112),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u64 Z1619 64),Z6426,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2600,Z3713⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5769 u48 48) u106 106) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z6620,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4667 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,Z6074,Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z7124,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u91 Z525 91),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1500,(R Z6276 u77 77),Z1500,Z1500⟩,⟨Z2382,Z7743,Z2382,Z2382⟩,Z3493⟩,⟨⟨Z728,(R (R Z5618 u48 48) u112 112),Z728,Z728⟩,⟨Z1649,Z6470,Z1649,Z1649⟩,Z2668,Z3757⟩,⟨⟨(R u4 Z989 4),(R (R Z5821 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z6674,Z1929,Z1929⟩,(R u121 Z2933 121),Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4370,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z5840 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z6692,Z1942,Z1942⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4674,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1313,Z6082,Z1313,Z1313⟩,⟨Z2149,(R Z7173 u77 77),Z2149,Z2149⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u91 Z538 91),Z5327,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u86 Z1528 86),Z6294,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2401,Z7763,Z2401,Z2401⟩,Z3540⟩,⟨⟨Z737,Z5631,Z737,Z737⟩,⟨(R Z1658 u128 128),Z6484,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u120 Z2703 120),Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),Z5958,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1982,Z6905,Z1982,Z1982⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z333 u87 87),(R (R Z4972 u48 48) u112 112),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6130,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2219,Z7255,Z2219,Z2219⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R (R Z5402 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6332,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,Z2441,Z3595⟩,⟨⟨(R Z779 u14 14),(R (R Z5680 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6542,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u117 Z2744 117),Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4552,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z6006,Z1182,Z1182⟩,⟨Z2014,Z6934,Z2014,Z2014⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5014 u48 48) u106 106) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1426 91),Z6186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2267 u48 48),(R Z7388 u77 77),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3386⟩,⟨⟨(R u78 Z690 78),(R Z5542 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1586 91),Z6390,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u53 Z2524 53) 57),Z3683⟩,⟨⟨Z873,(R (R Z5735 u48 48) u112 112),Z873,Z873⟩,⟨(R Z1816 u100 100),Z6592,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u53 Z2822 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4649 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z6052,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2059 120),Z7045,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z461 u14 14),(R Z5238 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1470,(R Z6238 u77 77),Z1470,Z1470⟩,⟨Z2332,Z7593,Z2332,Z2332⟩,Z3445⟩,⟨⟨Z707,Z5600,Z707,Z707⟩,⟨(R u64 Z1624 64),Z6440,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R Z2611 u118 118),Z3727⟩,⟨⟨(R u91 Z958 91),Z5794,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),Z6638,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57),(R (R (R Z4226 u48 48) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4398,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,Z2946⟩,⟨⟨(R u78 Z269 78),Z4690,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1335,Z6088,Z1335,Z1335⟩,⟨Z2159,(R Z7180 u77 77),Z2159,Z2159⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z551 4),Z5340,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6306,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2415,Z7827,Z2415,Z2415⟩,Z3547⟩,⟨⟨Z741,(R (R Z5636 u48 48) u112 112),Z741,Z741⟩,⟨(R u65 Z1692 65),Z6500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2721 53),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4466,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1119 86),Z5972,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1986,Z6912,Z1986,Z1986⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z340 4),Z4983,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6146,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2226,(R Z7295 u77 77),Z2226,Z2226⟩,Z3353⟩,⟨⟨(R u68 Z589 68),(R Z5511 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1557,Z6340,Z1557,Z1557⟩,Z2445,Z3621⟩,⟨⟨(R Z783 u48 48),(R (R Z5691 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1770,Z6549,Z1770,Z1770⟩,(R u117 Z2749 117),Z3859⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4586 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1208 u22 22) u56 56),Z6018,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2025,Z6941,Z2025,Z2025⟩,Z3094⟩,⟨⟨(R u68 Z379 68),(R (R Z5036 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1431,Z6206,Z1431,Z1431⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z7418,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3413⟩,⟨⟨(R u78 Z694 78),(R (R Z5566 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u91 Z1598 91),Z6406,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3690⟩,⟨⟨Z888,Z5751,Z888,Z888⟩,⟨(R u4 Z1827 4),Z6606,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2843 117),Z3884⟩⟩,⟨⟨⟨Z175,(R (R Z4656 u48 48) u112 112),Z175,Z175⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6061,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R Z7064 u77 77),Z2083,Z2083⟩,Z3158⟩,⟨⟨(R u78 Z478 78),(R Z5245 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1474,(R Z6254 u77 77),Z1474,Z1474⟩,⟨(R Z2346 u77 77),Z7688,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3467⟩,⟨⟨Z712,Z5606,Z712,Z712⟩,⟨Z1635,Z6454,Z1635,Z1635⟩,Z2634,Z3735⟩,⟨⟨(R u4 Z976 4),(R (R Z5800 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z6646,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2922 57),(R Z4252 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z6884,Z1968,Z1968⟩,(R u57 Z2950 57)⟩,⟨⟨Z302,Z4708,Z302,Z302⟩,⟨Z1339,Z6102,Z1339,Z1339⟩,⟨Z2195,Z7190,Z2195,Z2195⟩,(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩,⟨⟨(R u4 Z560 4),Z5351,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1538 78),Z6314,(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2419,Z3566⟩,⟨⟨Z751,Z5642,Z751,Z751⟩,⟨Z1706,Z6512,Z1706,Z1706⟩,(R u53 Z2728 53),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4490,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5984,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2002,(R Z6920 u77 77),Z2002,Z2002⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z347 4),Z4991,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u27 27),Z6160,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2238 u123 123),(R Z7302 u77 77),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3372⟩,⟨⟨Z615,Z5515,Z615,Z615⟩,⟨Z1567,Z6360,Z1567,Z1567⟩,(R Z2449 u112 112),Z3644⟩,⟨⟨(R u78 Z796 78),Z5707,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1788,Z6554,Z1788,Z1788⟩,(R u53 Z2758 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4616,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u120 Z1226 120),Z6034,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z2029,Z6996,Z2029,Z2029⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5041 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1436,Z6216,Z1436,Z1436⟩,⟨Z2306,Z7440,Z2306,Z2306⟩,Z3422⟩,⟨⟨(R u78 Z698 78),(R (R Z5571 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u64 Z1613 64),Z6416,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2581,Z3707⟩,⟨⟨(R u86 Z908 86),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),Z6614,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2895 120),Z3923⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4664 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1291,Z6069,Z1291,Z1291⟩,⟨(R u57 Z2102 57),Z7086,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3183⟩,⟨⟨Z515,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z515,Z515⟩,⟨(R Z1497 u77 77),(R Z6270 u77 77),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2354,Z7733,Z2354,Z2354⟩,Z3472⟩,⟨⟨Z719,(R Z5614 u106 106),Z719,Z719⟩,⟨Z1643,Z6464,Z1643,Z1643⟩,(R Z2661 u123 123),Z3741⟩,⟨⟨(R u4 Z984 4),(R (R Z5817 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6660,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2929 57),(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4436,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5868,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u118 118),Z6896,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z328 u87 87),(R (R (R Z4930 u48 48) u87 87) u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u91 Z1373 91),Z6118,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2210,Z7197,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R u4 Z566 4),(R (R Z5390 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1542 78),Z6324,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R Z2426 u48 48),Z3589⟩,⟨⟨(R Z755 u77 77),(R (R Z5656 u48 48) u112 112),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1736,Z6522,Z1736,Z1736⟩,(R u53 Z2735 53),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4524,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,Z5994,Z1146,Z1146⟩,⟨Z2007,(R Z6927 u77 77),Z2007,Z2007⟩,Z3060⟩,⟨⟨(R u68 Z361 68),(R (R Z5005 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1422 91),Z6174,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2242,(R Z7332 u77 77),Z2242,Z2242⟩,Z3380⟩,⟨⟨(R Z621 u14 14),Z5530,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1580 91),Z6374,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2453,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R Z5725 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z6578,Z1808,Z1808⟩,(R u53 Z2818 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4624 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1253 57),Z6042,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2052 u48 48),Z7028,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z428 65),(R Z5223 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6224,Z1447,Z1447⟩,⟨Z2320,Z7481,Z2320,Z2320⟩,Z3428⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z5595,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1620,Z6428,Z1620,Z1620⟩,Z2601,Z3719⟩,⟨⟨Z940,(R (R (R Z5771 u48 48) u106 106) u112 112),Z940,Z940⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,(R u120 (R Z2908 u118 118) 120),Z4116⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z4668 u48 48) u112 112),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1302,Z6076,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z7128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3209 u118 118)⟩,⟨⟨Z526,(R (R (R Z5296 u48 48) u87 87) u112 112),Z526,Z526⟩,⟨Z1501,(R Z6278 u77 77),Z1501,Z1501⟩,⟨(R u78 Z2383 78),Z7744,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3495⟩,⟨⟨Z729,Z5623,Z729,Z729⟩,⟨(R Z1654 u128 128),Z6474,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2691 u56 56),Z3763⟩,⟨⟨(R u4 Z990 4),(R (R Z5822 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1933,Z6676,Z1933,Z1933⟩,(R u121 Z2934 121),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R Z5841 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z6694,Z1945,Z1945⟩,(R u121 Z2943 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4676,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1325,Z6084,Z1325,Z1325⟩,⟨Z2151,(R Z7176 u77 77),Z2151,Z2151⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z541,(R (R Z5333 u48 48) u112 112),Z541,Z541⟩,⟨(R u78 Z1529 78),Z6298,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2412,Z7764,Z2412,Z2412⟩,Z3542⟩,⟨⟨Z738,(R (R Z5632 u48 48) u112 112),Z738,Z738⟩,⟨(R u1 Z1663 1),Z6486,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2707,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1113 86),Z5962,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1983,Z6906,Z1983,Z1983⟩,(R u121 Z2976 121)⟩,⟨⟨Z334,Z4977,Z334,Z334⟩,⟨(R (R u91 Z1390 91) u123 123),Z6134,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2220,Z7267,Z2220,Z2220⟩,Z3341⟩,⟨⟨(R u68 Z583 68),Z5403,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,Z6334,Z1553,Z1553⟩,Z2442,Z3596⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5686,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1763 u106 106),Z6544,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2745 117),Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1187,Z6008,Z1187,Z1187⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,Z3076⟩,⟨⟨(R u68 Z373 68),(R (R Z5022 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1427 91),Z6194,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2268 u48 48),(R Z7392 u77 77),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3388⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1589,Z6394,Z1589,Z1589⟩,(R u121 (R u117 Z2538 117) 121),Z3684⟩,⟨⟨Z879,(R (R Z5736 u48 48) u112 112),Z879,Z879⟩,⟨Z1817,Z6594,Z1817,Z1817⟩,(R u120 (R u117 Z2833 117) 120),Z3881⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4650 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z6054,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2066 120),Z7049,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5240 u48 48) u87 87) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1471,(R Z6242 u77 77),Z1471,Z1471⟩,⟨Z2342,Z7608,Z2342,Z2342⟩,Z3446⟩,⟨⟨Z708,(R (R Z5601 u48 48) u112 112),Z708,Z708⟩,⟨(R u64 Z1625 64),Z6442,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2613,Z3729⟩,⟨⟨(R Z966 u87 87),(R (R Z5796 u48 48) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1900 117),Z6640,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2918 57),(R (R (R Z4228 u48 48) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4400,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5846 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,(R Z6776 u77 77),Z1952,Z1952⟩,(R u57 Z2947 57)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4692,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1336,Z6090,Z1336,Z1336⟩,⟨Z2161,(R Z7183 u77 77),Z2161,Z2161⟩,(R u64 Z3268 64)⟩,⟨⟨(R u4 Z554 4),(R Z5342 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u86 Z1535 86),Z6308,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2416,Z7837,Z2416,Z2416⟩,Z3548⟩,⟨⟨Z748,(R (R Z5637 u48 48) u112 112),Z748,Z748⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2722 53),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4468,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5974,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1995,Z6913,Z1995,Z1995⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4984 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z6150,Z1394,Z1394⟩,⟨Z2228,(R Z7296 u77 77),Z2228,Z2228⟩,Z3355⟩,⟨⟨(R u68 Z590 68),Z5512,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1561,Z6342,Z1561,Z1561⟩,Z2446,Z3633⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5692 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1773,Z6550,Z1773,Z1773⟩,(R u117 Z2750 117),Z3860⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4588 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z6020,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2026,Z6942,Z2026,Z2026⟩,Z3098⟩,⟨⟨Z387,(R (R Z5037 u48 48) u112 112),Z387,Z387⟩,⟨Z1432,Z6210,Z1432,Z1432⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z7423,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,Z3417⟩,⟨⟨(R u78 Z695 78),(R (R Z5567 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1603 u87 87),Z6408,(R Z1603 u87 87),(R Z1603 u87 87)⟩,Z2560,Z3691⟩,⟨⟨(R u86 Z895 86),Z5752,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1828 4),Z6608,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),Z3885⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4661 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),Z6062,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z7070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5251 u48 48) u87 87) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1475,(R Z6258 u77 77),Z1475,Z1475⟩,⟨(R Z2347 u77 77),Z7689,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3469⟩,⟨⟨Z714,Z5607,Z714,Z714⟩,⟨Z1637,Z6456,Z1637,Z1637⟩,Z2635,Z3737⟩,⟨⟨(R u4 Z978 4),(R (R Z5801 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),Z6654,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2926 57),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5854,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1971 u118 118),(R Z6885 u77 77),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2951 57)⟩,⟨⟨Z303,Z4730,Z303,Z303⟩,⟨Z1340,Z6110,Z1340,Z1340⟩,⟨Z2198,Z7191,Z2198,Z2198⟩,Z3317⟩,⟨⟨(R u4 Z561 4),(R (R Z5356 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1539,Z6316,Z1539,Z1539⟩,Z2420,Z3583⟩,⟨⟨(R Z752 u77 77),Z5645,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,(R u53 Z2729 53),Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4510,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5986,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z2003,(R Z6921 u77 77),Z2003,Z2003⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4995 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1419 u27 27),Z6162,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2239 u123 123),(R Z7303 u77 77),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3373⟩,⟨⟨Z618,Z5519,Z618,Z618⟩,⟨Z1568,Z6362,Z1568,Z1568⟩,(R Z2450 u112 112),Z3645⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1789,Z6562,Z1789,Z1789⟩,(R u53 Z2759 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4618,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u120 Z1228 120),Z6036,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2030,Z7011,Z2030,Z2030⟩,(R Z3102 u123 123)⟩,⟨⟨(R u65 Z415 65),Z5042,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1438,Z6218,Z1438,Z1438⟩,⟨Z2316,Z7445,Z2316,Z2316⟩,Z3424⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z5572,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u64 Z1616 64),Z6418,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2582,Z3710⟩,⟨⟨Z914,(R Z5762 u106 106),Z914,Z914⟩,⟨(R u4 Z1836 4),Z6616,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2904 120),Z4080⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4665 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1296,Z6070,Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z7107,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5285 u48 48) u87 87) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1498 u77 77),(R Z6272 u77 77),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2356,Z7739,Z2356,Z2356⟩,Z3488⟩,⟨⟨Z720,(R Z5615 u106 106),Z720,Z720⟩,⟨Z1644,Z6466,Z1644,Z1644⟩,(R Z2665 u123 123),Z3750⟩,⟨⟨(R u4 Z986 4),(R (R Z5818 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6664,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2931 121),(R (R Z4286 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4440,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5872,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u118 118),Z6897,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z2955 57)⟩,⟨⟨Z329,(R Z4935 u87 87),Z329,Z329⟩,⟨(R u91 Z1375 91),Z6122,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2212,Z7198,Z2212,Z2212⟩,Z3327⟩,⟨⟨(R u68 Z574 68),(R (R Z5397 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6326,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,Z2438,Z3591⟩,⟨⟨Z756,(R Z5663 u106 106),Z756,Z756⟩,⟨Z1744,Z6524,Z1744,Z1744⟩,(R u53 Z2736 53),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4528 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,Z5998,Z1151,Z1151⟩,⟨Z2008,(R Z6928 u77 77),Z2008,Z2008⟩,Z3061⟩,⟨⟨(R u68 Z365 68),Z5010,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1423 91),Z6176,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2245,(R Z7340 u77 77),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R Z622 u14 14),Z5531,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1582,Z6378,Z1582,Z1582⟩,Z2507,Z3671⟩,⟨⟨(R u65 Z843 65),Z5730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u100 100),Z6580,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u53 Z2819 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4644,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),Z6044,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7031,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5228 u48 48) u87 87) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1450,Z6226,Z1450,Z1450⟩,⟨Z2321,Z7513,Z2321,Z2321⟩,Z3430⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z5596,(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u64 Z1621 64),Z6430,(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2602,Z3721⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5772 u48 48) u106 106) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),Z6632,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R Z4198 u87 87)⟩⟩,⟨⟨⟨Z228,(R (R Z4670 u48 48) u112 112),Z228,Z228⟩,⟨Z1305,Z6078,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z7135,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1504,(R Z6282 u77 77),Z1504,Z1504⟩,⟨(R u78 Z2384 78),Z7746,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3500⟩,⟨⟨Z730,Z5624,Z730,Z730⟩,⟨(R Z1655 u128 128),Z6478,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u120 Z2693 120),Z3775⟩,⟨⟨(R u68 Z999 68),Z5823,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6677,Z1935,Z1935⟩,(R u121 Z2939 121),Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4394 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z6702,Z1948,Z1948⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z263 78),Z4686,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1326,Z6085,Z1326,Z1326⟩,⟨Z2154,(R Z7177 u77 77),Z2154,Z2154⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z546,Z5334,Z546,Z546⟩,⟨Z1530,Z6302,Z1530,Z1530⟩,⟨Z2413,Z7799,Z2413,Z2413⟩,Z3543⟩,⟨⟨Z739,(R (R Z5633 u48 48) u112 112),Z739,Z739⟩,⟨Z1680,Z6494,Z1680,Z1680⟩,(R u120 Z2710 120),Z3787⟩⟩,⟨⟨⟨Z35,Z4452,Z35,Z35⟩,⟨(R u86 Z1114 86),(R Z5966 u77 77),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1984,Z6907,Z1984,Z1984⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z335 4),Z4979,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6138,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2222,Z7268,Z2222,Z2222⟩,Z3351⟩,⟨⟨(R u68 Z586 68),Z5407,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1555,Z6336,Z1555,Z1555⟩,Z2443,Z3613⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z5687 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6546,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u117 Z2747 117),Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1203 u22 22),Z6010,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2023,Z6936,Z2023,Z2023⟩,Z3092⟩,⟨⟨(R u68 Z377 68),Z5027,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1429 91),Z6196,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,Z7399,Z2278,Z2278⟩,Z3390⟩,⟨⟨(R u78 Z692 78),(R (R Z5552 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1591 91),Z6402,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3686⟩,⟨⟨(R Z885 u22 22),(R (R Z5737 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),Z6602,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2834 117) 120),Z3882⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4652 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6058,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2072 120),(R Z7053 u77 77),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z464,(R Z5242 u87 87),Z464,Z464⟩,⟨Z1472,(R Z6246 u77 77),Z1472,Z1472⟩,⟨(R Z2344 u77 77),Z7635,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3462⟩,⟨⟨Z709,Z5603,Z709,Z709⟩,⟨(R u64 Z1626 64),Z6450,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2621,Z3732⟩,⟨⟨Z970,(R (R Z5797 u48 48) u112 112),Z970,Z970⟩,⟨(R u117 Z1903 117),Z6642,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2920 57),(R Z4248 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4416,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z5850 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z6779,Z1961,Z1961⟩,(R u57 Z2948 57)⟩,⟨⟨Z281,Z4704,Z281,Z281⟩,⟨Z1337,Z6092,Z1337,Z1337⟩,⟨Z2189,(R Z7184 u77 77),Z2189,Z2189⟩,(R u64 Z3271 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5345 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),Z6310,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2417,Z3550⟩,⟨⟨Z749,Z5638,Z749,Z749⟩,⟨(R u65 Z1698 65),Z6506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2724 53),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4476 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5978,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1998,Z6914,Z1998,Z1998⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z345 4),Z4989,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1407,Z6154,Z1407,Z1407⟩,⟨Z2233,(R Z7297 u77 77),Z2233,Z2233⟩,Z3357⟩,⟨⟨(R u68 Z592 68),Z5513,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1562,Z6350,Z1562,Z1562⟩,Z2447,Z3637⟩,⟨⟨(R u78 Z787 78),Z5696,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1782,Z6552,Z1782,Z1782⟩,(R u117 Z2751 117),Z3861⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4596 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z6022,(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,⟨Z2027,Z6943,Z2027,Z2027⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z5039 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1433,Z6212,Z1433,Z1433⟩,⟨Z2295,Z7436,Z2295,Z2295⟩,Z3418⟩,⟨⟨(R u78 Z696 78),(R (R Z5569 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1606,Z6410,Z1606,Z1606⟩,Z2573,Z3692⟩,⟨⟨(R u86 Z901 86),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),Z6610,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2846 117),Z3886⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4662 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),Z6064,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z7071,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3173 64)⟩,⟨⟨Z493,(R Z5257 u87 87),Z493,Z493⟩,⟨Z1495,(R Z6262 u77 77),Z1495,Z1495⟩,⟨Z2348,Z7692,Z2348,Z2348⟩,Z3470⟩,⟨⟨Z716,(R (R (R Z5610 u48 48) u106 106) u112 112),Z716,Z716⟩,⟨Z1638,Z6460,Z1638,Z1638⟩,Z2658,Z3738⟩,⟨⟨(R u4 Z980 4),Z5802,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),Z6656,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2927 57),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4428,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5855,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1973 u118 118),Z6886,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2952 57)⟩,⟨⟨Z306,Z4731,Z306,Z306⟩,⟨(R u91 Z1368 91),Z6112,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2206,Z7192,Z2206,Z2206⟩,Z3319⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z6318,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,Z2421,Z3585⟩,⟨⟨(R Z753 u77 77),Z5646,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1729,Z6518,Z1729,Z1729⟩,(R u53 Z2731 53),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4512,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,Z5988,Z1135,Z1135⟩,⟨Z2004,(R Z6922 u77 77),Z2004,Z2004⟩,Z3052⟩,⟨⟨(R u4 Z352 4),Z4996,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1420,(R Z6170 u77 77),Z1420,Z1420⟩,⟨(R Z2240 u123 123),(R Z7304 u77 77),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3375⟩,⟨⟨Z619,Z5520,Z619,Z619⟩,⟨Z1569,Z6366,Z1569,Z1569⟩,(R Z2451 u112 112),Z3647⟩,⟨⟨(R Z809 u112 112),(R (R Z5718 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1790,Z6564,Z1790,Z1790⟩,(R u53 Z2761 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,(R Z6038 u77 77),Z1235,Z1235⟩,⟨Z2031,Z7012,Z2031,Z2031⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5049,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,Z6220,Z1439,Z1439⟩,⟨Z2318,Z7451,Z2318,Z2318⟩,Z3425⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z5586,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1617,Z6422,Z1617,Z1617⟩,Z2585,Z3712⟩,⟨⟨Z917,(R (R (R Z5768 u48 48) u106 106) u112 112),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6618,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u120 (R Z2906 u118 118) 120) u128 128),Z4092⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4666 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,Z6072,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z7119,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5292 u48 48) u87 87) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1499 u77 77),(R Z6274 u77 77),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2365,Z7741,Z2365,Z2365⟩,Z3489⟩,⟨⟨Z723,Z5617,Z723,Z723⟩,⟨Z1646,Z6468,Z1646,Z1646⟩,Z2666,Z3756⟩,⟨⟨(R u4 Z987 4),(R (R Z5820 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,(R u121 Z2932 121),(R (R Z4288 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4442 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1103 86),Z5954,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1977,(R Z6901 u77 77),Z1977,Z1977⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z330 u87 87),(R (R Z4945 u48 48) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u91 Z1379 91),Z6126,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2216,Z7199,Z2216,Z2216⟩,Z3331⟩,⟨⟨(R u68 Z577 68),(R (R Z5400 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1544 86),Z6328,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2439,Z3593⟩,⟨⟨Z758,(R (R (R Z5665 u48 48) u106 106) u112 112),Z758,Z758⟩,⟨(R (R Z1760 u100 100) u106 106),Z6526,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u117 Z2742 117),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4548,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,Z6002,Z1153,Z1153⟩,⟨Z2010,(R Z6929 u77 77),Z2010,Z2010⟩,(R u64 Z3069 64)⟩,⟨⟨(R u68 Z366 68),Z5011,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1424 91),Z6178,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2258,(R Z7372 u77 77),Z2258,Z2258⟩,Z3384⟩,⟨⟨(R Z623 u14 14),(R (R Z5535 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1583,Z6382,Z1583,Z1583⟩,(R u57 (R u53 Z2512 53) 57),Z3675⟩,⟨⟨Z859,(R (R Z5732 u48 48) u112 112),Z859,Z859⟩,⟨(R Z1814 u100 100),Z6581,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u53 Z2820 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4646,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6046,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7037 u77 77),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z440,(R Z5233 u87 87),Z440,Z440⟩,⟨Z1464,(R Z6234 u77 77),Z1464,Z1464⟩,⟨Z2322,Z7522,Z2322,Z2322⟩,Z3441⟩,⟨⟨Z705,Z5597,Z705,Z705⟩,⟨(R u64 Z1622 64),Z6434,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R Z2607 u118 118),Z3725⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5773 u48 48) u106 106) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1879 53),Z6634,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R Z4202 u87 87)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4671 u48 48) u112 112),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1310,Z6080,Z1310,Z1310⟩,⟨(R Z2131 u106 106),Z7153,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u64 Z3221 64)⟩,⟨⟨Z532,(R Z5298 u87 87),Z532,Z532⟩,⟨Z1507,(R Z6284 u77 77),Z1507,Z1507⟩,⟨(R u78 Z2394 78),Z7750,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3505⟩,⟨⟨Z731,(R (R Z5625 u48 48) u112 112),Z731,Z731⟩,⟨(R Z1656 u128 128),Z6480,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u120 Z2697 120),Z3778⟩,⟨⟨(R u68 Z1002 68),Z5837,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6682,Z1937,Z1937⟩,(R u121 Z2940 121),Z4310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24586 ok24586)
