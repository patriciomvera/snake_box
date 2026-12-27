import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33420 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244315) (lf 120958896832544) (lf 548869)) (node (lf 125906229502117) (lf 1026933973664432206) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8486529190285791756334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 9372081032898448162936) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3211601) (lf 114361826410558) (lf 1646761)) (node (lf 103915728511147) (lf 1144040758115811430) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 9298086856935755857978) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 1044959919126413348) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 16912449564) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 126457662455886) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007251) (lf 846759202713157644) (lf 2007251) (lf 2007251))) (node (node (lf 50029725442059) (lf 918833285130780677) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622809) (lf 8855401020266358947884) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520908) (lf 139654620758136) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007707) (lf 84672327663636) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3260711) (lf 101166076067876) (lf 1597579)) (node (lf 15503515811) (lf 15301910628) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 8043708256622689763380) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 9396051980) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3490145) (lf 108864805060676) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1008900880973791260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 9298122885732774887482) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 11812167728) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 131948911755269) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1080987063388209180) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401623) (lf 9150566958536455831630) (lf 5973401623) (lf 5973401623)) (node (lf 8121131061) (lf 96766418878476) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888187405) (lf 1135006070465789957) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 9372080991117006307372) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 8855473100950141190230) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 101165002326036) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 319495) (lf 3473717) (lf 12617826342) (lf 319495)) (node (lf 12416524455) (lf 17046757502) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 8265123228703135580212) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 124809334915092) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3506539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 927843783054671900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 119860458373196) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 1022425980218163268) (lf 16040714415) (lf 16040714415))) (node (node (lf 1252047976952643590) (lf 981879285692973100) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9002839869819446395028) (lf 7895990184446622285868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 125358687682646) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 127552744914956) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297054836503805968) (lf 981886979388424197) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103366442483872) (lf 8043708253324154880046) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 9150621008329054142554) (lf 843875) (lf 843875)) (node (lf 3326211) (lf 96767089967126) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335897) (lf 3547567) (lf 8560181059691454447664) (lf 335897)) (node (lf 11611234443) (lf 1008926172224684122) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 9298194940028278063156) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 1022407286104293408) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3408249) (lf 5435957263) (lf 5435957263)) (node (lf 62125695672361) (lf 963883575726948380) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 9298140910026889052236) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367650955440) (lf 2056412) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 11677319173) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 8265060173910305767468) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 136354475212896) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 101164599672846) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013838499) (lf 13691297868) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 8486466139891008454702) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 9372081019704308629600) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244303) (lf 12617728026) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 107762877497376) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144027563506122757) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 9298194936729743179822) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 1022401787203895308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812045835) (lf 3178841) (lf 13289095238) (lf 1812045835)) (node (lf 103915728511141) (lf 1144046255204073479) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 123157785346106) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980517101) (lf 124807187578918) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (node (lf 11289668610479358230546) (lf 1026938369496236060) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6107619411) (lf 139651802185806) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 84671790792716) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426366930954) (lf 12080685108) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11585104751532957909018) (lf 8855419034664868462636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944780) (lf 8486484176279750525014) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056411) (lf 87970862596116) (lf 2056411) (lf 2056411)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 16107217008) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 123157382692916) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 1022413881966198798) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143965709) (lf 3424613) (lf 127556503011396) (lf 42333143965709)) (node (lf 34637904994347) (lf 1144008871808172060) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300559) (lf 8412724206189379584058) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 138003474743352) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182728842672787832836) (lf 837764092583575557) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973740197) (lf 1080989262411497500) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 9150593980134220103758) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 120958896668684) (lf 16980582645) (lf 16980582645))) (node (node (lf 1279039888305586188) (lf 1144013270459334708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 8855247898978539700270) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 9298239994716249522262) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 12617678868) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3227961) (lf 7674674293757002055728) (lf 1368199)) (node (lf 15637749925) (lf 1008923973335646294) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 9298140896832749518900) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022413882503069718) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 1008908577555300380) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 131955086458956) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 1022435875957178438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429659287) (lf 1035922481221517356) (lf 14429659287) (lf 14429659287)) (node (lf 12416508055) (lf 8486313016404165951532) (lf 12416508055) (lf 12416508055)) (node (lf 103972048137830297584074776) (lf 138552827412566) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 81373390077966) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319065) (lf 1026922978548154426) (lf 1319065) (lf 1319065)) (node (lf 12349472928) (lf 117659421818926) (lf 12349472928) (lf 12349472928)) (node (lf 1859747) (lf 9372026973210245202010) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3162439) (lf 118759067680816) (lf 1253511)) (node (lf 12550758563) (lf 1026943867054456837) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 9298276004821570879540) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056395) (lf 124807187529760) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1035941170838618140) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573265) (lf 8855446073854818779212) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 6493893502061884063756) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 963865983540641799) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 8043708252224643252268) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 131956697071716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641238745) (lf 107761669537806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29140078370853) (lf 1026932871938015237) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 9371909855430677545006) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 9298240002412830916708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 127553684439066) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 14765260832) (lf 1204357)) (node (lf 10846892702916925472774) (lf 14362386518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 9372062977818008420398) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 124807187365900) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3359067) (lf 120960776110168) (lf 11476770955)) (node (lf 130304812916909) (lf 1144050653250650119) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 136351925076026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 102258473926661) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8486466157483194499150) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 87970325725196) (lf 2056371) (lf 2056371))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 8855446056262632734764) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523620443) (lf 9371927891819419615318) (lf 8523620443) (lf 8523620443)) (node (lf 1711436586065756268) (lf 747678906165018644) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 303109) (lf 3408175) (lf 14765293604) (lf 303109)) (node (lf 3288670245) (lf 16643981319) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 139650057355316) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 1044959917650018318) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 127556637229126) (lf 81000834017446539126980612)) (node (lf 34637770743847) (lf 837768490630152220) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 118759873077336) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 918828891043889196) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702859493557) (lf 1080990361923141660) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 9371972923417646891086) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 120955674804236) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111055) (lf 12482723845) (lf 10403111055) (lf 10403111055)) (node (lf 1135011022429913260) (lf 7896044228741662457902) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890896033) (lf 9372081014206750490710) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204511772910) (lf 107762072190996) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 335879) (lf 3391803) (lf 12617908272) (lf 335879)) (node (lf 8560118009301034123428) (lf 1080981565829988357) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 9298167918430513791028) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 138003474464790) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 1071953480082866318) (lf 927853678659469340) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843418129) (lf 8043744298613848326220) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 15235416144) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1761431) (lf 1135001673023848492) (lf 1761431) (lf 1761431)) (node (lf 101167016493206) (lf 102266124582956) (lf 101167016493206) (lf 101167016493206)) (node (lf 136903762043081) (lf 126458467762266) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089207) (lf 990879888481452046) (lf 2089207) (lf 2089207))) (node (node (lf 1843361) (lf 1116994971095728186) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 126455514972206) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 8486529217773582450784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 14765178902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3293511) (lf 120958897029176) (lf 1253509)) (node (lf 26941055131685) (lf 1080989263820882020) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 7896125300132025040954) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 1022435873407041568) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 1144027563506122780) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 9150621000632472748108) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1080959577006932014) (lf 10805780629) (lf 10805780629)) (node (lf 1515673) (lf 123156845821996) (lf 1515673) (lf 1515673)) (node (lf 1126020867820241050) (lf 131956831289446) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1121531563521933496) (lf 118756785979406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274378863047984037892) (lf 1135019265209892940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9150566940944269787182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 9372081021903331885156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 7674638256163890004000) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 7674638258362913259556) (lf 1204359)) (node (lf 11745435815) (lf 15033475168) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 8264979113515059462196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659657) (lf 1022431474018287628) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624270987) (lf 3490139) (lf 15570796648) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 927836086473162780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 8265105217603160948794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 138003474677808) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 1105948) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1080983764853276700) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 747674508118507532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983751221386) (lf 1026919677798285319) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126003273486385306) (lf 9298194935630231552044) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6107619407) (lf 9150593984532266614870) (lf 6107619407) (lf 6107619407)) (node (lf 139104664527037) (lf 96766955749396) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1351813) (lf 3326257) (lf 8560081975002093977638) (lf 1351813)) (node (lf 7046832169) (lf 16912539772) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 8855401024664405458996) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 1022405086275698708) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3359083) (lf 14765719640) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1116991671687872540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 7896134317226884448332) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 1540195) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 11543814188) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 1144046255204073500) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068054) (lf 9372062995410194464846) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523817079) (lf 108861046964236) (lf 8523817079) (lf 8523817079))) (node (node (lf 10738679950) (lf 963872580610506757) (lf 10738679950) (lf 10738679950)) (node (lf 12685090993) (lf 112161863598126) (lf 12685090993) (lf 12685090993)) (node (lf 123709823844512) (lf 9371954915616207143002) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195139) (lf 14765162516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598021) (lf 3522875) (lf 7305793455477668479024) (lf 598021)) (node (lf 3959808043) (lf 1117010364392734806) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 9150611980239078457396) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 124807187480602) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 1008918473160097820) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901350691461164236816) (lf 8412697194487219961932) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587536) (lf 14496325720) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410071) (lf 837765192095219717) (lf 3825410071) (lf 3825410071)) (node (lf 135252279607446) (lf 7600977387255553949740) (lf 135252279607446) (lf 135252279607446)) (node (lf 1117015867454570696) (lf 139652607492186) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 1144016568860000314) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 139649654702126) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 9298194964217533874272) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384593) (lf 3440973) (lf 114361557975096) (lf 1384593)) (node (lf 11068532859376786292748) (lf 1144039658604183652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531337228) (lf 113262180548666) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194605) (lf 1022408385884373028) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 15301640220) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 117661569302606) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 7231790286609372577804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1144009971319816199) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 138550008840236) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977997) (lf 136355548954736) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121530463204868280) (lf 6789077440436839301140) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125905692565667) (lf 963883579015348302) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 8486511175887282241582) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 9372063008604333998182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 7969822190140798730272) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3277083) (lf 12617777184) (lf 90119)) (node (lf 6641602578041397330052) (lf 1026933973798649934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9298185929530488422446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022395190134030348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 127555966140478) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1135039055815114757) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 9371873833230728282170) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 11006664740) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 17046683676) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 131955220676686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007219) (lf 82472767504396) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 918833288956182580) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 123160135155916) (lf 139654889193596) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007675) (lf 6789122476433113088020) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3309863) (lf 936852087592583204) (lf 1335443)) (node (lf 15503581351) (lf 15435874309) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 9371873829932193398836) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 15234859020) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740957888523) (lf 3514795) (lf 114362363281476) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 1080958476085461020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9371909862027747311674) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 16845766704) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 783720902088310828) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530148) (lf 1135030259721961500) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 9298140911126400680014) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 8560117989505461846028) (lf 8389566565) (lf 8389566565))) (node (node (lf 1279039888305635348) (lf 1135006071070359604) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16980091067) (lf 98967723868206) (lf 16980091067) (lf 16980091067)) (node (lf 6510288977) (lf 9150621006130030886998) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054572732) (lf 936852086518841364) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 581639) (lf 3522869) (lf 120957419634726) (lf 581639)) (node (lf 15637749927) (lf 981902375571374166) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 8486484157588052852788) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 15234924564) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3539307) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 12482723868) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 15235317828) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879251) (lf 1008900880973791237) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 7896017206044386557996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 126458199326806) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 6124985643284297842702) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164750401552) (lf 1008908577555300357) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12617973936) (lf 8265069182209072152622) (lf 12617973936) (lf 12617973936)) (node (lf 1876195) (lf 9298194960918998990938) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 120958896750614) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3195205) (lf 108863462883376) (lf 598057)) (node (lf 11745452195) (lf 1080983766262743130) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 9371981916323250487348) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1022408385615937568) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 981897974504865820) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 9371927886321861476428) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085497268139327664) (lf 15571116136) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825475609) (lf 11678031918) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 8486421102795223040044) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1117015867454455960) (lf 138553498501216) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 113643491687329514818043960) (lf 12617629710) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476983971) (lf 13690830855) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 8855401021365870575662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074083391570215076) (lf 9150621013826612281444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 114359544709146) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 108862389141536) (lf 548883)) (node (lf 8412526040113757855876) (lf 1144027563976278094) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 9371981913024715604014) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 1022405085738827788) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812062219) (lf 3227993) (lf 972891881338503248) (lf 1812062219)) (node (lf 97318390243469) (lf 1144046255808168048) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 125356808634426) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 1022425978204897318) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 98959536390149) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 1035945568885194780) (lf 1482931) (lf 1482931)) (node (lf 5839151123) (lf 8043744299713359953998) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 6493974566855176880140) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 12080021511) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 9150566939844758159404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553499295948) (lf 8855419057754612645974) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056379) (lf 7231862348601457147924) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3457325) (lf 108862657576996) (lf 1089541)) (node (lf 3288670247) (lf 16107233392) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 131953475846196) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1022425976594284558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 3457381) (lf 114362497499206) (lf 42334217805837)) (node (lf 34637904994343) (lf 11677319196) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 8855446063959214129210) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 15235219512) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 837764097616855084) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 1117018059967332380) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 9298167932724164952142) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 1044938477039058956) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797015) (lf 918836583665713157) (lf 10805797015) (lf 10805797015)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401054597152) (lf 9372026971011221946454) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 8523735103) (lf 882786895388983316) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8560118009296671146032) (lf 1630343)) (node (lf 12416589993) (lf 1026938371710943318) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 9371927873127721943092) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1022425977131155478) (lf 811083) (lf 811083))) (node (node (lf 9961593105863934074886) (lf 3441009) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 792729753094504590) (lf 1026922976333217820) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62128917192783) (lf 136353133035596) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 124809335324742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237139) (lf 1080958476085460997) (lf 1237139) (lf 1237139)) (node (lf 16577405079) (lf 9297969755648862617644) (lf 16577405079) (lf 16577405079)) (node (lf 123709622509769) (lf 139652339056726) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040055) (lf 82472901722126) (lf 2040055) (lf 2040055))) (node (node (lf 15100813465) (lf 1035930177802911802) (lf 15100813465) (lf 15100813465)) (node (lf 103366442483872) (lf 119858445107246) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876069) (lf 9298276025712291807322) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3211591) (lf 14765391920) (lf 1384583)) (node (lf 12550758539) (lf 1135030259721961477) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 9372062981116543303732) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 1022424878290599968) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 1080977167783411740) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 8486529206778466173004) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 639588117061419020) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 9371873825534146887724) (lf 1515701) (lf 1515701)) (node (lf 121510733439131) (lf 136354743648356) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641107641) (lf 990900779202691086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894308389) (lf 1026932874152804428) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 8265123225404600696878) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 9372026978707803340900) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227925) (lf 846766900636844064) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 127554087092256) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 14630469637) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 9372080992216517935150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 76972458229772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3391835) (lf 14497054808) (lf 13624254603)) (node (lf 130304007577741) (lf 1144052852743716988) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 138550948364346) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 1022431476434206768) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 229381) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 1008926169741606940) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 8855401038958056620110) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 846766899294666764) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 1008905279020367877) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 9298167914032467279916) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510272591) (lf 8412724221582542372950) (lf 6510272591) (lf 6510272591)) (node (lf 208915598884980) (lf 91269397528596) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 565253) (lf 3457327) (lf 127554355527716) (lf 565253)) (node (lf 3825541157) (lf 16644104312) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 8043744285419708792884) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 15234875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017453136398098436) (lf 3408231) (lf 118761215164496) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 12080021532) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 9372062984415078187066) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 124809066807384) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 927836086473162757) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1117019159478976540) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 9150621001731984375886) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 9395748876) (lf 16443547829) (lf 16443547829))) (node (node (lf 87971266216078) (lf 12483338298) (lf 87971266216078) (lf 87971266216078)) (node (lf 69823216705583) (lf 8264979110216524578862) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 8412724223781565628506) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114808566) (lf 108861583835156) (lf 17114808566) (lf 17114808566)))) (node (node (node (lf 139269) (lf 3440955) (lf 891809487940730928) (lf 139269)) (node (lf 1400875) (lf 1080981567239487574) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 9371954894725486215220) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 15234940950) (lf 1958125) (lf 1958125))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 1071953480082833550) (lf 13690830876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192777) (lf 9150548943038434689100) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 16846028880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1144008871808172037) (lf 1253401) (lf 1253401)) (node (lf 135252279705766) (lf 7896044227642150830124) (lf 135252279705766) (lf 135252279705766)) (node (lf 136903762043033) (lf 131956025983066) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 87970459942926) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813465) (lf 1135009369000722437) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 131953073193006) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 8855464099248444571744) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326217) (lf 127553416003606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3342663) (lf 12617973816) (lf 1384581)) (node (lf 26941055082509) (lf 1117018060839911524) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 8043699252721969889338) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194661) (lf 124809335013408) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 14362001436) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 9298194953222417596492) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1135002772535476270) (lf 12416393365) (lf 12416393365)) (node (lf 2039993) (lf 125355869110316) (lf 2039993) (lf 2039993)) (node (lf 1126020867820175514) (lf 136354877866086) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1121531563521802424) (lf 14765113358) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414894044227608580) (lf 1144026464464650316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 9298140893534214635566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 9298240003512342544486) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 990888685782564896) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 8560081973902582349860) (lf 1597575)) (node (lf 15503532199) (lf 15033171975) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 112162266251316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 1022435872064864268) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 3539291) (lf 14496235582) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 11543085084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 8412679170193105797178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 1044959919931719728) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 123151744991239) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1117012562409111580) (lf 12550824083) (lf 12550824083)) (node (lf 5973401683) (lf 8265123242996786741326) (lf 5973401683) (lf 5973401683)) (node (lf 2007157) (lf 91268860657676) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236565) (lf 1080962874132037637) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 9372026947921477763116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571287) (lf 9298167937122211463254) (lf 8523571287) (lf 8523571287)) (node (lf 139104664395965) (lf 7969822183543728963604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3309875) (lf 96768163708966) (lf 1613957)) (node (lf 7046897705) (lf 17046683653) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 9150548929844295155764) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579047833768) (lf 1022413882368851988) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3391851) (lf 127557845188696) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 1135006070465789980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416656526) (lf 8043708269816829296716) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911023) (lf 1859772) (lf 16040911023) (lf 16040911023))) (node (node (lf 1252013892092182534) (lf 11543830572) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 9372081009808703979598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10738647182) (lf 963872583764852794) (lf 10738647182) (lf 10738647182)) (node (lf 12685090977) (lf 7896125293534955274286) (lf 12685090977) (lf 12685090977)) (node (lf 123709823778976) (lf 8855464095949909688410) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227907) (lf 127553281785876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204817) (lf 3162431) (lf 7969876242132420296752) (lf 204817)) (node (lf 11745468587) (lf 1135024762163740677) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 9298185932829023305780) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1022435873004388378) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3539315) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688749) (lf 1080976068271767580) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858317001) (lf 8486484170782192386124) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367919587504) (lf 15235481688) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 837765197128482862) (lf 5972893719) (lf 5972893719)) (node (lf 135251876954262) (lf 112161729380396) (lf 135251876954262) (lf 135251876954262)) (node (lf 1008925627905540248) (lf 125359358771296) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 7674638246268285353998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422855203) (lf 1144016568994218042) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 8043744282121173909550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 9371981940512506298464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326221) (lf 8560117997202043240474) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646737) (lf 3457357) (lf 118759604551736) (lf 1646737)) (node (lf 11068532857727317475340) (lf 1144039658738401380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301387) (lf 7896134307331279798330) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501029) (lf 1022413883442593828) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 15435874332) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 119860592590926) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 138554572243056) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 82473304375316) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 981897977390645326) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 8855446057362144362542) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 9372081023002843512934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 8560118000500578123808) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 120957016981536) (lf 155659)) (node (lf 8412490009117514285188) (lf 1135020364117164037) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113812943986883) (lf 8855473078959908634670) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642343) (lf 1022398488668962828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3260753) (lf 1540158) (lf 1138699)) (node (lf 95119232770189) (lf 1144046255204073477) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 117660227125306) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 15235055652) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 981902372551442460) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609772716176) (lf 136353267253326) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056439) (lf 846761401736445964) (lf 2056439) (lf 2056439))) (node (node (lf 10404368996933625331722) (lf 927840488210939956) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638576115739) (lf 9298122878036193493036) (lf 34638576115739) (lf 34638576115739)) (node (lf 138553499295962) (lf 8265123247394833252438) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072827) (lf 846764700808249364) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3375405) (lf 12617809956) (lf 1597587)) (node (lf 8486285992611741450374) (lf 15436128358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 117659824472116) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 16845471756) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42334217674763) (lf 3375461) (lf 118760409858116) (lf 42334217674763)) (node (lf 1433647) (lf 1116987273641295900) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 8265123232001670463546) (lf 5436465167) (lf 5436465167)) (node (lf 7449927759) (lf 124807187726392) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 810742494416699397) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 1144037459110920220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5839151175) (lf 9371927887421373104206) (lf 5839151175) (lf 5839151175)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279039888305635340) (lf 1144013269854748677) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399665325) (lf 7896017207143898185774) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288929) (lf 9298194958719975735382) (lf 6510288929) (lf 6510288929)) (node (lf 1139548160517701820) (lf 120958896734228) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1171591) (lf 3178809) (lf 11140579366) (lf 1171591)) (node (lf 11879653541) (lf 1008923970718318597) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8855419039062914973748) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 16845537300) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 963872580610506780) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 125358016593996) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 16845930564) (lf 1974385) (lf 1974385))) (node (node (lf 1253527) (lf 1026915279751708677) (lf 1253527) (lf 1253527)) (node (lf 9002857885867424645268) (lf 8043591158634331406380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 131955757547606) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114800375) (lf 666610814337318926) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297089471455625232) (lf 1008908580038639674) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12617973920) (lf 9298086850338686091310) (lf 12617973920) (lf 12617973920)) (node (lf 1892579) (lf 9371981937213971415130) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 12617695254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 990906279042613296) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1135026961791287386) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 9150666023434607001652) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1022413883174158368) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1008919572671741980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595529) (lf 8412724216084984234060) (lf 132505178595529) (lf 132505178595529)) (node (lf 974965) (lf 5903597691702104670220) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 11677319175) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 9298077842039919706156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 139653010145376) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 120955809021966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8338730055520019054755) (lf 981896877879017548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9150548926545760272430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 9298194966416557129828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 118757591285786) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 114359947362336) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1144027563506122759) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 9372026949020989390894) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642341) (lf 1022407284762116108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3277145) (lf 120960239239248) (lf 9597722763)) (node (lf 130304007577765) (lf 1135043454465704056) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 126456320278586) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 15235072038) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422773267) (lf 98964972404764) (lf 3422773267) (lf 3422773267)) (node (lf 12550840499) (lf 1080981565829988380) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 8265105228598277226574) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 846764700271378444) (lf 2056419) (lf 2056419))) (node (node (lf 14698111123) (lf 12080701492) (lf 14698111123) (lf 14698111123)) (node (lf 11585104749883086422042) (lf 9298140892434703007788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510305367) (lf 9150566962934502342742) (lf 6510305367) (lf 6510305367)) (node (lf 2072701) (lf 990882087907393556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3506477) (lf 114360215797796) (lf 106501)) (node (lf 3825541159) (lf 16643981317) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 136351522422836) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 1022431474152505358) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 118760544075846) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 963865983540641820) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 9298167921729048674362) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 124807858847814) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 918828887084204037) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916265447589) (lf 1135032458745249820) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 9371954909019137376334) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 12617613324) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797007) (lf 918836587491065914) (lf 10805797007) (lf 10805797007)) (node (lf 16980091053) (lf 9371756733043346669614) (lf 16980091053) (lf 16980091053)) (node (lf 123709890961617) (lf 9298276023513268551766) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902529086) (lf 120956211675156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3309881) (lf 101166881374256) (lf 139271)) (node (lf 15637815465) (lf 1026938371845161046) (lf 15637815465) (lf 15637815465)) (node (lf 5167996995) (lf 8412724202890844700724) (lf 5167996995) (lf 5167996995)) (node (lf 811051) (lf 1022435872735952918) (lf 811051) (lf 811051))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 1071953480082866342) (lf 1080966172666970140) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843418185) (lf 138552156323916) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225344864161882050265136) (lf 15235334214) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429642899) (lf 1116987274514333740) (lf 14429642899) (lf 14429642899)) (node (lf 12013854871) (lf 9371756731943835041836) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930391) (lf 123159932829786) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319057) (lf 1080966172666970117) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 123156980039726) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 9372063002007264231514) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3227975) (lf 127555160834096) (lf 1646727)) (node (lf 6862972516324592599178) (lf 1035953267547095140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 9372080995515052818484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1022425977802244128) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 1117005965339246620) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556937) (lf 8855464088253328293964) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 990869992742436876) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 1008901982968873006) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 117659287601196) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 138553766936676) (lf 121510733373595) (lf 121510733373595)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528894341157) (lf 1080976068271767557) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 8486484154289517969454) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 9298276031209849946212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 90170691190816) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 91270471270436) (lf 1597573)) (node (lf 10847144904496058220550) (lf 14630821978) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 102266661453876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 124803965501452) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3440987) (lf 127558114312296) (lf 10403045515)) (node (lf 103915460010125) (lf 1144052852877934716) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 139650460008506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 1022435874480783408) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 1089564) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1026940568519524380) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9150548944137946316878) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 990882087370522636) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1026919677798285317) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126003273486450858) (lf 9371954890327439704108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8523620439) (lf 8486511197877514797142) (lf 8523620439) (lf 8523620439)) (node (lf 208915598884972) (lf 7674638249566820237332) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1155205) (lf 3244337) (lf 6789194543922755797030) (lf 1155205)) (node (lf 7046766629) (lf 16912449541) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 8265105214304626065460) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 16845488142) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552835723) (lf 3424615) (lf 14765654096) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 1008905279020367900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656582) (lf 9372080998813587701818) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194287) (lf 15235514556) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 927836090164428844) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025317) (lf 1117024657037197340) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 9298194954321929224270) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135043461982748852) (lf 990899679556829196) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 87971266216078) (lf 12482723847) (lf 87971266216078) (lf 87971266216078)) (node (lf 174826577149998) (lf 9371783754641110941742) (lf 174826577149998) (lf 174826577149998)) (node (lf 123709823844560) (lf 8855446081551400173658) (lf 123709823844560) (lf 123709823844560)) (node (lf 17114808558) (lf 114359142055956) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 204805) (lf 3473723) (lf 120958090723376) (lf 204805)) (node (lf 3154485291) (lf 1117010363385823237) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 8486529193584326639668) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 1022405086678351898) (lf 1941731) (lf 1941731))) (node (node (lf 13892968591) (lf 3359091) (lf 13892968591) (lf 13892968591)) (node (lf 1071952929991475342) (lf 963882476215304220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 101553310987325458780586000) (lf 9298122895628379537484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 124809335472216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 1677910037) (lf 1677910037)) (node (lf 135252279705750) (lf 8264979109117012951084) (lf 135252279705750) (lf 135252279705750)) (node (lf 136904298930377) (lf 136354072559706) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023655) (lf 90169483231246) (lf 2023655) (lf 2023655))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 136351119769646) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 9371972933313251541088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 846764701210902554) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3375437) (lf 12348538936) (lf 1646725)) (node (lf 11068262641749675245580) (lf 1135032458745249797) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386380) (lf 8265060181606887161914) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389533805) (lf 1044959918857977888) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 14630469660) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 9372062994310682837068) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 846758103201513484) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 1144009971319816197) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 131952938975276) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 138553901154406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9187586568371679461560) (lf 127552879132686) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 95119098552483) (lf 13825064965) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878448541828) (lf 9371927869829187059758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 9372026979807314968678) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 96767761055776) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 96768029491236) (lf 1204363)) (node (lf 11745419427) (lf 15033491552) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 124809334849548) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3318163) (lf 1802302) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 963864884028997660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 8855401027962940342330) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 11811971120) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 125351036682245) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1144034160575987740) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 8412697195586731589710) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 7674638245168773726220) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236557) (lf 1080962875541815348) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 9298276000423524368428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523571279) (lf 9371954913417183887446) (lf 8523571279) (lf 8523571279)) (node (lf 139104127525053) (lf 990893083023835156) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 122887) (lf 3375413) (lf 8560118003799113007142) (lf 122887)) (node (lf 11342766245) (lf 17046741118) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 9298122882434240004148) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052578913616040) (lf 124807187431444) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 15571058792) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 1144013269854748700) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416623758) (lf 9371873843126332932172) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718415) (lf 2056380) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 963864884028997637) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 7600842279266732589100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 119861129461846) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 118756651761676) (lf 8121147479) (lf 8121147479))) (node (node (lf 10335993998) (lf 963872580610506759) (lf 10335993998) (lf 10335993998)) (node (lf 12685025441) (lf 113261375242286) (lf 12685025441) (lf 12685025441)) (node (lf 123709555343520) (lf 9150612001129799385178) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260675) (lf 6789122477532624715798) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3277119) (lf 8560172052492199690288) (lf 335889)) (node (lf 11611234467) (lf 1135024762163740679) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 8855473082258443518004) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 124809334964250) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688745) (lf 1135019264605519900) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573325) (lf 8855419052257054507084) (lf 123709085573325) (lf 123709085573325)) (node (lf 8892402629997261095088) (lf 1802339) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 918829990421299246) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 126458870415456) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164312) (lf 990888684574605326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 9298240000213807661152) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 101165404979226) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3490125) (lf 14765457464) (lf 1384601)) (node (lf 11068532859376786243596) (lf 1117019160351539302) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082829) (lf 8043708259921224646714) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 124807187562532) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 16107044892) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 123159127523406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056437) (lf 990873291277369356) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 837768490630152197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 8043744281021662281772) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766861) (lf 139654083887216) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024123) (lf 846761402273316884) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 1008919575154917454) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 9298167915131978907694) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 9298276037806919712880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 101165807632416) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548875) (lf 3440925) (lf 10737926176) (lf 548875)) (node (lf 8412526037914533249156) (lf 1135020364721520718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 9150620984139798331438) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243913) (lf 1022399588180606988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3342673) (lf 13154877508) (lf 1006739467)) (node (lf 103915460059277) (lf 1144046255673950320) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 119859250413626) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177957) (lf 16845668388) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1008923970718318620) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 138552290541646) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 990876589812301836) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426366930962) (lf 12080021509) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11585104751532957909034) (lf 9371909854331165917228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1135030266232520908) (lf 8412697199984778100822) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3391789) (lf 11006361636) (lf 1597603)) (node (lf 1384489) (lf 16107044869) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 119858847760436) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 1022405085873045518) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 24740957921293) (lf 3391845) (lf 14765555780) (lf 24740957921293)) (node (lf 26941189349415) (lf 1135001672419213340) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 9371927876426256826426) (lf 5302181903) (lf 5302181903)) (node (lf 7449927727) (lf 1022435875017654328) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 810742499852582956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 1035953265466703900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839052823) (lf 8486511193479468286030) (lf 5839052823) (lf 5839052823)) (node (lf 7852564533) (lf 972880883000999948) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279038238836817932) (lf 1144013270325116980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100906021037) (lf 8264952088618760306734) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 9371981935014948159574) (lf 6510223393) (lf 6510223393)) (node (lf 9335178535360133824700) (lf 1044938477575929876) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1237127) (lf 3211577) (lf 14765309990) (lf 1237127)) (node (lf 12416524453) (lf 1008923970718318599) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 9150566944242804670516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909387) (lf 1022405086409916438) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3375473) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 96218744414351) (lf 981886979388424220) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 126457528238156) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 1022431477910601798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 1026915281966759980) (lf 14429659287) (lf 14429659287)) (node (lf 12416606359) (lf 8264952087519248678956) (lf 12416606359) (lf 12416606359)) (node (lf 12691792317210438467608) (lf 136353804124246) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130791) (lf 990873291411587086) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164750401552) (lf 1026922976333217797) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12617908384) (lf 9371873826633658515502) (lf 12617908384) (lf 12617908384)) (node (lf 1859779) (lf 9298239996915272777818) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 10066837526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1106053) (lf 3342661) (lf 114361021104176) (lf 1106053)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1022418281220735008) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 1026933971449659420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353743) (lf 8486511192379956658252) (lf 132506252353743) (lf 132506252353743)) (node (lf 958563) (lf 6124958620587021942796) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 963865983540641797) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 9371864818334892130348) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107586587) (lf 126459138850916) (lf 6107586587) (lf 6107586587)) (node (lf 136905775325369) (lf 9529966606) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 1008918475643289676) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 9298122879135705120814) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 14765211674) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 118757993938976) (lf 1138821)) (node (lf 56628003282983) (lf 14362001413) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 9298276001523035996206) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1022408384273760268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403029131) (lf 3342681) (lf 13960183888) (lf 10403029131)) (node (lf 103915728511117) (lf 1144050653720461432) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 131953878499386) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 1022418282294476848) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 98965106622492) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1117010363385823260) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8412679181188222074958) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7674566187574735667212) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 963869285364187188) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 9371927868729675431980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510305359) (lf 9298140915524447191126) (lf 6510305359) (lf 6510305359)) (node (lf 1711436586065756268) (lf 90169885884436) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 172037) (lf 3522861) (lf 118758262374436) (lf 172037)) (node (lf 7046766631) (lf 16644087928) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 138550545711156) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 124809334865934) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000833945388945089052676) (lf 3539301) (lf 14765572166) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 1008901980485435420) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 9371954898024021098554) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 124808529936464) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 1144039658134208540) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 9150611994532729618510) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 972854491232059404) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805764239) (lf 927843783054671877) (lf 10805764239) (lf 10805764239)) (node (lf 139100905971885) (lf 102266258800686) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 9372062999808240975958) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204511772910) (lf 9932619796) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 204807) (lf 3359035) (lf 1044938479454978096) (lf 204807)) (node (lf 15637881001) (lf 1035945571099918422) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 8855446060660679245876) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 124809334931478) (lf 614443) (lf 614443))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 8781442908838841073806) (lf 1116994970222805020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 16845946950) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 1135001672419213317) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 7527109346167288709164) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509721) (lf 125358956118106) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813457) (lf 1080966174076698682) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 125356003328046) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 9372081016405773746266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 118757322850326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3260743) (lf 936852088934760504) (lf 1187973)) (node (lf 1417261) (lf 1035953267681312868) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 112162668904506) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 1022431475360464928) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 1135020364117164060) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 9150611993433217990732) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 78074720927756) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 1026916381478387758) (lf 14563877015) (lf 14563877015)) (node (lf 1515689) (lf 119858310889516) (lf 1515689) (lf 1515689)) (node (lf 1126020867820241098) (lf 139653278580836) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1121531563521933528) (lf 114358739402766) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88253503491431971867082756) (lf 1135019264605519877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8855419035764380090414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 9372063007504822370404) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 91270202834976) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 6789194542823244169252) (lf 1138823)) (node (lf 11342766243) (lf 15033171973) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 7896044232040197341236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 1022425976460066828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476787339) (lf 3473755) (lf 1802428) (lf 11476787339)) (node (lf 130304812884109) (lf 837764092583575580) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 8043744288718243676218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 124809335144496) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 229383) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1035947767908483100) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 9298122896727891165262) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 90169349013516) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 1026919680013271092) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126003273486450842) (lf 9150620983040286703660) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523620431) (lf 8855446079352376918102) (lf 8523620431) (lf 8523620431)) (node (lf 1711436586065756268) (lf 990888684977258516) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1220741) (lf 3309873) (lf 990888686185218086) (lf 1220741)) (node (lf 3825606697) (lf 16912523388) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 8486466143189543338036) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 1022401787740766228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3457383) (lf 127557308317776) (lf 112711552868493)) (node (lf 91277957880799342247591950) (lf 1026919677798285340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 936862535504150670) (lf 113263388508236) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718439) (lf 127558584074344) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 11543085061) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 1135039055815114780) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 9371981930616901648462) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 10738679958) (lf 12483354682) (lf 10738679958) (lf 10738679958)) (node (lf 174830805049402) (lf 7600977388355065577518) (lf 174830805049402) (lf 174830805049402)) (node (lf 1013430876934635680) (lf 9298167939321234718810) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 140204511772910) (lf 118757188632596) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 335877) (lf 3506491) (lf 11811668016) (lf 335877)) (node (lf 3959791659) (lf 1117010363385823239) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 8855464075059188760628) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022413882771505178) (lf 2056429) (lf 2056429))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 981896874993221660) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 9371909871923351961676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789224625) (lf 1044959922616074328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 810743599364210734) (lf 2214797335) (lf 2214797335)) (node (lf 1107986675349635222) (lf 9371783753541599313964) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136904298930329) (lf 138553095848026) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023639) (lf 990883187016384526) (lf 2023639) (lf 2023639))) (node (node (lf 2617548835) (lf 1144016568389681157) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 138550143057966) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 8855473106447699329120) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 87971265249306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253521) (lf 3391821) (lf 108863999754296) (lf 1253521)) (node (lf 11068532859376786292772) (lf 1144039658134208517) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124496039062568972) (lf 9371864826031473524794) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194637) (lf 15235022880) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 15033171996) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 9372081008709192351820) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 666609714825691148) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 1144009971790233646) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 136350985551916) (lf 16711622809) (lf 16711622809)) (node (lf 1126020317460381850) (lf 139653412798566) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1121531562716496056) (lf 5903633724897170210836) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 99517413499043) (lf 13825515598) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 8412724199592309817390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 9298276032309361573990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 846777895753285664) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 8560118002699601379364) (lf 1335435)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9371864822732938641460) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 1044959917515800588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 15570108478) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 981879282806915100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 9150548933142830039098) (lf 5436465227) (lf 5436465227)) (node (lf 7584211023) (lf 15235153968) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 125353251864604) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 1026943867054456860) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401671) (lf 8855419053356566134862) (lf 5973401671) (lf 5973401671)) (node (lf 8121131109) (lf 990888684440387596) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 1116991672560844852) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 9372062976718496792620) (lf 12685107381) (lf 12685107381)) (node (lf 8523538511) (lf 9371972927815693402198) (lf 8523538511) (lf 8523538511)) (node (lf 1139548161054703836) (lf 8560117993903508357140) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 188423) (lf 3424565) (lf 101166210285606) (lf 188423)) (node (lf 11879653543) (lf 17046683655) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 9371909858729212428340) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1022435872601735188) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3457387) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 918836583665713180) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071970524325265550) (lf 117661435084876) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718383) (lf 127558583386174) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252047977019793414) (lf 963864887183458348) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9002857885867424759956) (lf 95669054717996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 123159664394326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 14765096972) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 963872583899070522) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 7896134300734210031662) (lf 12416589985) (lf 12416589985)) (node (lf 827491) (lf 9371972930014716657754) (lf 827491) (lf 827491)) (node (lf 3293443) (lf 87970996813846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598033) (lf 3350935) (lf 107763951239216) (lf 598033)) (node (lf 12550774955) (lf 1135024762902249558) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 9150620987438333214772) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 15234973722) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3375481) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688721) (lf 13825064988) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595533) (lf 9150566957436944203852) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919390896) (lf 1859804) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410069) (lf 927837189676056622) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 8043699245025388494892) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018962432152) (lf 131956428636256) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164280) (lf 96766553096206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476967587) (lf 13690830853) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 8412679163596036030510) (lf 55530505150531) (lf 55530505150531)) (node (lf 8707908163813707907236) (lf 9372026976508780085344) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211535) (lf 120958896783386) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646745) (lf 3178833) (lf 127555697705016) (lf 1646745)) (node (lf 97318390292645) (lf 1135033558861054054) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 8265069188806141919290) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 1022424878559035428) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 16643981340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 125358150811726) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 81373255860236) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 8265105209906579554348) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 138555109113976) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040507) (lf 990876590349172756) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 1026933971449659397) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9371954891426951331886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 972880884343177248) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p33420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c14904921782de0d52909c179242303f40414d1d808e01241ab4a7b8dfa1c141b9877094df1c1432f86fd0c5e1b64220876e940703fc04149eb9d7a1bf438283730ee2187431786310ee6484432f8a7b2432487436f89eb0a9a484a4f5c9eb0cd2197c68e8083227601145378a4d1d9e12e41fe8a029a3b3b4c3c486690cbe03cc71a84bb094a485c68e521d8f123b842d68584a43716446c352198dfa1c141b987730aae484e77087890b0929ee38286fd06e61dcc3c48a7b0aae16147704a7b8f0e484437e870506e61dc4318862f24261e2453d8a790ee6197c90c92090dbe13d42c08ee0a4331e1c53d8a790cbe155c909920909f21b7a90bc59b0b3a343a3e7c0650f9e2232762c7cd11ba220a17cc2f9010527ae7698669007600d424a8ec51c4a11bc4f55215808a0b52909ca7914f6020a908c7050cbe1bf431286db07721dc2907c0f5010548360bd8082a417167468b520985fa0bec04151e985d61ad416851298a1a0f6420947b18f0e44a23a6c7870e9a1adc3d8519f8cb6195c32991e90f6122e632886c9233e22e2903c1010105449e3c18183224d48164308858a407233c45b48fb91f6213c3d6c77f0f5a1bc41c35201a22223b28ffc6cb05ae0b323d1c3a30f45227e478889ea30317048c051fd84ca46aa8fdc3fd0bcd47e613290d0a3ef1a243d051078d0a02ac88351f589be12e287dc43f01051e8e3c587a30f4a1c0c87d47fd91d21ff28f9c81523e31f3c03251ef9026212646e8848909b227442651ed8be618e28f5c14501051f1e3e38824a3d31c2c1ca51e78d6a1b7a45fc8bf0ca11ebe35887aea3cb1a3422f91cc8f2b1df43ca51e38e9e1eba8dbc78b0e2e0c6418d91b70aed1f0e3e188eea3c3131436751df862646428eec0d50975224647e8890a3b7104485f48a18d661b623dac6b10f691f163e288a0a1b71e2c86d51d984d6063c8d550d18746438a2aec78b21a115662ac807f0ab90e763c5839ca3af05440db51d58f16064c86051d38f16064c86651d18eae05441ad51cf8d021e3a29ec1510a6f14f43848536a39b1acc33751cb88c21174014478f8efe1e3c8c791c98efe1cfc35187ac8bdb17042f651c78b8a1ae420887530bf9452622a9148a38b090c11e85dca38717142e48224a383074c1b883c4a37f1bcc8dec7c7117219423cbc7972377194447688fd117146e643e88a3105922663e28898912723c444951b788c600a28dac25f21c546ce22d8457005146c61d090e2a35f18042f451ad8b8e172401451ab8f160c4c1ce487b919e21ea8d4c57f0d2a1e928d3c679098a112c0558474a34b1b2c8d1c8ef11e223228d0d0c3118d467e47e88c6a2931a648a4519d8d3a466e3bf87aca333170c397868f0bb9465e8038faf03423cca8cac0d504ca0b428c9c1d1079146463ab815106a9463e8b788faa31b0d548c5c7170a7d462618983a322f9461e47288b4a30b095416d82b4a197432c3285183875a44928c0c3fd0bd945fe3288897119e22fa8bec6630cbe0e528bdc2f7053545e633a91778efa1e3a8bac50d0eae054429f517389821b228b8c5af037545be47e88ec9067233c419516d821e04ca8b5c74b06e61dd23e7c8c50f9d45a618b871902360d528b3c3d10829459602485f1058608921a2c039047a0774103433b86761c0c1a240b9806a0a3c05c51638fd245864758810831314342b84187831200140c3515f81c607028aec11502261c628adc30d072945661858354a17f1d5485f5157806e05cc04151558b8a17d4337515383ba08141018733067d45460ee8204a29f012c1eb845508254536024825b04ba08928a5c433086a12428a4c78b04be19ba8a3c6b9228b1154337412f822204ba8a1c23706c545060888173025d44fe12d8699227b1164337513b809610e40415139a0261b1c8065137852a44c289ac111066604ba899d13101761a6414d5131806a02e240dc8eb103521a64748868a25f1e1c3a29128a25b13b4041512b8f8e23b43cb51298d7e1ec2893c38d0dee15a2892c7850d1e1cbc3d0512386fe0e04041512186e60f1288fc44301051906320879711da1f1c42788d5070e193437c46418c82191437c838711ae2394429511d8326440288dc10f02694466414887921be193c23b511780ee156a460c87d0ca21f1446051158d8212fa889c18d032200a2867c50d0f12433c2bb84630829444647e884ea21f0c541b78217842e0d4a886c1c9028a06ea885c1cd020514060d8835a89f713ec03d8500a21305440de51078986112c23a51058746434a860d0c10aed440e2058028a2031e2c12f83a10731437e34290dea1b316fc393867f21b143fe18990fd8f160e8c3d090fb8cb60e5287cc6950b0543de0a88538a1eb0c341a150f38b86176a878c7f511ba1f82877c7570e3115d63c484590ae943b63c287a2a1d70fac01450e98f12143422f856ea1cf1e2486750e58e4a1a0c3c850e38f160c4c1ca50d787121bac86b50e191fe21464788850a1bf02ac13d50dd86060e1a86dc31304ca0e5286cc1ed0ba9435e1c586450f21435621f863a90ff1f74474887ea1a71e2c0c990d186260e5a867c45f219b14342bb50cb91e222ea864c71d0d021e42863c7870f6943161e884330e560fca861c8fd11f543062898515005142fe2e286bb044617f231ac3d7083518ce31980810c69) (ReplayFast.packedGroup 6 0x15ce3c485728ae31e242b845778f1215da2b7c7890add02fe01a80be817700d405d41e58b9207921edc5c707b504d601b8134826300dc09840d7808a035a2fec5c50bf9446e01b911a817b00d405e40c1806a0302099c0370265494601b81368bbb170c2ee45e18b8617822fdc5c50bf517e62e285f88bef17142fb42038072080a105c0390415081e01c8206841300e410443f180760fc21f7c03b07dd0fd601d83f487e700ec1f943f780760fda1cac78b07290e5e3c5839687331e2c1cc439b8f160e6a872c77d21c9177e2e185de8bc7170c2f147a78f0a1e9a3d2c7850f491e863c287a08f3f1e143cf4f078efa3c1a2edc6870bb5470e02491c2a18b00ec8625249813219ba923d06d20d21d6c8265245882e171c1ec8718a467199c13582690e324536287851100514116801908f0b52424a802c6a30bd10f5e1eb84149fbb1bfc383876e9ecf19fc0f682769e630c4c8e84f078f021dfc6e74d2b809614da53fc73f0e823692533cf67055a4112532ca650b2e165468b4a659a56167c6cd4a4b9fb2067479049e59f42066c7ee49d98e9214e438087728ef31aac3518c088eef1ddc37d877893973cc47d681a12009271621b843d07b526ee2aa923292ef066c0d08f0682db05bc0b6877292df155c2de496d8d66115425d4935a456008c08b822506b5248e3a5863106ea1dc2482c6b309be1b7a47dc6b309d61b7a1bbc74b06ee05141aa44b98d6618bc27286d880cf12e4033485990b2218448248538efa29fa033c06705e223ec532837310a523ee178826506261d2c1b991ab06aa23be0d583c880cf12e415c8a37249200ec2ed924700ce255c4cb897f134e19ec39188d784b21e4245bc74b13c91e461d988fa80cf0ae451b92490f22019a429c3b107851e461b9826f07624912033c725248e49243be803b0bb600d401c807300ce25bc4e4894714f20c0c17b8935053a0ecc3558fd50bfe453486e8a6d10aa214c2e0873f119e239445b88d70bce1be42928a4b0e960dcc0a8835880cf19ec392877d006a00e4039806712460bdc14e874b06e63f54331914d07921b7c1a981bf09821c0c3b985410b6625b43c8889f8b56227c4774067a48e492401a8067002a00e4039807512ee26ec1d989550e960dcc17b829d13ba3f54331866d229a07441ac89e502a206ac0d78717082e15dc25f8d2d14cd26ee9238035007201cc49589d905ee0a743a583731faa45341e4835903a205444e28595137525de33d8725248e492401a803912ee494435582f7053a094c42782f71faa1c94924878f1395494e17b82a291f71aac427c77d11f51f1e3e3884ea4a31c943be803b0bb6248c495894721ba19ec53f524f8e0214a43b949778076176c4bb8a78a493019c039801300ea00540389248907b16fc452883d0ba20c8c2ff835d0ee14936391867b22ed48fe2e2923ea4970bdc12f829ca4931d2c1b9831313ca0d548e182250c3a1abc36c87770bee14b42ad84e70825491e3a287ae9057233c4155245806e00e4921d0251f520c848395241833e39523c9c77d0f25437612c90dca47f18743a388baa47b0a04337523b9faa083416b82b4a2df3e24788819f1fad44ae35984e70dbd3f5630e8f058d5e1b6a743c1ed203923ee3c8916f11f538967128f0d033e3f52712c19b03423c124bbc67b0e4a1df44ec897704b20c0c1c38a7fa256213a482c905239129ee17889dc94df0c8c455c8ab119e2102532c03500720bac12d829c940f22a4472882889731cb425c49f38cc61b7a25cc03700720c2c25c49f183da39f24f5c6b309ce1b624f3c4df0db127961b9835293bb0dcc1e44935806a00e436d8663053922ee35785f8916b1ad417886da90630dcc3a587708bb7170c2ed477b86e60c4c1a945db8e5618942ed42b994de00d401c8a7b13d61e1c33582b90dae0a743bd84df106222ec4aa48318f1222ec49a859d12811dee30e87890f0e22d451b867d0b7e1e243c3877b0f161c8c41848bb806a00e445d4973919e22aa45dcea31d0e09cc71248b593e627942c889e709ce16744ee42b994de00d401d8a7b0c3a17fc4f585bf0f121e1c3bd86690cbe1e2c36f8495057219ec39182f7106326cc49c89e1147a289450a82570d46113c3cb44b986e60d0215cc2d70b7e299454989d514fe27c439f86a305ee0bc433e844f12a225cc12b83b30ca222f445d88e511e222d44188ec505720fe42ce80c30972281a91cc81503893b1635185e68f9b23743e68064902f221c0e1885f102d135e26b8ec500c948de45488e511e548d629681ba911322243f8c8e90fe148ce2ab8082a42305dc90852318386482e90587f48fd323ac3f452199026071a90bc107027936163c38d851a5b34b42c6858f0b223462696d2171a5a16646ce52178b3616746864d858f121e1c90b8db91a37346c2cf8d84a42f1e243c391611a4b36442c98d24a2c316542cb8d0a94df29ec3188a6f0cbe486436f8373242d1f568b087d4a45b13e404152178e0a1bf43b987110e0a48b49179217010548be07f83c8a45b1c44382922b808e01241ad52298e4e489e47288d70df148963f0888b91ba222a911c80f0fbb23a43ee52218386222c905c8dd1025348e691920b1b1d348e2cd859f1a45486690c87050dfa487e1b98772a43b23ac3ea521994f61c14388876d1a3a29ec537876d0e22)) (q (ReplayFast.packedGroup 6 0x534881533f848a081a99ed1a522ed4cee1238204a6731d2c1a9533782ae4cb408587e10fea04f287dc03b21f5135e21685a901d6135a99ac89d0ebd4cce2c88bda9fff422c2d38ffe9b6716542cd8db2a663042c09d532f81be03747f8532d8116031a995c0eb01c23d3282dc42d084e416a994c7f502754c9e3aa85fca64b1aac12c884ea64714246ac53219b021c84618531fa29a14e298ec7170a7140162199004a6372274480531983ae07ba90dc28b0409364e6cf921b1b254c5e01d8035092943be3c5831321dd4c560ba9250a627097c1cc5311a31e1e52899d13305a14c3e07b80c0a61b1ae411085fca617049c984c7e90fe54c1e35c866ea60b03bc0604325907e0c92981c23523e14c061d1855ca5ff1c743c952f386264bcc86352fd889e11da97dc6ab17f54be66a285431af14bde3a592b6a5eb088c1ad526786da499a979c66307394bc634b87a0a5df079c1ee85e2a5db01dc09852eb8d2e4ba61d687a0a5cf0e8c32d90e2a5cb1ae43a984110bed4b8e0f687270ba1499e1859266a5c30dac1cf83c4872b0e841ca519f8e621e828bec3a322fa467c3d052df86e61ca43b952dd8e76489a96dc73107561e8296cc31504494b5e3228794a5ab0c2c1b6833ca5a7096c14f52d184b60b42967c25b0cdd4b360f68322a4670c34919915aa5970e4438c52c9a39619ba963c4dd08aa4a5635c9294a58b1d143d952c3811a00a2960c68322ed4afe3a385fc980b1aac60252bd8e924ada95dc72522ed4ae63418276a56f1cb41be8772a56b08042ee52b3861a0e5a860c6ad21814ac61358398a55f17fc2fc52ad84ca4a4a955c7250f254aa638e8d788fa71f4c47651f3a3e60702953c08100fa158a8bec6fb0e0645f43db52a5881a00a2951c0770a094a8610086930bc54a7e360866e872b097c1ca529d84ae0e3294dc25f25254a660489130a52f05dc04151fb88b247ea94ac41109694a4e1cf915aa5230f541f7528f90c2220a946d18f22ed4a2e0f08202a5130f4420952878afe4982942c4450bed4a0e2fe85f7048618f2940c3e310be019293fc68f0e5e1e7a93ec88511bd0fb634883ed21e549ee13282d4a4c71a3c93152798e5247a42228772a4ef1f0c470479788961e5a93ac4e90b7949ce38f86030ebd49c6127863aa4df20dc3e5526d84ca0e52935c1ed107949a626e857f0b75499e396833ea4cb1fc43e052638e5e43ca930c6950f3d497e26e8455096949763a287b6a4b70bbc1768082a4b317fc1fc88cc8d7f1afc86352578d0245da929c6950afa1e7a90bc259242d493e1d19124a497117c2bd856ea42f45dc900d2010715484634a87a0a3f715e42b747978efa09643cb51e98e521dc28c2c24d0c6d454e17a82f3010544d63e5883705cd44ce0788082a24f14342b750f78a861d7286ec24d0c75435e3a290cf8d7a1eda860c255117912de33084b6a00b0f4420b483d8e4e20f2320c77d0c8124d618b89349d8b113c89348fd8f124302478c03922a523ae01a913291d31df486b48e58e8647ea471c04b219d23762e0900491b71d5c87b48d98e12493a46ac78321b9233e01f9216919b170476248c58d1a494a461c68d249522fe125921091631a848c24137806a04da453c173226917ae2e085ea87171e0c1c545cf8b7e173a093c02f024d179e2e085e683e300c40f841ef806207ba1f2c03307c90f8e01983e2816300b405840ad805a02b2057c02d015d02ce01680b2827b00fc09e4141807e050209fc03f027d04ee01f813a825700bc09540c5807a0312064c03d0191031e01e80c6819700f406542138082084a10ac041042908460208210825b00bc09643e780660f9a0f9c03103e504a601781288803010c20044038086100a1ffc04307fd17a62e085e8904f23c4413487791e221da451c8f1114d1f4e47e87d2910b23f445847bd918a1ef2410c8c510411f6646287d88fc723143f1486f918a2212436c8c510dd1eee46e87ba90cb237443247f591ba1fd23f5c8dd0fd5218646e886c90872184421482f90c220ba406c861101921f6451887c9017228c40548bd919e22fa454c8cf1199227647288e2907f239441f486791ca22a242fc85f10cd223e42f888e910f217c443487390be21ca184c89d061120de44e883690472274411481d913a20723dcc8eb0f71218e47588628fff23ac3ff485b91d2216a40fc8e9103d1be646d86f89077236437c47d391aa1be2328c8c30ca11f4645e8650861320ec18440658fa601923e5c7d100c91f263e580648f831f24032400d8f8200323dec7bd00191efe3df800c8f771eec00647b98f7200328d7c69b0b8246ba1c3c783070d0e3e3c1838e87131e0c1c4438d8f060e32864c77d219115a63c085688ba316fc2e845d38b7e174a2eac5bf0ba90f5e02583d6938b171c4e248bb8b8a22ea4b6c4df12d92416345890485731e1415c5129809644a23dac25b23d11e1e3c387b4a3ef1e148fb47af8f0e1eba8f1c78723c5459611f9164817303e405c51c58b8647128b6c03722d9459e0259166a32b1b048ca51a98f0a46a2866c789219906263c48188a2b71e2c8ad5151847a45428a0c037228104be01b812ea4ab023c89b42258092089220bc04b082d106e025841a882b012c20a44138096104a20cc04b083118d602586348f671e1c3d947b78f0e1eda102c0390409) (ReplayFast.packedGroup 6 0xe343278568a8971c1c38a944aa8bf170c2e48249040d51762e185c707e5243e486890f0105516e76d8ed10b5239daa2cc48308760fc268ec7070e2a3472a2bc7070e2a0d52a2ac5c30b8a2cd65958b350c022ccaa29c17324a1514610c8250a887510c559544f887603ec2428504a89b170c2e2806d00d618da42cc3b310b2235270ece1d034239029cbc0fb272d49be93782e4a897053c1ab544981f613f2a23c191031a46b2a22c247040d346e3d48d2d1a35510e7338e61064238e2a20c23f04494d862e185c5256b01fc03e8636a3db040428151698e5e1e9a35ec6bd218d3da634e873923353d8639992b49e93166c2c88c989c6b325c2ca8ca48a6310e4298404f807e013c7a547cf8f9e151a518c42d0b4612841ff928f09a9286e3e5884d22852666329865b05a1262e436888c8beb0d14a1f855d8d2643ca028c39f0ab9013e0208f5900863db402783491ec20144396898b1ee2266421c85f493331ccc39680411eb2010c7b685310be9262e0b7852d121310dc2af405180823d641a48f61009e010c7b6911b1e9224247b8816f0a5a10dc2af90c50e561da47b4834500a23dd2484d11b1e9201047ac83491ec2013c0208f5913160c847aa83450bae1cac2facf750eb628c2298c24323d90d361e883f280a33d5419085cd1331013e0208f5900863db471a804f02de14b421b855f008e0d3c1a683490ee217cc922404f80823d640218f6d008e38d4719804f01020d3c1a6821b00a24912027c0411eb2013c1a48f60809f0d740278f5300823d640218f6d1c6a38cc298807b01fe011c1a7834d22d2014438c924507b2145c2fa84130a67117c25d4531809e3d4c0b580470a6224240414531809e3d4c7b880431eda10d47b785a303a2286a028c5310a661c62027c0411eb2010c7b68e351c66013c298853326c1013e7b885a5037e01047ac80431eda01340278051143651042f98f7506923d843ad83671092204c0e2544180823d640218f6d1c6a011c1a7834d248a10d42de543f83ba080aa1ec0f9226150ee2f1824921e550e634c82a0a86f05d409753cf8e3e4f3aa1ac0f902021252a19c68b09de0fa424a54318daa1b4c337542d808e01140de51b7832646dca16542f88b215e42b9542d832650b41ce51b78e2e46daa16c66d04d209ac47e542b88aa137c94a542988b215baa13c247041548ce3a99232a84b1f8c40154238e960d52371d2090dc31b8c32986e0a8431a2c27886d891cb1704472541fa2ee49de93b875c910b2214476541d91ea22a436451b78aee11948db541b8a2614540c9839d04d209ac014541984d2438aa0bc4110ea614d2a0ac22106ad48663e69218a82717fc3645411a3a6064c336839ca81f18343ae4399811e0e62a06c193072d451e2e29146a8170c4c1b99190a813116486651b184be46c2a03c733040250161d4833ca807064c9a0540188be12d29ffd3cd0ba14ff6185875706a94fee3af889d11954fe630a86af0db148d691a84b6a7ef072c2a785bca3c71ac48f153f586ba464a41dc1ed107625cc2e853f3917a20ea9f8c74f0f654c6e98d919aa4eb073c93a53ef83a216f29f6c87d11594fae124820aa7d310fc1fb53e78c2e1dd29f2c87d11a14f8e34e8677099e1b229f0c257070d4f7e2ff82d70d954f763aa8718a7b74f2448153d9861a43d419e817302614f5e100869305354f561be8776a7a7228c4645335a66a24029e8c60d0ba24f343af53cf8c1a173a9e6c8a311c14f2e38e917691a720bc46953c991521b2a9e3c7090ee94f1633a8794a7871d2c1b69158a56b1a4c95a53c186e60c2c8c852338f1648ca9dfc63100ce020a08dc4fb0a0a03d425f41198232046c9dec7690eca1c620a1c023003a050c98f5307882e104c8a79306a7771d5418a822106a51f9643987e4a7731aec16653b7820e04aa95fc6530cc2125224dc637257e18f2249c49b0cb2124a40bc0eb102e13529dac17102614ece164938ea763179410953af8d2617728a2c3f307de1a448a253ad8fe204ea9d5c02d01ce1f029d1c7e927454ea632d866d092d4e9e011801f033215f41d853a5834202ca9d1c1a102514e86084819b0251018603180610fd2218c094800b07c54e7e2d686de897b21cc3fd44b7896e12f23edc85f0fb54e7683184a71ebd4e6e0808504a73301dc2b05397891214129cac0fb0a054e4e3298661092d4e465bb854316d94e3e34c92cea71b149c7e7538b82f215829c4c5a520f54e1e30083e4a70b1db431d5383a62a04c42b1872d22b94e0633a933ca6ff0c2c99c537d8ea21eca8c5c75702a2462c8e8537b8eaa1aec11185f8a6f311f4245866e86b308cc018803f02b247c21a8c3590e160d429bbc52302794dd64fb859d14294dce25680d687230474047839103314dc608e8718a6df041c094536d86161c620f0c1e1040d4dae2d6855aa6d3175c10353678a32156a9b2c11102614d8e1a583470e314d861a68718a6bf17641f9535d89060fba9adc109033e04a29acc08f01754d5e40f8818a6ab15643128504a6a7021c06380af26a348743ef534f824e4c2409e534d862e00a240ec81d0ff1032604380c8a6534ca43f047ada18644443d6534b8e2a1c1c1ab53498f064d2445e885512061eb29a4c6ed0dea4d1e8cd9345a1c20e1a9a1c09101f602ea9a0c45f0aed440e8a6931f0a6a))) (q (q (ReplayFast.packedGroup 6 0x19e46ad918316e144f633a8d5f227a56be3c38d64a27b19ec6ad85c30d02330c3418b710cea357c33891b1191256ac6b08739280e30a418195ad07662f3435a825b0f6a035467e859d1a9a1e2489e55ad8c7e19149a3540786160daca0355ab8c4a56a63958830ab4f19c496d82f7075a1e948928d5b068a19f446295851986122436f55a5888a158a906c24b2419552e126863c87e70fbcaa583f2ab4710b407687c0ab4303ec06047db8882157a059c0e708de0f9c3ed80b29317262c2a3559f8eb60d9a0f8c22f0b9a075c0f8559d8e561772acdc0f301ae025c92442c984ce0b2492455998be61052acbc659097556562d184a509a9564e8a8943f0e660fb2ac8c68d0db9563e07c955cab1b036c04384a50b4e537c43fc87f09a9562e00f916529c15626331866d097d561e07d848926b1561632986630535560e3a4853ea23f093488f5581813a026c337557f8202093436b82feaafb03fc282553981f654e2abdc30f00514d761e8935caaf303d427e55778d661154345866e940705ac5015575889611c28d1d1a30d9d50161859404aae71ca494355718e021c243b948d98a6e1d2446c8534aadf171c2e287130e0e14d4ab6c435082955ae996810b26514e663ee87f1018e001409d42d380f64e62165c2d30cc60b2aab4c5c10d3646f23d3c4590d2a15bc38087a6a2d31a3c8b455678e061e9aaaad5550921559647a89730ba9556e189955aaac70dac8ac55618e060d52aafc0f72abb023c898541b8e2e506aaadc37306a9556633a92baaaaf02d4130809e94cb29946f055558d3244c424954ad820e52b2a80c427079e1284a80536f82aa4dbaa7cd4f3094253e2aa9d1f1111a1522aa8c4b7200a546c8a786b90975553e1f7951b07a612d2aa6d21d2a4d0d961b294bd02754dc620994e3082d047e08f93708227044c8c8554b8d221772a89c3cf2a2555262509512aa8f10ac8f8554583ae0842aa1d37901755506019842723e14d2e9a580aeaa7f10dc04154db8116536a6e9cdd31ae154f621a84ad082554ee4398064aa73121405d5537902a070aa4ac0fb2929530619094c0aa6b16bc0bc8562aa671114a9542a38fee04ea14cc2990cb60a8aa98c31d06c554be09e952d897a100a9afc02526bd54ae0bc94d0a7bb008c112831727b954a690581c4aa4f067ca8a5525887e0fcaa91c439082d1576101855d040d548624680baaa3f05ec3b684450abd547607b80baaa370f4421983eeaa3310f42ad551781ce11bc0575515811202baa7cc8831102218490e94f92a2710841ff523182ae48c409e5511849e020aa87c1590476543609d8367297b21343fc54ad82aa52f4a56550b81b611bc2529352aa13021c06d80c6aa0f189434386daaa0b07048f78366aa07023407780baaa03149c1ff54ff849244eaa7ec42709a953ee22085b30ac153e600380aea9ef0444a5f40118022006404154f5801e005c0414335a2ba04c2194c33506521c62a79c42109421352a78c07700f6158aa77c03f23e553b61e983f0a9d7001405754e9891a0fbaa73c7490e8e105a940c043079e4a02a72c4e91375538e35c85f8a74305749d05141865e4502a70c091012619baa6fc4a5018d4d7e21f935ea9bb0acc062543f847a50faa6dc4a3018d52a601794a8a9b300bc0b0842d2951535e1e785e508015356043846f0161534e0779130a9a300d407b8082895312a4257866ea99f107c1e783ff07c6218c43544b18d0e27aa162c4b1096619ba15fc2bf058a19baa66c1090642049aa65c27301615326013840d0449531e03e807f0be618ea13ec22d06c509d613a864504f9175e2eb8344a98b1f2ca61c84d06c508564118214a98308cc1b154bf82ea04c288bc07b222d52f69848128800321b48f8800107fd025e04b82bf01ad447e080911ea97700cc21491f0a6bb10ec9ae54b981160312a5bc6670b86172415080bb00f203e4103829aa74b038c9d24ed78b4a3b5a99bc09523593a9606e93368543199c1504e3d9c7a3a92974c6970dfe4ba2150c2a1267e0a7aa5ac36d288952ce71c81611ce152c63028d66a95f0554a56c107027552ae3838715035e0d6aa3cc5c5295651e2678c60119e152ae3068c598c0635c262bc5c30b8a315462c860518ad38fe0b2815d1c7d52a68f887ed0251396672c819d1c21529e01c80350541529600e8130a92f47c43ad9496a67f170c2e4933ea94705d42b154a182620cfaa4fc0ed01be38b2a4dd49b067d5276383871529370d54a4cc169021e04c2632cc6518bd38f671e83211cf9525e425836494630f3c5185495891202ea73fc033006239faa49ce3d0336396270cc0e301d63862a48ce11034238f2a47c3332889523604680d6a917220c26a548982f6521e21b8562a90b1fdc09e5483917a21541c64b319dc6170c2e28b30a9032bfc6aa8183192151fe0d58354a8fb05c4928547b9016215aa3cc5c30b8a35e4a3bcd6b0c0235caa3ac13d28e722242a34a318a3e28c2a2ac11102692cc6a2a8b3128e318143068b2698cb1804632546f81b647c29a5c7d5038545b62e48345040e01f48b6934aa88b170c2e494449baf374c6e8860d1bad374e30186051ba551b600e80ba9cd71734735546b82ae04f2a34c043007e392aa33c7070e2614e2a32cee31db61d6c7554b318b86171459886031651518e06784baa8c3) (ReplayFast.packedGroup 6 0x4c2c09d5659a2c6070ab2bc88310ca0f92b2ac6050e761d7ab29c6910bbd58962e09624aca3457409a55cd862a5732b27c45f0ae5593622f91dca5ab1cb496a4103819a040ab25c73b0bcd59260a881b4a3d706e40db80cd23d5591e2e086a5117923c6478833aac8b143438c56438d4a46f2b20c02707d6578ab1fc17f071958f6a1f831523a158ee2b4864f071558e6360845f0cdd58de0478198ac6b088c1a9551faa3e16da1abc75504460d5aaebd37b2bae42faa30c89122225182b19c88329e5234e46986ceac6301f431e562f905609e2b16d42f266a444ab15c67903da18349e885d10de229bab14c4c50d914f4e9e986c88c9715a43259226ac4f52640db56258e86489ab11c83311520ad436592af841a4abab10c20d06ba0d4ab0fc8670fa1587621e83ee9be711546f9561b807200d414c446b88d61b3ab0cc43f07dd125e22a8496ac2f02ac3428278ac2b112c23b40bd81f202f27d2cfa51e52068480056138d0a22f2b08c17326c90e9612f830d074a0e6a8f0c69f23c137f630286ca9be7137425d45dd8e6617726f4cdfd1bd2180c6f9560f8c1a37dab06c7090aed582e45486cea7a319cc9e85609889e15a2b03d4e1017546d61d391b4ac0b11548ee560381f20302b00c6530cc212421e9c3d307e943ae35086ca8bbb1a4487990eb0bb957fe032888709a957f62ee85e108660f4434883eeabf7012c2078028abf3090411252858abe242494255f78cc215da8bfd17f0ad157d607d955ca773088c9dc52f58eaa4bd26f3c6051bcd57ce02395f1808a06eaaf7d51b21e610e4a1d55ed9b9a34e42cc8daea87750ec31d90f2abd7157c0b7817b06a147168e28224abd31cec34d86050bd249f43af55e78cf209e286ac5dd21aa178aaf2c0d5037143ae0fd90eaabc7178ca1d8202abc31ce43a08d46abbf1a2c359845512da12d4a15834d0929477636091dcabbb09941ce55db88aa1a2c4b6942b092d19462278651117a481444b8ec4abb31cc418690fca9433cb47f093d9811e02fa99dc30d27b2044487a933b067d4f6618693d9040a01f412394a0abaf093c21c863cabab0bdcae9c68d0dbd5746111875526f60d4c2ff835d0ebd4f7e35d82cd27be17e2ae7c0cf096d5736131821d03c9572e57f8ccb01562ddaae4c5ff05ae1b82ae3c67b0e461742ae2c5710ae61454ae1c465005152ee11081e4a66b144c231856ea25b13cc89642bba7b63da416e82df12064cd44198041007a0aea99acf69120625cc9e78901113a4f6c3068739266a1d740b394bb1096450aae0c6b3097556fe346825f05354cd630693351ed1520e3c19482ab7b093c31e53db8d3a19cc7b4860d27b556ee12a8f66a3ff1aec9bd82230bfe47fa44cc8ed0c92226246dc50d11b548ee91d923eab73096c346866eab6f42fc9bd8439082556d628691faab671a843558d7cab6319f43398cc8871f1dfc3558259076622f442a8897071e1bdc2b453fba7f61b2a1ccc0ab1e25024605f8091073156be12a82db21ca3d9cad3c82f11f1567e946919aa45b13dc916559983a20f1a9f0c30327c152c630694b0a9df055ca7753bf8c5e4efa9aac44526a94e8e0ae93a2a9f3039ca7c5281883e4a021b2c15906c90006021800089af059426b524580964912059c427016556560b3959ea7bb10b4aca5231821648c27a4d1c327b938d67a48e34a96f1954a5b414380e2050a478c23d11e1564e01c95929407011c501540586d650123d3c57d0f4d53360af94cca9b70384a6d54cb81ca532aa6fc0e129bd535e21594d6a6ef056c9bb54d581c253529a9c0db26a54ec611793b0a70b093c9c252738e7649caabdc43d0abd555e21c9598a6d309249b454fb82f253eaa74c45b2aad534e21e94e8a91b117c2b7531984524c62a19c45728654f3e33993ce85431954150537f86da4dfa472c6a511c94fe634393f8a61b1d5498640c981b6032290dc24524354cbe070932ea65703b499548dd8e7e2372467c155119d233639f88cc8ef71d2c3bd413782e204da453c037114d50ae04694d2a54305c49b2409781e6025a027c03d009d0d36219834ca51303bca465259887a51728cfc7332541460e21992888573195c15c51678866459a8a8c03922a144f636080d505a90c46188957a913344441c346ef8c4e0fb2358c3af233d1916a8d85f688ff190c33886450d62356c23f8b710d061a1433c8d631986357c39791f724a64b6c1d18d4d1852322457b830303060e3442a8857240622642b486ef0a1234fc8f18d650b3a33f435984df08aa50ac36c84b524b2357223fd13d1ac619d46af95af227a358c33a8d5f05ee1ac46ad847f236232248c195a72b5a1ce4ad58d60ab4f0ecc5e686b504b60b328c1c303280e30a289ec6b12306356a358c6730cfe19ec6af8b711ac64bac37d86b10f5e3592358c67d198619ec6b186710ce6357c33f8b71075a1e942be8d4d05ee24142ce8cfc88ff44f46b1847f1ab619cc33f8d5f2b4e2dc223fd13d1ac61cbc975913d1ac61cbc23f8d65041a18fc338864516e21a1433c8cc31abe47dc96d9253074630a4a1f8d4d19122bdc18185dd030617fc30a838d1aba215439f92030bd111fe89e8d630f0a19c496d95b11abe569c3588b71287e1a1433f8cc31ab6170c397927f0bc647142ee848308fe185436f866f057a078c11255b18ce6)) (q (ReplayFast.packedGroup 6 0x590e3c09642acef10acb3b56418d225902b1cc7892c71570627395c0a7bb03849ee5595847656520a1c06902855b9e39f96e6ad2f1a2cb4b56898cce5a22a5dc31529754b8e33f92e2a70b11149c252df8e964b7abcfc68925b55e7689d8083008a12dabb6c2e92ed95e6e03c863c94df19fc97181ed14dd4f3633f860325c64f349395799ad5603cc0dd57978af65e5c3cf97390df619843db57978ca619643db87090add489e22c86950afa5ce244dc4f10dbd193644a889b244e4814326838caf2b137c25a579380fe5e2abc8c0ab1e795e3e2e286af0dba538417b943caa731cc41d590eca7af1a3cb48519f81563cb2100c2f70752467c10093d72b0a231413095392ba9185630a85de8f8f1f1c86f578d81aa4452460c44b11815e2e03b84feaf131a7c26586c8af0f1a6c3645785898216f29a7c107269d478633b91e0aeb71d4cbad57839aa616446af43f187a20fc2bc0c5431a915dfe2c5964eaefb133c33b86ceaef71a743644b658cee2d92b09c6a92c254b2635992c8a8eb056ca3a4c0385b6300ab34c6812cd15dde2df867d2eed5de60bf9340aeef1e0c355825911794bbe97790deaeeb1e0c12b86791179503e38f940eaee703a48f952cf8f0a4b3aa50c17f29415dc627385baaedf1c7c33e85d0a6871a3417b82992b0a4d0abb6c25b05354d0e14d93432ba94b4606a82e90d824b42bb5c1d12bc95da662483a917195d9e1789192aecb0fe446647db89e21f6abb1c60511c95d862bd8c28aebf060cb04575d8fe251aa325c1830c955d6e208853e93cf1acc34589e6aeb31a2445a57518af25d42babc28d02f616e2baac6590cc21b6aba9c7530d7617e23edc68b23cd0a362dc87db0b7509fe13f828d0cdd4fde9fb85bd0a964822ba8c4f10b7556661789598acfb1d7436485412cf95d3e33582d0ae9b095416d9616abcf096405582db070e1f1caf3574bab5a567a87cc3ab0e624b6c87c90eca59f1b049675739ae721e7a8c7d18f2499583622f960d219d5d2634686daae8f214c1c357458d2e1e92ba1c24b22ad5d0603b82fe8fa716fc3e9924cae7f102c1ed573d84e63cfab9dc047008a06ca192c32511e55bf6b7e8f68ae731c042b757378a1a15dcb9b8188a7bf098c9ef573788b2162ab9ac44309f95cce12c96faae631acc36f572fa8aa04d418d8396ae5b1e0c12b9612ae5711642be9126ac27112cb09570f82a21d5c38087032e1d58f639785e32c7a578ab94c2f71209577e26f95deae4f43847b457258b8a18cc77157238ce60b6c9718a07940e3d9ab41c7552d055c86047951cae3f0c0c193571d85ae0d741e4571b87564492358c6970d615c661d98f68ae2f07b497188ab91560c9ab8ac58324fd479e17891e6a8f751ec0d3571386061ce49a3c3b30d5609649a3571185b61b2ab87d6df23215c3643784d4ae1703543609709a3ba19b4168483b8e721dfc2df860d10755c1e34487a4ae0b45441a857038606314ab80c30b06d60d4ab7fc26705a95bf647f885127c15bee356844b23795be645a85ff0bd15bde0df83c8accf1144b3356f585ee0f1ab79c0d503755bc6905813eaddf198c14f56ed843a0d4a949d29b062623c41cf836b255a4a4c37d875528320e5c99d865b067e4714a4c835087d70fac1ed56eb85d20a72ae1d3352b8615bab74c60311b95b9e35185ec8f23095c3418790adcb0c2cb71c36b23215b8686d9419044923c68d88313073e0dacab18353293223c2900d2010f255b7e29c94890a7d5b7640f95a2adb70c0cb6cc259071937463068dd083ff1ccc0ff8340adaf08dc50d56d584a647fab69c3030fa64aeab68c25b05d24ee2b67c67311795b3607e96cb847e0bfa9a6c31526995b26ad096030dbd5b1e0c98188ad8b1a243cf432b86561c62b61c43b09690f5e29f843707ad0d0e01c803706855b06354844b26915afe05f93d904d646aa322c6af0c8907fe0ff81fb0449191630a864521e55af606a82caa7d34fa41fb843b0db15aee7f3819b1f715ae635984df0db915ce22c81930afa15cab5bc6ab23355ad62c290b8ad671d5445d56b1847a0892b57c69d0cea567a89fc7890d6a44fab56c2d7120949f6301927324fa2372b55c1bb036e5aa604a80d6ad4f021c06d80b0ab731ad4adc56a5887a158ab51c5390a6e143c20a56a180425492b21c5c108a2590a0cbc1492b4906560cb819523595a7e428963ead3b40447dc81a11e7d5a6e3989252abb7137caed56998d16137c24b569789be5a5622a8494ad270834b2f530b820e05549855631ab4a1114b1852cf8d2e4ba49675575887a0fda460c8c12ae91d3e3a787b0ad2300ec01c85e2ad1f077414e562f84aa58bc47a568d8eaa0d4a96ec5c125b95a2e3c98843908623e2b44c707062646ac0c7922b031646b2b43d4e1017d5a163328718ac5b15e4b1656838d7217dab40c3110e3159fe32686f5070d59f626085b6acf752649e153df843e4f7ab3cd151068159de2e683e4a78f1c049e35675885e1f32b02c4dd2c0959ce3a385f6ace31c0c3858774acdf17fcb36c6912b3959ae4768792acd3112c45e47978d021ab43cb56678d5a22f22fec049009617f26fec69b1bf959960bf91d6acc7113c23a52f383264bcab30c1dd0449597e34d86050e7617a2b2ec6930bbd191e3238474acb7488c0e1534b8112038c0ce934aa617) (q (ReplayFast.packedGroup 6 0x167c68392a5057635ea324c77f065218fc2df87310e361c0c38086fb0c92358c9568c9306d65fac8ac83531aea366430186a31166461c45188cb0f56355c8fd9499199a19f4bb785cf03ce0cec1d48b7904ae432cbed84690d9235ea3d5ca39146e16742cd97e11a0d192637d86490f561c0c37d836b06a6083419482a50e365f6c93996352fae354a939d7db0e065b8c37d836b06a6083419482a50e36166ca5097d71a891eae6a6836b0b3645640a88d3e8c931eac194863f0cf61ce438d8701255a5fac9398c8d249a567c47686490d5244446809779071549cea0b91c89acf19ec3069381279e503c3af86c90852059c26896d68f57359c47a88a911e61eac194863f0cf60a941b597eb24e63574a5097670b3e35c4680860d22e65932b14c60d2c515f8604d8d48af931acc25a570f87664f6aa50c7032dc65282b74c27b01ca09dab1acbcb2fd63542308c6110466571ab10c0ed01ce09e2a61d4c30ff1584e0e883c4abef116488990ccabc31c6c38195d0ab975b8c6a45585af8a4822a50cd432fd62f223dfc36b07890c2618487bea9031abca105417920249ce44e9187065218fc38186fb2dd25884939521788965dda50dc0ed1435366610682232dd235d26b9c69d0d562f4a519d2ad15551ed69bd8be686530ca43da85910e5a28cc2ca9634946728cc3da8595065128cebec871b2bee18fc33d87b50652505c46b85a114661cb4398870117ca34a42cb8d149a5303546b94b778e822c3a1bdc7030df60d4a194c72d2e1e0ca46c04331ae522dda194c33114661cb4194837b1b322ddc6944d998e5a0cc4194837b0e06167cb718d9886f728cc39687030e020dec5bb91fb1a42166c90b4b778e66577a1bdc70123f616742cf872d2c690ca61bd8a3307520ca21bdc72d1ac10cc63968d610c7e57dc33d872d0e360dec198839f075232445bb95cb04ae45dc47a882b2f9209e21bdca3306f60ca60e8832886f71cb45bb8ccb0c7e57dc33d87310e361c0cae5917711ea0deca50872d2bee1df431f85bf0e025204bf08c90a903095cb0993411a090deeae585891e524f64bd494811fbd0ca6399872d0e021bfc37e86fb0d1a0bdcb0d83cb06520de41bd95e12b0a48b427b86db0bfa18e2bf7c4c105e21b8294ac4112eb64a54986814f23955fb616b82d0af130964b33570f8f0e28cab7dc6390dc1578634695850dbd570638086fb0a7d4a9622f9341036257046b9c96d1ad533feb9495de946728cc3da872d1af21a7431f87311afe19ec38d87032dc65784acf4a338e5a1ed46bc92a51aaa28bc51987311afe18fc38186fb236e32441d98bd5249a33fcb71970111ea35ccaf0820d240646ba947d513251e53caa06c39f2819590e396970eac6b5f646c655f78e621cb46bf54178e5a4a4c64852838d721ccc39687010df6505c208854b25054a963da872d0e06166cb718d46a42f5b8c68a48e58c0223926b6c3a9053135ae2c5948c9acf493431f4cff8e661cb4aeb9634979f1ae411084bb096a034c95247b58e5a1ec46c047b3855646ba31fc72d0e6618fc6b547b18df61eca31fc7330c7e5f84645463f8c7e1ccc3d88bcf1ada1c6c3da88d71add1ed639987b1179e096431f8d6d0e361ed46a786bd19fe45dc47696430e9a359a3dac7b502fe1c04867d5f7218d1ed639987b1179e096431f8d6d0efa1c6c37d87b5198a45dc90b88ed076644446b7838d219e1bd4b7d8cfe8f6b1ccc6b687b1179e18fc38d87b51a9e09643be917711ea23b4888838b071a0ecc37a8d6f2cce1af467f47b58e661ec45e782590c7e35b4396871b0e021bec8bb88f511da22a4888838b076635bc3c391fb219e431c6b48d5b19fe1adca3b97888c7f1ccc3d88bcf1ada18fc33a86831ad22dcc3c391b11ade322c39c83b3233623fc3e18d6d0e361e4a2f4c8f3113a23d4901873b0e361c0c37d85e92c421d7a3d8c7330f6a35bc37d87b08f6b1bec3998d6d0e365facab1970106d6359c10697ed0cea1a0c6b48b7305e21ed41d481af07815fb61b581511a8245dc47a85952406356cb2f97671ad15fae1b59634afd323cc8bb57e788b215dabf2c4950b15065e9729417032e5d6ab1ac7030df658d2bf1c20d2fad102e205853eafc31bec47857dfa406179abeec36b2ecd5f6eacc83312ecd5f6638196e2a83f1cec33a8605283d5f5e33a965f110a45da6b6c7330e6235b2a58c69f0d422f1a62ccd6918b235e2a3bd4b128ed5f5630286011bd95f4e2a692deafa312d4be7c437082d54462219510af9b117cbc657cb86e61d2c3b957c985ae464abe3c1ff06a55f160a2837106a95f0e2ff92e2af7b0eb48fb570987b610ec08d48bf84c658e204dc1510eae1b0406a910903765c24bde821d04325f0498f853d0a72026c203871705a222fc1aa57c182f2020c21b97bf888212dabded18b23a244f4205826726995c2606a86c101fe03f4b8457bb8a220662bdcc01f00460662bdbc0d508be444c2059114af6b1044af757b38a1a492a062c08701895ec6147958e823f1c6408f856b03315ebe394879eaf5b1dac2948718af5705c4097511981561a1488c57a9817e4f64135839aaf4f007403b8132a53f099494f46478c8e1b22bd2d5c7246f48dc926485790aa215c43d880b0306598c2d381a491371a2c44d57a3889e22f2bd0d199287e17e2b92c5c32e49) (ReplayFast.packedGroup 6 0x1e2433284652d01206e3c496850aed118623080d3097d1f6e2df96ce8fa716fc33d91bb24991906429838c88f31bcc37386ed0dea1902239c4790c8611ca3d8c5c50b8618e2398c97325c51b9642786e50dd64d12372d19b0dca213a396c18325391bf637591768da30dac1d483c28c9305fcb6c46478492081218cc31904d20e7231fd4e101711846189810d06d60e7c19e45eb8d4a460215bc2db056d134623183da87c31a0495d43df811e00a21a1c7892c890cee1d697448673215490196e6866356b4ba5889922ed0ca60db809503750c260868039006e0d0215dc4e128c507be086830d068648ca0edcd2d1a490766185810d06d6558cb80949b29320ea4be39678832f1a8433a917711ea20cc16d88b1255e4e020c0c4552f2904363d882bb021a333c31f87311b0619ec3be83390b7e1c6c0c0924d11ea25cc2e783dd252632540cb8bd903b2359419886fd1a125e246ac41d9857618fc3988d8306520ce492688f3113a1c6c381846912c1065e15d863f0e62360c33d83390e360ca40868ccf0302493447a89730b9e23cc44e92030df61f6cbf58d652e0235dc234820d0e7617a42f586a5299d060615d863f0e62360c33d8339249a23d44b995c703ce22a49018d7d0df60dac0cb8bd903022dec1d4833b2932558a0cbc2bb06521becbf597012d2635da0c0d5b32e21043615d87311b061c6c08688bb11c1043615d8b0307c223b48888891032e2f6419483390e365f646a5873d0ebe0d740ec863f0e62360c33d85bf0e021bec0868c9503de09647628d091ab24a948ac410d85761cc46c18b030c7e19ec19c871b07c223d44b985cf07be0ca4bb788ed11225f646a5873d0efa28fc51d831d070613446ac93230fa658240ed810d03020c22268c2bb148228f48db4197832e5f6c0ec43e185761cc46c1871b24ad065e15d87311b060ce4194872d0e361c046b2925711e622741f084c31a1211a46a581971aee1cec15d871b06520ce46b287311b06495c479889d07c2168c3ae44698e7a43da1f0c63f0e360aec3988d8324ae23d443d84670cf61c041f0966308ea3564224858b0add0f86398833903b2119c1f0858b20d642f436b90b487c3028419483390c7e1c6c15d87311b06495c47a89732ede079c16b83e083b318fc15d87311b0619ec19c83290e3635f40ec8d6524ae133c47a897310f622a4bb786d10c8e079c16b80a107c309cc6b68b7a83b30aec3988d831afa18fc33d8339249a23d443d88a903b2134436880e50c8d076631f82bb0e62360c33d83390e360ca46be924d11ea25cc2e783e1147e23cc44e88a911c634240ec869b1aee19246a5873d0ebe184451d88f10f96213431f832905761cc46c1924d11ea25cc479889d06721c6c39e875f0c2223c4a9841d9857618fc19487311b0619ec45488e31a120ce438d89730b9e0f84bb792030efa28fc51d85bf063a1b2c36480ed046211a445e81d91032206c43487c911e2352ca8986492c9635da478c73d0a8a1d72471c69f2c5122ee3e192568c930aec5208a3d0c9109c621c841483df1e0cb9941d9846209c40ec81ee8e67077c13646fd8d1613c422c857909210ce6194863f0c1a0aec6be863f0652180c15d8d7706721bf4471863f11e219ec2ff82bb0e361ccc68489eb09ce1a3458186e116f602ac16b82f122ee58bc5ec4733857628f437d86af0bfe17f438187330db21b6c27b95848e671bf4471844b057618fc478867b0efa17fc2df871b0d1a2dec58180ab22ee23d443d90c108ea5fbc5ec43398dfa1ccc37d86af0bfe17dc1a6863f0e62162c85385cd20620ce484b46fd91761bf415d8d5905761c0c6b2858d12c35b8c6a548bb8bfe2584a4088ba936b417c2e6901c92cb01ec8a7943492c318fc1948603057635da37ec63f0652180c15d8d770df617fc37e85f70d5e22ea37ec6fd11770ca415d863f0c1a35f237ec733069a11642ff86fd0d16258437d85ff1176116437e868b22aa078c27884ef12ca1cb44da80710ac6236a4dac40f009657da4b2c7010bfe1bec45d84590dfa1a2c8aa942909121bfc26f84ef0826008422c804b002a078c8ea896526f609b24b2c4df09ea13bc89f83a9118a035c11e910d01052586bc7849491e30aec3988d8291c70aec3a68cce91af0b6c9c048a391b645d421b88e28f5745cc8ee46498e024a0c273929485771c0c15d85910b2a1924b718d3c8c93192415d85950b42590c9498c848c930aec2ca85970b42192419487310e361c0437d87ab2fb233e45e48d292e025284bf18d448f571cc4b218d488c930ca415d85950c7e1cc438188a32b950aee15d8649065218fc94987ab179a228c64447ab8df6558c94987032dc61eac19482bb0c921ce431f8731063a1c6c38091fb11e22ebc64289b5136231bc355859f18f2493495288f511e6235c64748f18f561c048fd86fb2ac61c0cb718329057618fc32487390e620c7438d88a312ca25845e48bb90b3e2ef492692a511ea23cc5e98d7311af25cc454889d1acd228e39c86ab231e0ecc8cd47ab857618fc33d86490e361c0c3d588a32526235c64348a38e06166cb7187030c921eac15d863f0cf61c6c94988d719091eae5e596e30b362f2215dc6490e621c0c15d8d570b36572a15dc73117ae1cc437d88f119260ecc12c86ab065218fc18e871b0e061c04b718d492ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x35e438386ff0ee1301e2e18deb0b8a37d43ac86030c663ada5ccc5c31bd617146fa86670caa0dcc1b586331af2511463386031d0239d40f683bb077e2d2614d8b9a966738c475f82af1d352a4ea788a8f8882140a53cc2552e45269e22187b08a7b35f46c0860d1add0fce071815d0342070215bd1d90626477ca1482b7031614c4b448f3104421d5c189922b229a43bc0a895fb2b810ade79891df04825b841d1853d07e60adc8ef8f3104825b84189853106ba08343ab922b02a246c4b7297c507720eec4d3937d16f630c46bb90e50e7657a44798d7d113a2a3a4d3d37d07e60adc6c1453d87e60adca05937d1b010fcea0581510eae0fcc29e87252ac630b229ec75702a235fc1f9c7210e3a558c61742b79e62477c1ae820d02a20adc54983f32bd214f43c98d7a8a7b1cfc47a88f3240622743b0854114f10fcea058a931af20adc1898f3123be09044d3818f2dc214c43ab922b282205448d896e52f8a0eec1f981bb019e020c203853d0d4a152c6b085e18b0a282a1f9d43f1afe1cfc10681510eae45e447a92032dce23748d783f90bfe14fc380850f229a0874b55807b07e617846de859d1a5d2a4e15b8a931666477c79882412dc20c4c4d39141281614c41068757245605448d896e52f8a0ee41dd943f1692224c37085ff11ba22cc3e187931afd2d2628c8fb720d214e48178fcf201e00bc0aa88cf046203a4380850f007e1fdc5a491f12176107421583f321492cce18987572f8a477c79882412dc214c43ab81510a8214e41dc83bb0a1e2ccc5a4c537037644ec06795569667477c79882412dc20c4c4d391410a621d5c915941102a214648d896e5077650fc370922d0b0a42f48358fb91fa240448188431046203a40178155119e00fc9324a93856e0c4c79891df04825b84298835d0eae48ac0a88a932f8a0ee41dd873f151d2a4e15b83131e62477c12096e1281614c4106875724560544473920311ba29e42ff817b11260ee43704893888248b42b146a58882483a15bc77f06263cc48ef8241134e05fcb708393281614c4b44835d0eae48aca0881510f160adc3528df71b8646c4be283b907761ce45cc8a8f11c2237c449859d1a6a026cabb8c090ef233cc12a844f2c121a148df46a5856e0c4c79891df0482269cb708393281614c4b44835d0eae48aca0881510f1646c4be283b907761e4c479889d15263704599859d1a6655dc9ec86a495271ce4547c1bb0ec21d7c2a085ff0a6e1b8407a843501050ade0a887572ac635c454991df1e620904b708313281614c41ae820d0eae48aca08815123620eeca1f82b71aea1ce48bc88f3113a1d843af85410bfe14e429b87012bf90ade34e81511bee2e5c8bc88f5151e20cc04d81bb180e030c12a82b695270c4ca0585310eae48aca0886331ae22a4c6fb8de31b82317c8d8859d172e34ccad7809b17a12a4e34e91df1e620904b70835d02a21ce48d883bb152606ec5a48c6118aa50ac30693d11e8209cc9c04a93a3be502c1ae91b1152645e4479889d28ee1d7a549cb992c563792547cd330b3a3702540cfed1e2209cc7fa4a79adce0fe429b4a0ba022169c85a4a01a02242e42d490b4934f577418c822492ab194cacb45318626504450a89150056436c8ef83b90a611d3e7118e43034239da298c02b232a14c43a792ad134e16744c245318056436c1d085308d4b16249a28f3e8a6314c40a8831300564bd486d874f002a01d48ef835d1e6208341b983b90776465420a8a0b14f21a944aa927d12991a9635281ed140129e601b803500723e3c78b81a11fd928062ce8a00941700e401d8075141649c4ae085e094171a1cae096908d4b2a045478a9314161cec9e6872121ca1a9453c95e911ea2a1c90186872df114c68fc802b805646c449c402ba3623cc48ef8313282200ac96396e506e6054498b402badca477c1b991b100263cc412082250076054428c83a321a2196cb1e90ff2b8214c4208806f006e00d4015800f007200ec06b804f1ec63ea47e29025210e3cb484c80db02aa233c11a947b8856499298bc01304820894037803900761cd4ae085f30bbe1a44343858905fe51ea963c0131e62477c120822500de0c4ca08815129024c5c1dc947b0b0a4b1c2c4547b806a00e4818973d20d54b1e96396aaa62f3cc48ef824106e6004c112806f00ea0c4ca08815121c6196c336947b2d2256f4a5085850b1213c498b54a1806e00d47d28914a9030eec0e88585212d51ee97296aaa85305441cb83bb036d49f64a3927d12910c961929176a83f073408154178d021c74302941d24ad5036317863101054d1680881a1033a3ee49b28fe6a55f1bec38090f6a54b3dbc25390aaa53b1c74a0f52838a1a50a2939c7490ac5498603680690ab547d6359804b008a11548fa52338e5249828eac437088212d28ddd1dd10a65e328c7d335222657128c0c61d2ce545ce2c68595194d453e9558843064d44fe01c94fe861b0c34a064db5a27e16542cd8db4a27f365c2c88d8aa1ef011c025853e9b33323c0c9942d145246da6b6c6811991359e05d80c10d1a53826abc4a526a534a6025953e9a4b095c1d98b798d561b9251cc6832b3d258614688f18e121c5cbe248d38b760a34220978a9177144c2069708916319dc35082db11a6585a44cd47b0719214e21a84168bd71d0c2f5484f821a) (ReplayFast.packedGroup 6 0x4f2a05c3cf07fd4f463fb886d07fd4f360748e9e9cd7089c11c823b046a39ac74753bf884247c273dc42523e104b6b2c812c9cd7199c2e186550b9239ec7359444a66f067491853178f924874920c19d2a29429608494a89cbb2bcc57d83fd15bd390672e819b1c813b0e02392409d4f1c9cb8b4e8b808601047454c6582c63a9a62ed1c32955315e2e28c5718ca42943068c5c8b9f042ca3a45b5a3861c1c38a835a87eb3b0c99b85b524b21c1c32e86650e26170c1a68535096a3b347688edb09420fd22dad2590b6a4c5c2e74b3396663b8a9d2c5c90b8e011404680290e261c540d781ad024131962e28c6518ad173e32a865d0db23f7477185cf26a3375c6b05337a66e3b0a9a7c155269d346e24e85971a353ab67568a4ea30b170c2e286d723094586a328d791d673b8c5998ed087eb147c2d183f49c9b0ecc0914e4ba2c2346a2e7ced10b463b6a1facec31d66496468683f50b9d343e687851f0a42392a687cec90a4e39322e7c65d0b8619542e28d0f1a22345c33d872322ee23d44b985cf0bfe180430186d91fba35e29a2c047022e0f7a99bc43b28b94c5e2e185c72a494b569a880aca58f50940c24d75886e35d229dc7070e26011c025853aa5870114961527d8882156a6f5c3bb1bd549c6244858aa4cb3a243d04dd78b8617146eb5241821e46b290ac6552429212ea5291309043056461783671042212a915c4892b41485637f879ea41f01f49b24f31808a3cc2429c5c50b8e214a8fcc7070e2a51fa1efc5c90b8e00d41ef51c3847e0b048e151df902621248dfc15f298145ee38a86ff13e20cfc99f4df7852a50aa617c22d04210c9632e86551bee0c9461786da864b0c9432a88b523ce44ce12189a6864b0bc41b98325079143be38386ff18121dc2852c6030c0235e2817c7070dfe1dc43b9817528193f3e3328655286a1254a7a80b895131c1c2e185c50dfe2a243b84e9b9d36012432e8667242a3a6e38a8e9a9e6300dc2e485c7012a04440144eb7901e07021fac5c30b8e1bfc94383f49ceb39d47364eb38b86171ca2c4e759cc6179473a4ead9d5a3b8a757c67b0e4655949264ead9d1a17947664e9b89ae5772744c32f28a539fe7718ec30b9a3a12697cd2f1ce9135e0c5818f2359048e37f812309ae47dc73f8e89049e0dcc4d38f309d13048c26b86ff23ee39fc38387151bce0f241a98325185d39fe32e86550db63adc6f34e7d888a34d271cce391c6f06840ce8e369bf3093c4d34d35849a1ec226bcdf91a6a093c09186c50cba170c32a85c506e60dac31c89a71d36511421c84451cfe3cc473e8eaf1d663ab402191e70dbe30bc1df8e891cd208a425084d69e63197432a83b90dbd3b1e90e93a49a6b37e40918d351d6f197432a83b90db534d669a8eb69d83199c32a917a9d37170c2e2824f1d353afe32e86550dbd3a6e21f86389d03382c73282731cc139ae102832d053d38f612182249c73490471c4df98246379c6fc8d1d02461c1c38a835506a605ac32e85c30caa171436f86db088603fc12193bf0c7138c611982371cf537de2e285c91bed37e62e281230e0e1c542e48353079237de17d82f1044937d617883c89bd71c1c37f877285f3170c2e48039048a0be41024d758b8a171c29684169a6b34d46ba81231bcf1c1c38a82fb05e2470c1a94dbd8e0e1c548c897c50ac134d669a8d758bfe1954091865d0db534d61dc8eba9a6735dc3018d809a5f39ac7304a879036162224dc249227e111424d4123824634bc543412382462d2637f883082472d240914d2f82460dcc5a4cb492e4933ce34d869f1a6d31867638ec108de385a191c3030645317e7428e9f04e6388a62ace851d560c847214c2f8486470a5cdc5c30b8a01ec03c863684e317142e38270969317145a44b998b1a36fa5a4cb490c1a18046fc4b498b8617146f38dee96671b1c74f49f18b861724144824504090c9632e8667185e515a091c5c31bd617146fa86670caa1724091832521c632c44f883cb06de0dac5cc8207169127c65998667064a438c65885c31bd617146fa87150b921bfc17682e9040a2e6c5cc833d13e2319a599c667064a438c65885c31bd617146fa87070e2a17245998b9b173251041a94b9986ba0dcc1b58d7918ce1c7c301830314dd2cce59983250b8637ac2e28df50e0e1c5417991c306a60dcc6bc86031d6d2cce2e285c30c66048c19283730b8a170c31987070dfe0f2c544c773088a4612192c5c50b860c943198373150f1c1c38a8c0906a50c962e18deb150a2a242e28df50e2a2a1c1ae837306d62e641dc8d79288a319c39d871f0c063a040f58e9b03da03a45cd839525d232c459c8dff060619ec8bb832511ea23cc0928973113a44d42e784290ec52a2e08b9336950f170c6f585c51bea1c1c37f87711af2180c77141238b8637ac5458a870b8a37d438387150dfe06fc5cc8123077a0d541a9816b18121dc46bc860318aa317c10c8c0d035e2cca62fc65d0cce44cc8e14c55877a19743338081238630be0d782d098131c1c2e185c50dfe18cc1218c078ee604de2228636824706fc5cc85c31bd6199c38a86ff21c6301c6588d79181217fc09192e91bfe19ec3918137067a079c91b85d0826f517c63382a1026e38f2091c5ff0b8637ac2e48b9b0c8e19fc96a8c670e4e38f418181232e2d30260df8b99180e)) (q (ReplayFast.packedGroup 6 0xd401c895c925f257c298801512ae1c943468681006a00e446182f712b60a7418182532e8d14c62988309145224e4497895f802a00d401c89630766257646189b2925f24bc00a895d0cf626244b18a210c2a28948e488ff10a239b48d889b292bb2624392895f251a25724afc78d0e72257a4fbc6af230125c612f94a692bf24bc0338a2e8f2309645bc45318612257c748801513ee25c43c889cf1b32298c298859b14a527de7488015006a00ec4b189e10f225a5c4d989f70a622982748c71d0e4a267a737c7251311257e514878d00ce1a2c4f0495d802a00d401d96b723362574354969712bd39b61d988d49cc700dc01c810d073e43d230ac03900761852497c68b0d1a24ba730c3730eed395e0a883509cab04341be87709c9f254470b89469c9b00e401d86910bc5392634e86ca9c8f1a24bd74e3b841a48fa00ac07100de01cc03a80149c5f1a5401a803b08b215f424c4e2d83da2622132c265044644f2714c1ed1e2d387e34385e29c1f383c24c4e118b7e48a21ccc1ed0731383e22a8502942b3bd47c2819d1ef928460b18f9a93fb035470749c99392385c4ea4339810e036c96a80c4802b1afc7088083147a27f470880830672005450a859b142128664cc91e68f7b16fc8de88251ecd005606a80152c9a5f3426084170eaa4dec11185ff227a0b2c129825b04ca0b5c36b9701142226cc4c4893914521654181869d0cf22864366976b2d3e232219cc9fd01aa384404194f50022054429891db221205fc71791750f7a0fe4b7292d113662894714898912720c0c1b9825706a20e34106833893fb384404189fd26ea384404180151c76054470f8531006a00e401d9175082a171497a8e271c321c0cb688e2d224e158cada857b127224544f083b1233d38ee4fe8e11010627dc530c59f142127f670880830d7e28f24fdc9fd14c2165c4fd4e2f8a6206624c8c4150a7d26164c2859d132138b69bd86590cda178c9dc82f10c7938a62b188db0331389e9bd82230eda0d424fec5910b3a27f270fc75702a214e4b51871725e9281e50392e29c331d5c086830b06851e3e33a878e9c2f1cbc9eb430986160dac1844e158092011c38b870906b538460248045008e0b2c1a883bf0375383e360958905a901961e7806510e64d9c1ff4e0d81e65b2a6dec0f51b79381e12184390be618da1f8c43307e1380e0c5831b2bb936f621a84ad09fd346e016803d28dd3176070954098034c540868334931708fc1a84819a41607023ded0e902a2236c06a91708b9b0c847d345b58e060d4a090c58b2fce1612026c04d1ca5016e2208dbc809b515c090805b009a173497485b50b6249c22dac05b009a173401a86670caa0eec1df829b291e4e942da45cd809a0484ad084892856016c1df85b59d2e037c717412180b6013409094570b6a085601a93a48243515c02d804d024208542dac3bf293e38a40708e928243523c02d804d01b2199c00e83bb077e23aa02dc00d00b639bc07080ed1c4e16d4732405b809a016c00695871ce5016e026805b042a06ca02dc05b001a013400e94951ce5016e0068e550216013438987150b86172473780e101da389c73282152856486c090826f0b9a003473091c31cc6016c18e9319275a20622e6d45328ad085601a85c90b8e4b0a026ce2301ca1ef44c5804d28ce214c10a8e911c92039474a852307ea0f3c06d8e290e0e197438987150dfe30047988e57021617349e84c0181ca036c714800d1cca38ec579819f035a395a10ad4571c46036c006821523860efc7134215a8ae01348c2898b28ce214c006805b00be01741fa8c01077e39c47318e751cda0f3c29184032a5e21c400482149803515c00683bf1c8d013671180e501ce0034737804d1d25262e71180e71da2300471180e501b638a4a14898b02f211043de87070e2614fc2ad4c01809a262e0068e768f7b388c006898b0f7a16cc2d68e7293171c1c38985391c4600346008c5d1a36262c72385b11c9d346e73885b11da9262e2d080e501b6003402d805f07ea346c7138e651cda46148e183cf0a4639d44c584029a3716c476f4c5d9c461ef607280db01ce00343de4c019c46039406d80e7001a214c3dece6f1c5a317474945cd8f6e206c68d8122810b05e493e404d877e515a006c05f07ea038c06e93cd2822386470191852386387c70794291c2e0f3c2f2800d1c0e0134704810b010a100c25e946a810b50a42938e16809b0fd4a148e17079e3cc470285272a5a233a006c0e328224f3470c91851c3e037470191c31c1e50a470b85e5009a0114545800c809b0fd42e185c500720134536400da822038c0068e10809b1734706400d801a00dc761941101c64f3406e8e032386383c70c91851c3e50a470b85e507ea27c470685cd0e0e197433387150b86171470a839d191a03443db8e4d1801003607194111c124f3406e8e032386383c70c91851c3e50a470b85e5008a0fd42e185c51c2227c470685cd001a29b40a591ac801b504407193cd01ba380c8e18e0f1c1a075c1fa8e19230a387c7028109033650a470b85e5079e013402f8033010a00343de88731006535c201859903094f4602d805f27a1504606e94111c6550a62569424a82350443839345279a1c548e1835aa84b17142e3956ca82302340228035235a06fc0a581b6a30b110c8c253d1a7a2) (ReplayFast.packedGroup 6 0x445c9aa4a3d8efa59a251bc72714dd28be3c096668c8b1a1c3224a2980664a02512c00f088a09349094a21a9be169cb2d43d587aa54922ebc10d0bad27ee07593be93c311bc4a449d582aa041c2938007290917362d185cc93a3103c4cf49cf82ca058c3b049c98096011c2869582936b47eca1784592b6a460c8948435086e452c24985b70d32557a4d9d0052d2d26b60ba94a3135a1d242ad49ad82ea4e0a1a0c10d0681268e9108546933f003c9a691d0933b187c7824997811a54724c4c00f2a2126162939230930700b498b40078fc621b4063800707fd25fe213803301d6058c3e44971805a036c3e0496388ce0f341f7437586ea4ce24afc07b00f218ea3b7c00f0e121dbcab8824f252d25761a892d906a9256e06a86c124f5255e39c873f1b81254638e872518592536a1795029293038c9204947805e00b4778494182ea30020cac00f032a0d0a49fc73d0a86503a49cc1670f9f03b43e7492f86ce24aea5e813e924f0abc1569042914b3d747ab82ab1ec918fe33c825505b609da193cd6f03da1c9c33f830304ae0c9c9719717114a22bc888882f071a09ec0cf8b02864f18fc6b7867f1b0628fc95d832384ae0c0c0f687270cfe23d447988ed12e620ac41f911121b209dcb74827b06460c9c1c6842b046e067c0af90a48c7f17fc12b83031ade07b4393831d04de048c3c289270a7a34cc34486af0db60b5c17d8f67041620a44129025107e444431f8327071a2c0c0cf8f16924f17fc3948830923f3ea40d08f2c921b00840128198906706748af47d381ea4dca05ac69904c202d414e47c780624c0a15ac19d05691ef60ad813c8ca31a5c14c829f03be081a31ec00f0106483412687708c2b003c080911f241a1dc2308c6870c4a56722e6c1610a42151c44488ce8613067ca6642b5805a038ca774075905623d43ca400fa6fa003a039c66d092901c616d95ba80df14242b44067ab4e437a01dc727259900e63068a78801f003c51e40378f02194201ac6890dbd00ae33f87bc802b1acc2739400802707b43e393e0801f185415a800f0bd200ac1d68697294e097c4e883b31c2e29cc0338d790ce6198c129961b05ae0c244cf86ab08da235439b873f10aa588c53e400f927218540338309001e004c15a803503da20ca009c99d05b6249a007c61500ce0ad4184802b006a01bc00a807305fe385c3c2800f002600e401d8075006e267c4938729136a41b482886370746243413689830d2a4a1c8a387d2806f01bc033801500e60bfc0158037007201c44a6901d1f320c841b9904c80e3185403382b5061200d4037801500e60bfc01c8e86806b01bc00a807305fe385c01b8035007229c44a3899705b640747cc8f210642414482683bb123e06847fa402b856a01c41d1802b0d2e25c2015c071056a01cc03380751c2e1d6431e83a30b9a01bc00a82ff00562884306904e805700ac15a45cd856a01c42e6802ba602019c00a802b0326294c2cd8a628b9b0ad416b861100e2185400a82db260200ac0c9893f0b362502038c2b50e720c2430a85cd00e20b5c16d8611125611b449345cd8e72019c30a89cf08da2672038c2b51c2e1ce4184861500e224bc1d685cd139211b44cb45cd80e6019c03a82b51c2e1d6431e87390c2a1aac01b871f0ce618349ed86cb27f60ecc465897f10ce17342e8492f80ce1854038801500de01cc17f892f1c9e5c3c495492f80e6019c03a82b51c2e1d6431e861500e224bc4e4899707665bf2497c0390c1a4f6c80d83b303da25fa48ac19f1fb1019e03382b580e228da033c2b500ce185403880352f3e20cc1398f2d074624bc0f68915139124be30a803512fe24561d98f32906700e481283a30072185481383b313650ad603882b5146d11b61819346856b0c2403380391c2e0ad48128e2d14410ad630a86ab00ce09541848e1700e20e8c236899713920ecc9f0830310aa4d1c41987390e7e0ad45398e3b14d911b63bf86150d56019c12a8309074600d401c803b0cfe2524497890d03da1ef478b846d2051243630a82550d5624344bf89152c2d252600a8013001e019c137877f0c2a1aac12a83090d120e8c1368785006a00ec7179697130a19fc01a8039007607b43de901d1d0a1124a188494925f185412a86ab130626b47b3891587661eb44124067806a00e403388c51271230e34487918e521e82033c0710f22254434688c300ce2a32461c071006a00e448a88c313a9245639c861500e24d1c18183a913451e461d68790921f15b40cc47d39c5e27ea3c8d79f0d1218543558927074624ac1d98259060623549a388550e721cfc419894d24762522308c3ad2c3517a639492ea80e300544b185e91cc6184448780710d3a1e4416d93810bfe1f4c01c803b2ca51e4630885e90f2224e2487c71b0e46393451047d3931256bc5104791806a00e412f83a12871184603885e90c2a00e44f086112362262449c891521ca569cba64615802a258a2f4c0710cea00544b189b30bbf0ecc3c84531899e42d2038ca29002a00e401d892f061201c42ed86870bbe18544c48a2f12c624e42f185ff144a439435585e880e300544b1892f12720c2451082550d5614c43bf807100de01cc03a924d0fa623d44b98957015611b486c890e92af493447a882b0a6209543408e2d04f524be18485310d02257c4978e6f264a))) (q (q (ReplayFast.packedGroup 6 0xb4018802f06e61d2c189877b287e0d5488d8f8d1de63e2c246858a80af26c451181a900ae01641d48a35034e242c392968b0dd1069e51181a900ae01641d48a35006200bc0d385d3130e1c948a745d3805a00cc0178301070a0dcc3a5835522363eb477b848d1f55069e016802f034e2024403880d12e620fc47c85d30dd2265496b85d50dd645dcad5867513351756016802f113101660d483b1146a01644a185d5258a254a2ead6e50b2a24f202cc03307ea00c402c825304ae09544e18959225e275c2c88eaf0b2e27044e389af0d2258e202cc683005a00c402c4057944606a4016803100ae0ea42f289ef125a26ac34185d48bcb00b401880330bca28d43408eaf0f2a23d443d882b08e646dc23b84c10c9e09ec4a289330c4a1a1c45045e58e4e00b40188a6b13a62a0c4a782570cee17948dc827a8e4f00b401880330d021e5447a887b105611dc327827b128617944a545d584ae016602c879480af288c0d485d50e4e162c02b46e98e4a1ba2393ca6b13261c9c4e14057944606a42ea8829076220b44128057100a48dc541482d806256a44168295206120b6016803100663c542ec8f3490530ec417b868d105256ac4124829805a00cc33e8805115a219c43e88f308e646dc92684c12e622812412c825138d20162e9867d100a2682412ca75132a1c9e39283e110861ba22eac031005e27bc4c091cb135506a60168031005e17a41d583a3104a175472397af24fe19c4393891110ee095c13d8829105a219c405887d0352241c45589de920f00cc4c990d914d122ae019802d0b4e11ca43bc9ab1386273402b89c68bab1e7401680310066285c4ef8913126e261c4d891190d0a095c433880521be287c416887d0bca11cc8838a27098217544fa48258bd21ca49298987142600b40178913126e26c412b81830606226202bc05727da1796016803323b5175631288a08ba700c4019867b236512c6819902b0bca405219ac43b09fd0166ad3827a80af19cc2e940558396073c0414001944617540008a3480a7074493a80530b7900065168001258a28ea000ca2d104a248450f89f500020154316862b123a1cac01983f5005e284c3c4890700b2155c3b289bb214a033caa8805680b3241c4924057866a3ec202aca2d104a56a450f405389c63b0a000ca2d104a248450f89f5123a12c439585a10b3629440e8883100a6015402c8057006200cc2ff88771156000440a81c5201217647f648ab806200cc85085d9205521de33a8a230d461cfc029805500b200cc1fc90050bce40244599187038a21dc465881511565c34bbd44b18c4a12c2492c74b06e61dcc381877703a22774be290430b7924864128a1f145a167c507891d8a9a1d24395921e915700b401992fc904b288c2ea8825146921e63b683ca90eb0dcc1e14825806200cc75746e9806200bcb8f45d5945a209450985d5115617a40168033126e244c50f8685224a4bf41d188751362224488882571d8917562f495730baa19f433f892c8bab17a449b88ab104a21e41d583a31226284c01880332232219c40285d50dd225f243cc8ab104a230c509802d00664bf443c8a2710ce174a455d57313bd20962f495730e5200bc2bd979724fe54e472397af21da19c41d18727104a26ac4c089e913fe27b2393c031005e24944a289290e4e0c0c4558804904b00bc48888251362269454289ff14ed244601789211222242c48e89ff8c020c0c72748258d461dfc2e080311362095c86f8829104a219c88891bd089627fc40285d3133527fe4ca89ff060658fcb2745d3806200cc30085d2a3b7133c2394805806200cc39385d48dd31bac374802d005e060c0d394611009472e3928303229d46de01680332c2946ce39185d4a05f056474394bd2285003e007902e8d4b003c3524a8b801e2a2a74dc00f1d35135e00784d69127003c44951ad801e5032427c00f109d34a60078d28a31f003c8c7519f801e57da8c0c00f252945c600797b6979f003c5e746e3801e1b8a8a9c00f2f814536007979ca297003c9645145801e4fda89dc00f2699444e0079112a25b003cae15129801e58b22eec00f0bb9448e00791b6a23f003c8f55109801e44b2881c00f2459280e0078a028623003c18850f5801e4832852c00f29c9413e007941aa087003c88f5029801e511a813c00f22053e6e007931e9efb003c8a64f67801e496a7b2c00f22a526ee00789ba9ebb003c9094f57801e4822782c00f23953bd600791b29de3003c8d648fd801e23f276ac00f227500a600780288107003c0414ec3801e448a753c41f00c93a5679682732049026e007809a92df072c4b74e938a26143420d4e91801e11049034e8782b204ea737c7492f5920ee33f883a94df043453749fb808627ea2e6c42d0b9920ce0b188328027095c0094821845a2082471c67311c5076e2d081da9cc71e04bc44e4f8cfe3a9a726c70f128138ee3c5929e98bb00f462e4a0784ae281a6f3c3b91bcd38be177941e8577115415d4e2d8e3a5f5a70bc41f281538361608e0c9b8308a4aa24d338ea2558a287c50f2e7d300634e94b0818b036c0624b79821a501219ec10d06790cfe086833e8e6b043439a4a8d821a4da253ec2ed04320b2a539c2f7074256fa41dc721107529c6347963c94df0c2ca4d4a6d821a4cea531c7212c552986a2e914494a7) (ReplayFast.packedGroup 6 0x323c4db8ac300a63224267894b175e0dcc8f492790ee617fc2a0855327c63d9c46883c90f8a261e0df85aa80a709dc1d189b70be21d24394854d03a2289c3b98c8700a6167463c45f1a6fa09dc1d18c94882309dc1d588430bd21ca42f88987145e17c4be98277074610446374a6b81e203cc1e44a69808e01241a84a51a85a06f40db80f1010528d63a483731062054444c862d12b928be517827707564df460d827707561ca49298c270b2230c2517c277075628bcab98c28945f09dc1d58c1a86ff09dc1d585e904164fac1bf91e8945b17fc9f14a278af616e2511c87b234d27064e09174941f18b450745f18d2a09dc1d185e90e521e1496f8373106205448c885510aa6515c1a88317062a01241218ef5141e020c11185f10c2e073433789dd04da5a84a1a4a1f8e524b7c1b9883102a215442a983511052285e02482430105284e7b383c8941f020c0e6874902a227747b3895c87ef0fc4b6183f6940b1d1c8f449ff84d20c9a4facb0313df166c57949ed8a122db24f4c1ad078d275e27484e30105274e4e985910b2a30ca4e9cc410b3630d24e3cc531896163461f49c38b3616745704931899e130c575487596422b642628ae48c6f16bc2ad44118606104213bc729106221d439487a10ca64494421824d04ee18dc3a385fd126109de43a85e9108609dc4d8c07b01020bfa2a4c5210a9126ae7ec8fe30d8e3fa2461c1ab0aed0c9e6188b7b064e3252423c5a70b4a42ca338c5a71f9909de89288430e524b7c3a58373106249e413b80471325104620888c310861ca441897150ce120f612b875903da281c41e92e31c9e28dc1709111115e057c1c6882f06ce09ec42387e926b519c639485830f3e19c466485ff0e96095c3ac8cc503da281c41e92e31c9e28dc17082e3222222bc0af838d105e0d9c13d954d108d24c61b982769187230c2f489310e524b7c418844526fa2d9c1d98b3b1356035404d910d0ab526ae2f48b610b2e2d62208c41111fe21444d593e10bd22d6a461c5e911862d3a4d5c8c318dd26961b98898882310444d890d7199d10464d889a5108617a44e1830327c244442088ce90cf226ac8e48ce693570c7439487470d7249ac4d58ce48823210c3948411138e164466e49cd8cfe49aa4d5c7471355271e9f09111060619e48ce91c90b221cdc66d926b06e6226466c44118b2a472465f8411198d270e4d889c3138e230c2ca8c712392104464649c79386230c2c88c7293871ca487f8c749363330c18e89b113864b1465e49c3908617a439485951972164465d8987a2ea0dcc41889871383546c53849b18b2e26be9be8cce9357185cbd049a58bd22d842f489a516b24b142cb8b66934b269486b8b66934b16548e48b5d0b222d8c2088b5e83b734b40ed49a182de25724cdd4f5002206624bec08100fa156a0edce4b03b636e2491c2570d0a00da410c1d71041210e34488430e524b7c3a583731062248c4cd895d008e25f24cdc44506e6479c53d80ff140605e41a8804923592656359853293270d4471382430c6d261e8ba81511c0e0d424c0d5cd2afd25f63a5837324f21ca441892df1086248c4ac8a7b13ba257417e81450c7925660e481cd23592516a4c89448f7f07441d587be928b4dfc8a8894492a709641d9838a929f118c427494586160db41a048978c024b8a28ec73d230e227496e85e70a3a1d72134d29304d245f461848778746160cb83431b8636062c1cb453d8e3e219c44e85d10ebe079c1ae833c84d30e8c89283a3128a09a213bc877078509a68d8910522fa35648be82690a120adc6a54269a2fa35bc4a781ed04d2253c33f81ed0b7e45f41d190d12602436c129817f12a62f6429e8959112e20ac51782772d5a34224acc56908a2577c684453d9afa14f453c49538f4644142c14269863a45f41d1883f199e2c0c86880ab04d202441048f12929f45f45bd47818f0245fa4a5c2551161251639492e70f41250eb0589028e8b1d143d7874d180e1dc249ec07f254524de7e6846f1e0524ce77f846f1f6924b6124824f068124a60f38340924319dc2679786923b46ec3368f05043a44f2488c3031c211c9e39389dc84c7088c13146a38d461a7460242998496091c14c428581f60a14a709542921700b407291f0911307149058e8688d719dc454846b117915260ad854911121ef2208c50d0821241e2e1872b0e3123e615b87410e7e350a461c3130e5243f2456c6932b3922ae185833c914305d4a8c42d581b6596c06242638d724c9c20680d505aa099c131913b0052052c97a48998e8e185c395877090fb10d4256957890ef1ca48f48773144a0f12421c8c30d12210a1c4c6f70711215e2d0858490871d1c30e8fd5077247a241fc3a3235120b60c192009053033c0e681ba904b08f4b30480daf8a4434069913a90130ca489d480789d6518a402d0f12a11187e10d861f2d651c9ebe28f568dd3110c28244618eaa1ae42fe846088234b948e38243044210443aa86b90bfa460429a975b029e05bc78286a5097d11868e3841102a208842308f7d0a7d17960a890bf04461aec97a840f22760344b7f40758d0201d486f4473815621ec41592ef08e517560e681c90105174e34280ab0306215c1c641a985b643aa0d3c7812f45016622b83da80af02fc060801d25d900c651180010352015c1d0839f0066)) (q (ReplayFast.packedGroup 6 0x3d7c9a98f209a4b349407180eb1e39349678580e71fe133a67829114997732ec7a680db1e15339e3a58e5499bb058c0ab8f7899b70114077808299b34cbc9958f5a998318146e84cbd848a092c1a04cbb81c603747744cb9888a1582645c6750e3a4cf263cce0f0a0931d635d85fc859f099c92482ce98e7037c7a74433809610cc0414c2f82ba07025cbc60d0c022e5a60ac0df01ca3b92096c15d0259301e06387dd1d6d30160218e7a975f10c4a4b4b6f85560abc7a14b6381f614124bfc7e912fd2d86085902e96bf00246174b598d262d4639590f2916b22d41788998969f096432049d38b2a163458e49c793a6271a59fc03f005e1f043f8855b0a32233a59dc8cf26124dba583c4370a5a05bc2b047058e221c141aa4ad982f25462542c7f1295d2a0e29f836f1a5129ee3c487850b0929de32a866509291f5e25194db0fca385a261c0e70f821f343ee87d72a12130c0574a71821e4ed205ec28b0179294e5298a71047208ac81e4a7194a640d4117904a94a708b411d8237207128de81f822b209928d611d9674944f305c61f83b3174928560aa94c3295d2816958802893ff36646da49f58c0a06a24f6d0bf2b6e460c01395e293ab0c0c503971d146d27367128a14938306740cd8efe936f129c4ea4993884212844ea498d82b655aa4c0c4a509423db249dc233046e407248ac9151e4122be2c88b04912b18cc21c9167287521960d88f670595210e2aa8a7489a3066426880288dfb210c986438784ae1a0c37e838690c33a6c71d48438812088404185f9049e0d4a417c10d0b8a1d549b643d787ae3e6a352c2570dc90cae086832a8bd31a0c69245d9808a1a92200c3cf10c221949c384008407077c10145cf885a173a27fc16102ca059c7c142c585020a44162447382021b5c22184fe887f0b04acd427f83ba4594024843f0bb2454413f8ef529d90dfe083946a86cb05e42ad42c38efa5b4a13dc07d2e81004e962801284ef275c2dd407185ae0f22009c373002609dc1d583a300e230544c68c31184a09ec1d98ba325be1d2c93c8a750b2a30a213dc2770756004c612909d0b36309c2ca976080e309dc1d585e90586172c4ff8071002617a45b6874104ee0e8c5a885cb06e6210c39492df1062111413d855b02de11b44c98b3e84f7172c3a5837f0e5220c400985e912760dcc1b289ed04f50d962f48729250e2d6c2e5874b06fe20c40098b6d0e8209dc1d18b51060624ec54d877f06e6384444a975f04f72dbc2bd898080e317a413b83ab0586172c4ff827b06e6004c1d1872903da0d9456189b7190a11cc457882f00e24b7c3a588310b2a2ebc222837f19124a1c2ab8c6f1ece0f2498785af138111ce97188970bfe28146464365858609ec1b9874b0ce61ca48f485ff06c90b0e00982c315f22c0c93f847315ee15ec4fa8af488e7004c193c59515e50b0e009827707460b0c6428c951916287c93f857b0b2a3222161c0130bd20b0c5b98b6d16f649fc2cd8b6f0af616545b842c38e5220c496f830304f60dcc009827707560e8c2f482c3064e352c44c8d770b821a6c2398d591246289a239c32724fe1a3c12b8445262a494c2bd8ccf14a6359488b855b015611cc26780c102f2215477d8f0f03360e32161c72910624b7c1b980130bd20b0c6a0927f1132350c2e089cd1a7a494c2bd8cbf14a634fc88b80ab099e030479d49cd8d3a248c65f95730b2234fa161c72910624b7c222874b06e6004c13b83ab108617a43c289cd2ae6494c34a855b00fa01a49b0817902de166c6a788992c825f144ee913b12ba0d44ac582c10586116c1339581013d27362cd89cd198a330493f857b0b2a330a4e6c3030b361ca441892df088a1d2c1b985e90b2a29a45388a77139a28d493f837f130129de6a68bcb14eb155c7b3919294e30eccaf34a358af62732517c57b24fd26060e8918f079226042dd49cda5be1ca44188595088a1d2c1b980130ab601f40bc816f1ab622641e4895d06a20b04886427b86e6004c13b83ab108617a43948a2f15fa35146158b751afa4b7c3a58831088a17fc13d8d6924fe2264316859b1aa6494c2bd8a531abe156c2c9816f146a340a13dc257060619fc0f689cd1c9e4b8c88888af071a20bc0cf827a946b59344ae4a2f84ee0e8c4218c8e944f333cab9858d1ac911ce1938d65099e11ca50fc59b190d283e2cf8c78938302ac78a46718ce23efa4d2cb070b362c4a4c3cbdd0b362faa458c255099e22c24a5c94b0b2216545be494b971e16345c348d18b523f8a41ecca30b1a329a2f8d5cf229905f60e4817c88230ca40cc40539ffa41ec2d4907880275f4c1b9937d0e9209dc1d583a30bd21ca48f492790ee6154c0098a41064e269450740138e9247a42ff80530822119c13b83ab108617a4394801308fe2dc46148d5f06ca356c4e0971486cb0c0c41e40138e921ca43b9855323d249e4029841108ce09dc1d588430bd20d945ba8c2b15fa28ac05580131ece0f2498781cd010618b41248e291ad1004e6158afd16ea119cbc18bd30766004c4e08d6886cb1d2439487730aa609dc1d593150a8247a493c8411099e29a42f8841108ce1d2442187290eb2054450f8a3509f60dfc83c8fb51f9a40b4119810706420d922f8c5ff27c623443e284cf1ece261c1e4405388221d2413b83a3108617a439485f116a2) (q (ReplayFast.packedGroup 6 0x40c411b832103e606ac50a8fd083e73b847dc8edf0d8a146480881f31fe22a4ca2793791f3a12ac82c41f3ab4a58c40b785cb1fa207cc083881d28d5364e41094f11b2643140bc856300da02048a950c59042364c0dd8f9d828e14b4bdf8562869b0d3429f4d938d8a20846c9927f2c622a4c7c54d93a9ee14646c9849d079206ac4024d9390421b1454983c9151f05e4ad28ff090433e7441089dd03561274a7b8519100b3cfc7dc8f731fa2201446748ef8e921c04862853e904323bc0098a8f0aa615443ac94f713ba07347f88a17104244fc6c94d2da73a34b2897cfc1269e3e62547c6c5245e2a3a892c0f5151d3846332865d097517d62fa8e10a23314bc0dd4f9d87224642592c78b25952c7661781c102c63e72062c0c5119d2c4e46787f1101e30ba062c7f30fee48743f196a705b60312578c15103752b965728b1315e216445714b138b1e165c58e4ae5964a2b942ce8b12a03742a480d905ea22b4c1c0f19370892f03a478c43d1892e4e4c32b83d09e3308dc73d4e37855a3c6240bce37102d441e9ac969ca20b419c87fc4a120c540be7dc907d20d63f447f3903102120c8481750f19fee44c2876c4552aa93ef61a88a1710612e565ca82db17fd36ce7de8f729b2742d47dc8f73215e41ac7e880df132533be9e985d0938733bc4e18ae30b3e2c12677cb11163a16645784b999b2636cc5cc8dd4966b2cd467750ebabda43ac2ce859b1a2943ae690859f1b1943668ce91a11c91435e88d81b69647171c2e286650cba5f42557c6530cb60b324e9d13b2d1926965918675155d22be4578b2513a62c42457c9a513a622ba85ed10125320e72851c245287e4a2c45b48ad8e8211b20fec1fd11592b26339867916e52abe5928aaf1646177c5644e999d323a5c4a048eb803e078c4754cf1a0223cfc0ce8fe699df33c467750a1a8da4ed284ec445287618ca837c44521b941867ad8ff4a0bb0c441d8498193024a9282ccfb9217a40448358f731fa242bc82580e9136d40de22085b327293f366b48f6f21563f3483380df136d03b607080ed1ebd40569ac81b499b307d466c4b97972e2dca49ec44112793e0607280e720cd353e0728d4e923f247c8014f09a06e3d3a4e0d16f13823c247c04f7b9e0606847bd4cbb846608b480a4c15982a32ea82ac15d02ae3dea825c42b084a4282824c15d02c63e82823c6c509f6160281fcfe71f72067c79f503d8d8a13ec78950399e82404c0d08fbaa06f3eac0d08f96a06b03740718eeea05b1bfc9b08770a05752b47cc501fa03e0f12811c1a11e41407ebd883c89f6b403479dcf3b03423ed2789d0111e7e42d47898fb8a0371b1c8515019a3be40c280bc6c71ee93fde34c82870cdd3fce3ea89489fe316147c54c1581d230527f5c19f1e593c260d08f089fd33f4c7e086c71f99336634c825d053931ce66c8c729f2b285c1a84eaf9f2a3abc50a904890432294818907d208e20847e84fe3851659722c0c5811f153ef69a98f3e9f5b03e431e4fab9e423d043638f3a9f4f01b403485609f4721d456890b69f2f3e5c7cc493d927a15827cbcfbb0d8e3ed27c6c10d065e1dc27c5d0b520d61b1c85e4f859dbe25027c1cf6507613dfe14796029ef35aec8084f77888214127b6c0130b153d0e079863c92ef25dc80849278c46020a452c927114a3d0c82a4f5b9f32066c7ec4f4fa2723fd2530c2c106a10f4624993a908aa10f453083d1096901ce32d80729e9b0c540f193389e3f3c7c7f94f479c1a0d42776ceed1e8d3c7e78f81a11f2d124632a86650921126632a866509312816a0c831b14093d0e15990369e6b0c2c19f4f2b84ba463a78ec25d11f93c56188833e9e27068443a4e39810238e2187c30f06813c3e03d80770abd3bf6222863b1c7301f42af4e37884210bc8304c7998f2124a714c291247938467088e29202e08d4825497792ee3dfc0ce8efc9c133cac0d08fa6913f37946608675113e1e52702ce391c1638dc702819b1c11374672c8e72924f249c4524ceb9c0e0d420f0c24503c20d1499c4cdd8ca65bba59ac60d0c0a33aa568c6c5166924c666e8dd090eb1b1443a893109962b4259ad47116693c2e21b84189ddb06847764efb86160d0277cc25729053bde0ef82089de719cc38f93ff281d33ce34e8cf29dd329a4a2880829dcb05748f94de39bc63e12762d16327413ade8378fa30642408a757cf9520920c8480c4b658cea19e45b24c0398062dca74dc675283a55626f2d7d52c1e379273dc1632a0938960178033005a3be22aec55d03c23892692cd251cf537466e88f7702b23e0a307c6c50c66183a740cf050969183e714860f209638467148e109a4b03a46924e7b9a4a03b40728f0e98f3110463c4d2f9a5e3a045b94e5581d600fc0ab95412a6d392e293810b27a133660748cd898e731cc66c4cdd82ba3372723c1572de20702639c0ed18e538a611c8231046e17d480f4e279c4e417420f90609c4f10ac21290589c2317d47084e258b921c62529c10b2a1d17d611385f514a53846119823b2035383e190930a819325c43ee80c89c0f012411f80829bc73fdc1908fea975f08ec5d74a1189fe2842660ccc11ac137460af815d02aa3ef2307c6130c1e18246f149e19fb23c844f0905e9b3301240414d699ad242dc21290aa9ad310bc21090b09a9f036c0738f5a9a5b) (ReplayFast.packedGroup 6 0x251c01f8f111f12404c7fa900902aa233c11c80e528f5000e6d980310d8a3a64243848316a215449cb874918f2154c28c8003000a055c01f8f991e4241b482f88cf01c6068421587f7225e1f1c59f831d203a08bc1a2903a800b121c2418b510aa21d2463c85530a3203a40ab84670d8a4e5c0028f411f7606840e0400581d2055c01f86c5272e120c7128467047239447538eff1f6210ac3e587c90f82208c90e88630fe204f40028009001602c4a6583e504de0b6c7c7860122a2084c7c94ea782ae00fc46781a10fee551c79b4e999eee03d40dd4e5181d2055c362939708ce120c72881c11dfd394611c80e902ae233c59f87f10856203c8af8f36800731e482a8f031f82038c63c86c51fa63dec11c8003102a457a001c02d0fc630147e5800309f621f424e95091e95000e3ec802d08ce120c0578fc90006551a6d9c74918f23e5c0178fe902ae00fc28c88cf0fee1fc46d98e511cdf419c83680eb085e1f043e3822f0476407481d904d065a0a54a1f4e519b663fa428c874918f23e5c46787f1101e055c6928f09038639362d390669b673fa428c80310e9231e47cb88cf0fe2203c3fb802f02ae03a46d98fe9007e376485b848f2a0606ea247c48d091e2d448549541046e08c483f9033065a0a54a134dd984721b1c60291f1215610ac80d848d2a3536ce0ab8fab1e12457a0e0c1c11b27203c40887f1243a53ac09e4d57aa8210ac85b4c799f1a4c52639c031182b004c58ed7370b092a4e7a78519135606747f481570216206409e4a8f821651aa545cff322bd28866f08cad18a221646ec4a1182f60f224dad13b06a9262e06e81c2930703ac5104971a2e2439a487c707205923be0ae8a1090eb038c99b409d813a243a403c6b3100d20ce0ab813e835319e40d4481d8af226d2402c03d12e11f561b7898a8e1f05549db461581ee42821f5c45707d5060635981808a1f1c2472641fd8c5a07f2264c0451515116e22e850e87ab110430a425b84b65baa1d7c0e313050d3634d9416868f4c541d4884a859b0d1c73742b5a9c243c214bd5570a7d06d680594cf201100c6018817b036a00c415a80450aa23b0c07a8296856b00c41dd8af0852f1db47c541f3837657cc08b8028831305447e84031806205d40c481b5ab4a158c2208f8a83132014018c45b03e6062401881b5151e06d401881f30a323de48088fb91fce3e2c1d79049021256940e0816f101e5d747e841b5836a0ad4362844116c611f443a9394842b010c8f941b58062116c15a81f303121b140da8a8f0d8a07cc15a8031099206d622093950ac605e40da403188b60ad40f981890d8a15442a9874907aa03dc01881af011a085466d942b2a060d3414b82870e1e3fc48769601142e0b34944470fa06e12b4254870f0a7d00c61ea82b508b607cc0c480f70aa615443ac80311fe2285c45290b51f7241f48358fe71ee603b40af823729721f84424836680630f5415a81f30aa615443ac86c5289e2d8c81b848b093a50b40de94d10a5a089cac48499228e00c440e8fb920fa41ac7b990af0faa429a1eac2b503e60f5441985510aa6336c7bc90111f163ee483e83af2092092480c81c0906707cc1ea84c99ef231cc8088b1d101e1f7402790b51f7241f48359049106600bc11b84c923e50f562a882b50d8a2d8c23e939507aa21d6257942b1dc23b7c7fb48339fce4cb47b9481d808600f47b547d582be037c7534581963a3ee480c907c88b748543c282b5002653c41e481790ac60eb4220843d253244c4987960108b61a5433741b59f3a06d21eac1f32c910ebe07480eb20c9094604680ef19b64a24a159137276609421b4c175262a0ebc42542b586d20f5415a817503e606243ea85812b4a20163a48ee11f091f5615a83ab26290da61ea82b502ea1464249843d28ba158c3a4836887ab0ad40f986c508820f54abe8f7701ea134ea4c81b48933197c33484be87ab0ad422081750a32158c3a483d506d31d640ba9499262a04c418e81051d3225047288ea902b204f411b94bd06d10f5692c8498856b07cc1ea82b5103a1f5215ac2b509a6033c02283d507a207cc0c485510aa6020c3ea81af002623bc2c047d592ee282c57b44d387aa0ad424e8519096e14b440242b587aa07cc0c487d510660ad482395a502f240f215ac493087a158c0bc816f12ee2bdc80890b520fa41ac79f8fe71fa2134c11b82b490670f540f98875106523be124902e90eb154c2a8887507aa07cc24983c9035e0d34528487587aa07cc41983d503e6119c85a8f731e7e40fc6ab47d587aa1b1493f80130fa920ce85a903f10e91f56b188f8a87ab07cc36284410faa50b41e4817901fe158c0418f770e920f540d780d3095a0d3429f8c790e021c5c7be865b0ee2285c12481e487ab07cc3ea86c5079203fc7bb8467093a40fc6d9434d8e9223bc3b8862d07aa0d323eac6c5109e449427d8467182a3f9c8088fb920fa3cfca9387d510652726948951b0a7d213e22080ff0a05208621e954e83e707cc0d683c883eb5a7457241f383e64a0c0fa9721079107d60f990e90d8a4a0c27d818d29ee07d436284fb1e2620760bc95a51f1507d6893866d0cb24cd4b63850d0aa2154c4e487492f5e44b442783b1053a07d4885808283e753dc41094f11b26023caae9137050e0ceca78955d04de4d647dc907d20d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d947b380b50ac65cdc0bf878927e23004023819103260ec408687710e3217fc18883eb1592260436588c910a21f0c9e28bc51a76254c64040b580064fc41de81b92f6252642c281f480cb19d48d193c480631b14001844123da4e6c1de80650062004c2b1807d0f0a1154062403180ca000c01897b10d8a11041de939b08ce146405a807d02a605d408d969d1fa23ee479f901101c606d208dc6c5273647b422a85850f12031608081bb095e035471482fe816b000c2208065077204046754065800605bc22081010ac605bc70380470a5e0ee42da863c806300c400183bd036d00c601880030d8a11049cd816f00ca48cc2b14065800600c41de94992022000c0b780471d2209142208f6500620ef41dc810100ca0ec405a8313217902d67bc8f3f01c61602032c16f1c0e14bcb8040318d8a000c22091ed077a4e6c22a848700621e141d680130ac609ec15f81b880631b14001844123da439c2c240038006019497486c5016a3acc2208031272e170c2e285c900260eac1048ee318be2e5a032c03100061c1c05a8eb308820654362939716660fd42e185c50dfe150410a80651dc6388c735842b0236227c0628e768237394c01f8e43009a0fd40199055034247ca032c6c51d6611049cb83f5006619743328d750992046c25f8467109e3a7c7718e231cee390c027842b02ba01920cacc79294502d636280310006496437f86550b8a42749b084451736285c2e1865d0936513404193850e0e1c54009832b29ee24b42c58585032a0ec405a944b1de10cae018800324b21b1437f86550b8a305484e42cd86424072105ca6705560abc7ac40038416000c0bc95a5059a1da43b68445035607347de42e1a09a3f0450a8f98859b000c105817918e65692128c9151f31085658e80308427195c3348494800b2724002420b8006277450895a4800b14343cd879d075a00142f141c18a1a160a058c08b130501ce0d08f248017408c7cc40099f123ff47df8e0f1fd900163c4834306564a2a001c003000a00c4220856302f654d41e440058012000c01894f100163eac03980470a5214bc0b79499160e5a942b18f970102160c2c59263000a06ac0d788c322a626ac330819f0bee3e8a002cf971f5600b47a78d251e1205740028af680174d64005858280e700c47f4803f0a323eac2c5879b00e654d41dd8081083a10f41d683ab0bea498c10593151f2e055446787f70fe2242c9d58eae80e73eac7f485191e9e349454994f71f2e0dfc3f8880f07e500162d39067000a42da004c1511fd201cc018800329e202c47a7953502f210dc1a381c1075a00220e0d42b2aba06f2004c5191fd23e5c46787f702aa00bc20e83bb091a00fc2c2800928121bec3858753035a49541f683410c1e3f3407691f0816353c4018803f0a32055c05883691f2e00bc46787f70fe2203c73780e91bb242dc2d381c48163055ca788031091a00fc28c85852036502401994f724aa3e5c46787f70fe239bc0748dd9016208c481940b19aae1f02039c00300623eac7f484670a32084ca9a8437087a01cc95f81c129ee06b47cb8d4f1302233c7e680b10fee1b1c3f195091ebd07069be8031135650247f8878507561e7498a866f1f2e11540e042139f563fa428c8f4f1a4a2a4c0ab94f71f2e3c240dacd9307e5002629f850d0b09000e01886c50aa21d242a9800300124e5c07f884f2afa0eec24180130ee2116c2c2810d255e467c8739123010633649d3400980623db40188003001214a40da41c1833e2b920dac01303560482004c00900061d2429f8701018b0eec3b840099fd200c400180090e9231e47cb85530aa214640258155007e00bc062906720da3d7c25280ed085e233c3fb87e323e2542411394d11f5503160aa803f08ce00bc0da80df018a233c7d587f71bb2123c85b41b5a02e3dba004c013035a50242c240038e9200c43628519000614a429680091e9e07047a784670906084c8058f53094e06d2109cf4f0d8a449424e81b483833ddc27d80f50932162c394936323d101960d083f32ee620441708ec680131b140188009000614b43a480651eee13ec07a8499059a47a42c540b19e8242c48548f751c2e021c3f280c680cb1b142a8803100124e5c3a48c790906389423380030a5a154c0588f991e42418c82f8e2702ba068407180431a5a44942ec849d044e0192058c74918f2120c712852d0aa602c47a08fbb216242a40ae81a10086107cbb9822705ba0b842ec83391ee902c607484830e9231e471284670a5a14648258239038202c410980430f821f244348863042a090679b81a11f6108561e793870805084e7d981a11e710706294815d209239140e040b1847203a410a852d0a521d6476780b103831dac9b140b181d23c6483b4009800614b4018874918f2154c2a885190012160c2c58789059a47a2005c0bb01264332002cd69000900266b48f9702ba00bc2338009091a120480d800b20ce4414836906301d6169c20096328017119c074800b216e42c42d384a1251d002e2338d6904721b1c76990ab008601941e787c10f9212744c0886910c6094466d84032cee091c12084b0801335a47cb815d005e3eac6928f090012001483391050b4e205a004d0b72162169ca7c400584721b1c10a90aa800700c43a48c790aa21b1428c80031e9e3efc9cb8e990906) (ReplayFast.packedGroup 6 0x11642f195f300261e24891818d032240a406b910d12820f1480f8db319ce3e0c1d88437087a0a4417484d1134a009c9dd86c3178a15b4b4e40d781e606c453080d688b30dcc22c42af915e2cfc4e58f1f055e1322258c16f0ab511662f183c886ff57cc1bf42e582de5bcc22c42ad85ca0ab40d084b096a334a425b96830362230a22cc16f101a25742069682823f10f43c484592aaa047c2b589c522751bc66cb8ddf1ae232ac5fd8c4f0e8611b21c2c6f1070a0c0cacf8c528bc7178c2ac4ad98e2a40a440d45e386e6178a064c03d0191294e45a8a172d79178e04285e293ef197442984be8fab086ca7145e382f207342f187870faa26ac65c84450c6245324d5c6b307da261c8ea86e28fab1f542ac49878cb2198436c47d58bc607340bc87d5035a06ac6ba81790dc222d417d8d2913ee230a3eac5e3002607340bc942d235a374a2f1c7d50bc611141b247d5a58a15622f1c55915b20fb42f1912316a205e43ea83bd130e06b425b84370ab5261e6d9801302423e2a2f1c55915b21f541de970b1b66004c1f681cd1a9e4d042f188af16a226ac6bd8183130e06546db47d595b20fb40e683c314a606b40d587d522a5294e56c8db300261d641f681cd12fa04848a981af14a5353e0d6897d22a52b662ac8d4f15b206ac5104ad995b215625d7c70b0ee12b661b2843715b2353c9308bae9bbb167c63f4dd98026374a5d7c1db035636cc0c68191175e13426a7cd4f0ab2374e6d981210ae2076a6d9c7010e121dc26c9ca7d0105294e84a8fdf20e2294c7e14cc19ac233046e94d7f8cea4c426bdcdb9030632ba6bac769088a3ef25b0cfd120fa41ac5b08fe69aaf0e741d84d4f802615626a6c7890cb2198422c96069a5b29a44da4ceb845a08dc81d4a8da06a036c7a941df83be2a3266ec2f72e91336621c94c7142d29de1fa83dd14ed3206123835098f35e046bf4c739a0a150c67c4c2d9bc616a475b4c0780fe01dc2814c019922150c6424b6f984a150c6164847908e3002468c8d11fad211e4238b6e9803211c80746278c52189c0414bfd8112022c7774bc5ab0219bc7a68028975f0c54a11429999ba541c14c4b9b8e96227a5cbc3510e96508c50b87030ee92e46155822b24dd1ba608086d70dd12dd62999341096e1ae42899523278d2dbe2d1900c824f058409345818f12117c78e858096a336d46ef4b3f930e2ffa599cd3f1aca2a4e2cd8d4c94d70dac19f4a67a4464cb20fbc36b03ee22aa515c73d1b3928863a5955a934b269459048c585160f0223fcc8916e2095c23f8c891ac630a439283030c8113ae5cc89c703da252a19cc4e509d6455a101d43f040644f214fc4e506710a6617b868d118a0a7c14c825d040d284627084db1d85251e37d9560922b4dec48e4375820255fc17f9671047e0dd2488c45908be13ea485c07b2f35230e3a5895c9147088c1a8489f821a4db242cd13b2829213e06e8c06902f059c5d7480997aa150c5e447e5950a203a3e5c43b086a0f6a3e4c37106de020a3e3c71f0ebd0a86a5b808f05411cd63c189108e63352c32bc5431b0118f63c4845f1e561602257c47f095d13d684885a5200113be27a84ef0105183e80885a5217117e63c491e48bc738d465745b59aca11fc64484af1ac5160634691cc8a534d44b9244d78cce1c5426b839c812750ac05f95a1012612ea264ceed1ea112c625882ab055e3b9a258ce371dd50ab65b78f91055a3d12247c6af091e5bea257c5df1799126e22284410db91266341830304ae1902249c6b3097d123e22284410dc1115e1b783c8880737745c88cab0bd22fea200c665205243321f6c045009612da1e8c221005102d615b93f107a202d42a9855107720f965348f5687a3004c05a85530aa2000c6be8d7b191e28ac7b38f6517a617a45ba437f90120d521b4c72518510d1e34085de867313ac041432b8d165ae2191c8070cb223ea162cac3155617a454d41b595662b0c57d8859155506265108bfc823725644ee40b58aa615444ee83bb039a05448c887031f7902660bf864080b7079cace400591ea0c8c39840038006001436283b9077a2a2402d85c30b8a1b1473b97251da2169c660405b8d8a2a2402d407384b200da018c0731f41001605a803100060ef41d59315000a282c0c48af6800b02d400986c500060eb40da87850f3a046c70682bf0132160c002856d2ea6228a04cc0b50026046c001879d0f0a1b141d681b5057e0264706804508ae267a002c58300061b1405a8013075a06d417684452b4a41bcaa5816f0ea6001210ac0451e8506260c4969c842717e44c841f58b4e3cea0cac6750bbd0626bd88f78816b000c1de83b9006202d42c58519202241f485a8a0b01d6058c0e2880f0fe220cc0c440b5816a115400183bd077200c436292352be6477453580d301720f442c2878923a606540da82c522e906d64d8827b0ac506562a887490aa618f40868f82816b000c1de8031016a3dfc0ca817529324d940db41958b163c4a08dc003077a2bc205ac00307720ef405a937d14d6046c0d88a612d55046e58e9409036e2b94a4c8f78816b00c405a8551087a01b400183bd03725ec495f8493042616142868459138a125471486910e6a44640c8819320ba0d0a05ac003077a02d40dd40c58cea46949e240b580060ee401882d7008e14a4297816f0a5a)) (q (ReplayFast.packedGroup 6 0xd141f48bcc868b004c6b0979f18521c841818783076623542cf9205244e33f466186b303be2dc404980ab1c263cbc28d86f883bf1accbde92e9075a33749a181df0bf1015e0c480131ac228ac6b28d5f0ae22f3402b857d0bd9015e0c480131ac2359469f8d5f145615c45e6834516e20b9466180ab00ae11fc2f6cd3f143a167c8c7933519fa008c2dac2631239015e1d5830b14d6526402b8f010a423c9a23fc0131aca11fc6b08cc31abe0d145b880ab143a167c67e80d50d825f34b268263012629f488684352afa3574928863b1e1a1814704447f80261e143ce879b185235941a28b71143a167c4d08cfd01aa1b04be682632c7229f4af78ef708fd0d1696883448ae3004c6b28d6107663da4481920308da30a41d5836b061629ac53794990eaa0d44b498d5c8a4b0bc48f390bf044621f416544af86061c8424fc7830c9911fe86a8cc10c665c94819968703da3d040558ce4888f1424baf44058e960dcc3b9877714d21c0c31789590e4d100e17b86d087f71d541119700831335942da8189143a34fc1f4c59f19fa0a7e17880d52e1629f4886829e870b49348bb868316e50da63ae822b02ce0c0c1fd8a1a831335940c48d5e855f1c748bc88f511e6480c44e82ae831306246b1425b87665c9c4a9418984b606246b08a2b0e3a19d48bb88f511e6480c454889d06d229145238d950c0a5954b2f8dfd119a5dec3ae822d02ce108c3e743698e3a19d48bb88f3113a23d49018d5d055f1814466851f0eb9096e6af8c891ac606246b0871d22f223cc44e88f50cea177c34e82af04b629245ee8c3526f6098cb6885ff1a1a0ec45bf8e9b1d72127cbba42af8e3a28ac18595d1095d096e3aa83450d7217f413184ae83130dcc3a5818905ca4ada0c4c189055e357c6b18d6504b617fc1b4867522f223d490188a91c925dec16b84c12e160d146ca8d0d094223321a2c59f19f9096e34e8b5114d20b948b59671278e1c6c39588b728460ddc8bc8345041a086410e814b11ea480c12d80830806076c1c2918f2226162c04e87cb07d2111c1fc85ed1b2a167c693440381aa24542028ce884b7073417780cd078e26641d8825b25a202dc0ed858b231d06263a582af05ca06249ea97010616558c71e81dd29320d020c4c2af05ca1bc40c48675080636746578bff18a6376c12c87250b821d0c6ba82c302fe35ec283838488071bc45a88ad9080645acb38871b0e5622dc8bc820d11ea480c64486751aba177c8d78bf6880729a43a585ff080618ac316895d028a020c23f8c9918323234aac8e9b0b3e23d42608c7f24065d94ae7447f96a219d42ef8bdd17f22e9c9e285c10e4a0b0c47a85252fbd100e5a88675080645e4acf88f511e6480c4548e4908fe32a45d987b3191911fe5a885df17ba2fdc5fc8ba7119a149439a44038e4a1c8c6264385824215c2157c37314d211fc15788a326f642fc0a286210c463b540e6911e855f0abc6cb8d9b1b3a32640ca8bdc855f0b941b98a65055e100c157847f05ca0dcc9ea93c70762048484b42af85ca0dcc53287471b6e2fec15785ff19122f345bc8d650d421d049a3846d0dd6314433a8384855f11fc172837314d259c49e388b728460ddc0908221043652640a5857103b65a0c7828409081a2f3c0418f6501f654f450182ae88ff0dcc23f937b0c42219223fcd3f10520b941b98a6508fe100e2ff861d0806377a30ecbcd0d4218746568ca916aa1c8c46b461d959218746f08b930e820ecc16d90d88c3b1a84564861d0bbe23d45ca93c888ff05fc17293d508fd20a63a383731b6e0b940bf8a6514d2272c5fd8dd30bfe538cb418a610442086c204840d105236e46528beb115a31025fdcddf19562fec4568c4e9ba72f346448b7996f237844568c509b6f0ea45374b7984b219d42ef8dd50e465e946ba81e716f12986a7196830442103488949cb94c2272c6af4a658e8e1cac9f349cb9396299433a85df1ac935d633a85df2e061902432ca691146088c0a2886490531594b688a690d7220340418f65039a20a406782bb0782045c0f98587075204cc04782ae9ab71c742e0879688f311e43cb4a2b8e7228aa5a7c303169d0b9617285589a9f39047394bc5a92639a25e1cfa92006066c7f04b518e821cfc6ca4b3f94963fd256cc69d25f529865ee8bff0b3e2f0a172d2c505c92686389870715b11d96b5b90e112a511664be84588d87002c7fa461da49a356a2f1c2bb0105116688b855b1a525efa172c5e32be611641728765088a1db412686c305e218744d08f568d870b943b684590eca004c36185e302de06dc03b83c5049a57cc53096f305fe0e84148828112ba20344788705228e35ac4864a618bc606dc06b81ba939732646ee8cae934b17cca6497ce8d870b94264c4450ab50b9626484590bc657cc1b9874b05ca1b0c17d8e9113551b0e2f184c906e61d2c172927d08b2178c4e581b90d864404706877a8d8713242f189cb0372034c06a8459036e052c1b9874b05ca04c41e28013017236cc36189a4939713242f183730e960b944e58a6114410b96af9807d05c9272e3a583730992178c4e5890d06fe298688b897d036234a425b49cb89920dccb26911712fa2d42264c37309911b0e09089768993376422c85e32be6004c26482f7078a339c1d8912303b5132626481da81af025406b44c98e96) (ReplayFast.packedGroup 6 0x57cc1f2840d101a0fec0c88a610bfe17cc5ea875f06ba274a1fdc6b90eaa57cc9a081b90e2e145406980cf0dfa00a21f2c6b92d0612d42ff84c11d350da606780d30eaa1034204880d13a6086c04143318eaa0744af9830b2e02558cbe282210436275c0a58f05179d098e2fd805680ef21fc1988303187101d663a826280df01d43c3807500ae11e4037805700ea01dc6918db11a7616646e7406f80ae01d403b836900de0f946538ca30b32320a1f2c3e50b3632121f2cc970b3e31f2037c3e507f601bc6a542018de61bb437a849f0ad101be2cc8509030634e439e871d0806493496091771a622dac321820100de12bc6114403978e09640e8818311ea23b4325882b22220c0446b836b08060f245b582d72f324ae4a4c892887f70f9403b8d5887cb0f942ce859b1a2a2efc38e8259076620b21f2c07707ca167c5ed8d8d0e7211b42f48c3308062df21f2cd211a162f0439e83b308da17a46108b69075242121b4c05700ea0ac60e8840506e627742ab855507c901de03b8d8300ee0fec6a4407788f201da153c29d076101de1b481d10bf65d4403b8c8d083632142e0877d141e2ed46418c7719661a9c22583fd0d021c748bb88f5240628f486085eb16ae0a9c15882f720a50da61b484798d6a0744acc82f12ece57cc0e8845706d60dc41d891032ba90da61b485fb17920744ba884791a32335c6d7871d0f2e170403b8da688f30744ba883b319f232fc23c871d1a8d18ee39c96b686d30da45ec859f17790da62fd81d12ea20da431d8077199e36046ad8d7680ef07443758077028a5aaa375c6af0eaa17f430f86ea86d30da468446eba50a440c2de45fb8f6617ea31dc6ad04b21d041d993470f5a1bacb35436984b21d0435583b30bbe5adc3d6868111fe23b442888e902fe18ea03ad37d06d2352c1b480751a91047e894801f23f61c4c3848701285e15e40e888f1221e44242db8f0f023e157a03ac36900ea015c2fd8d4519e6350c67c8675278a1e043dac6051a8d1e0647a88a924061cfc2f384a12ef50da63da8d8300ae01d43da8d7d192a17ec1b487cb103a19d42cc87811b9920762cc8dc48f9717ec6bb83690f9620a440e88f4905345e438e8d80903b21ec901976311ca17ac6f7820d280e5c045cf8709234e47ec67a47cb8cea4c848bb88f524065d8c6c043698cea33cc3be8d37141a282469c87430e3a1814645917711ea23cc90188a9113a1474b2f85e70d920da4b2a47b587f61ed403a89150b3e1d0468082af1a091ed603a85fb00ad18d62cd8d5288373c2c20d863508323a4c3e585bc8c7750bc65b45fb8e9607441b9912113ba57cc49285570aaa29d40ec8f8280eb015c03a85fb1e0e18ec6d58db1194634646c886750d3e060c22887b31b5e4bfc47a88ed115222442b486f31cc622f4b6a8be88c77352431d8d8b0b3a344a31dc63b192e167463d463b8f6619d42ef863b0d3a1d549bd82230bfe20742ce87b51b19207633a85df0c764dec2ff82230eaa1a7468a87b58e721c74645917705ae23cc0e897012da22abc44e88292bc227b231dcbbf0b3a2f6a2fdcd4b103a36a4650875514be345c0e885fb19aa19dc26288e30f6a2f9c2ff96d12ef618ec5c248e387660964b60481d9a8a32143d988e28bf747ec2bc9129103a1c5c478910f04420d4c884951f0bf5238e33a85df0cea351c5e48cf90e3a5b4485f917716da207447a8a23197d01d603a8056910b31acaac8d78866321fc19893470e4a2ea243fcd7f2339192e476889111e61df4284864a90cb5da41e0407580ea360c03a83fb8b3e341a03ac86500ea34242cc8d5903a257cc3c487552ac65c0441794990442088c289911311c606e203aca0f122a19d42ef859b0b3e01d41fd887e80eb0744af987550616558cb80836b293208841118db7068244a459e81e7176e095c03a48658f66219464a87b310ca34246be85991ab230c44a8917911da4444479889d11ea22a433a81d10606221434f81d11b021cf448596d123fe578432d89ec92172f64b6c817f036e06e4a4c88e3a5122702442d17911e6227447a88a90cea1a7c6c08d6f0e7a1834471967d0af2333a432ca0f0e8207442cd8865110a21fcadb96d1004a24341d88135178521960e895f3121624543aa81d12be6254433a869d22f2177c47a859f11522ef4adb937b217e5b449ef802108c617fc30c881d11fa5dec05f8865098238bc3e4490b921624562cf8d0292171d544a886750d3a45e42ef88f50b3e22a45de95b726f642fcaeb93df0042118c21c886511f9235e61196db178d221623685df0cea311243fc59f178120a6adb937b2da2575c4518021121a242c1d8911b226227323e7c3c51f060f223d9c74703a20dcc89089dd14d222643ce83b105ea0bcc4dd87730eee1c0c31083532f8a381a3cec373278636dc4a24781aec622149e54765889e1e02393d697200a06021c4c3892c751c8e302871b85b6322a385ce2d055637f202bd37d00ad1bc61d987648da31c2c3b9405795ee015c6b2464da23a15f61d0857c8c774f948d3462f874e438a30ec5852d3117b60ed85852bb515f62c390968ae3038443f932c86b757e41ad451b8c1a4b8a23fce15209d015e69f805715260fa60c98345a85a448a172d0930a423f120c4d5031381015e6448b3303120b940098d611aca28ac50e8d3f00ae))) (q (q (ReplayFast.packedGroup 6 0x10bcba696212e1912be1f481d12be61ae45f88c472ab223d441591b117165d343218cde84c74df4131438b83a212ba131c38b0a02098a1f0d0e507c22d9a280c38b0b36167467c44e987c243945ae44e383ce59ba257c3a12de90e2e1c58036893f4394aac8b8887170fa41c5444786e6210c492421dab9a0874144850105950fb62ff81a883d34f1447a882b05b609e431f8065014e07a4aff438b9a7a35642cf8cfa871331ac3928e00806f083c35e8015806e325401b8c8500ae005410780370712287a01bc20f0d7a083c00a803700ad047e2368bc8806f0e2c0e8801324d200dc27386890d665e7c8f395d5023e4c840c18c31199e36046a58303088e142439e849e823f166c65f8b6d17921a140e24037871600dc6be83ed023e35ca01bc56509c600dc0e892690026060c1c78ccf1b02352c5bd80c1088e02ac39e8509095e3cb41d58c30806f074493492d125d62f643978ccf04b256cc33b803689c71a741f6c1d124d2004c1f6838f0182166c65f8b6d0156388449143ed83a249a40098183075a1ac41c78fe128aa4d6448f438f9e1e49d21c5c38b1a7a0e263df838887171efc1c48d59184e1d04236811f17950e262bd845f2c9e489cb9c94550ca61a5c04981d12d390cc6b4e943719e109e633c82db04aa09e2107d37d002a083c02b428d8c1a3bca107c20f051a34246a585991ab10a36107828d0b3e167469e428d99f6166c67c420f802615ec0e8820f051a5b1437d87032f89098e68485991a9507160c1844f038a0e3a01bcd59006e35ba107c57b03a2004c2dc922711a500de2df8036839709641d99348838b1b9c100406f8c1a275200ac20f192601bc35e80148313400c796819d1fc10056037801500ae047e03a8512802b01bc02b801509ba098c107838b00ae074402b806f04c6047c4b0948c823f015c0378263002a083c2d686eb09c613a4af987c90792139c1e2811f21ba13747bf90071e66426c83a909f02ca038c0e291ef2b29047e22f87890b8a1ae41988388802b015c0e8805700de005402b806f041e098c2de8e39023e16ec2c483ed0a1e497c0c492bf087a072cabd418980ae047c037820f0b76162413183ed0b7a3bf4376848d285606242fd8d8283131bcc14a965d0312427a379c3c71fc60624841450f9c7210dc28745fb876617ea376c1bb0372052cb1b41cbabd6072cbdc822487db0fb435c838b0c8737cc92f82bb06d1047e02b81d100de015c1078263023e16f2311ce011bf618146ff41899bca37a208fc6430c460fb408f81888a1f5f3ca6495ea83132c8c37693410372143c0c446ed9e1e4d64a7b91970dd7360c1d98bd68c87117c1f686b90eaa4a1429984b5028a05ec069840d10b2101231ac1ab2845188e2d7964f266a06b4be784b6842f52348c78717042d015635c87470bfa0fdc02a85e788121884b414405a22623f21fbc7470c461f521b4c4090f920da21c5c63504b2179c0e883f7002a10140c1838b1bfe36c46fd8cf70d4219dc28485c10ec90e2e3bc8a7f0766060c12c919b11fe21441c544059b9e371c6e1895719c210141d986770c0a0c741b590d905ae0b6c43245e78bce18d660985fb97ce166c5f945e787ee0cc420285e70bd7060c6d88cf718da1cf428484af088d179e39c846d08f3166c61e44059b9e363c4568c48834f37fc6fd8cf70b8219dc0d343f79b5a38042cd8dca841f01bc35e820e839705140e581b687a70f4c1fb420f80de083c00a805687f7139c0e885bd07da25bc8d689aa87cb060467f896d27f250ac4d9401589ce07442de8479056238e400a818113ce10dc4d295ea802b0ac427381d10b7a38e4bb883ed0d6616244108015086e2424af583fb2992105a107c20f192a083c647820f00ae17ec02b806f07ca144c646869d080a327c5d8871d0c0a1e3c2f58c8a880b1cfc1578c9087cb015c037833112a2074433a917911ea22a41f28a1f19090fee3aa8371101a23c4886836908ba0f6a1f2c6b90eaa57cc22f83fb14c217fcbbd84c1096a14cc2048369019e1f2203ac75500e9083e037805704c60f942028d7d03a257cc28984050cea179c38e9179041e23d44798da711522274b2a971d1bf9179e0e895f30a2610141078dae880b0744af98513080a351431a811f0c85101628981d10cea177c9e2840511ea22a42f38be10c0a4a74bbd864b8a825e122f3c6750bbe144c2028739055e2f42289c1d12be60354360851314fa44344eb8532880b19d42ef8bd487f31a6c302965f0bce08341fc89fc87cb015c037826307ca074419884051af90f963aa807507ca351433a85df17910e2671483b0841f35f441488f511da480c454889122222f64107811f1b0219d46bb8d592cbe37f40c182ab0711083e41488f311ea22a49018d810e7a1c74350889d0cea1df451d8d77147e333c302965f1bfa595428e834d0eba083c16f816706061334a62464397a635b42ef45eb855638b22b4c88518d6373428ac8ed0606060c88896d88a270744af9976b2de6243408b891c88371d045f682af17e11016618882911da44443aa807506061014b6c8bd8880b05fc0c18d5907f706dc0a293410a260fea201c71d0e7a0c0c32592aa87cb0cc43aa807503a21d041f28bd308da30aa1f2c59b0e821d5403a86750d3a177c5e589510eaa01d45d1845f22f223cc44e875500ea) (ReplayFast.packedGroup 6 0xd440b68717138a020a10bc37314d216841bb94230c6a06c43e7845909b6211a0f9c37314d21d2c05385a10b16523410b81f31b6655c431581368437069c35c85e70e8e17f409281f3814e16842c594551ad607a43079117220d07a638081cd06ca1dba0d3c45f014e16842bb87010e120dcc41888f109921dca0d1c0d329d1065e1b9874b032216842c58d6b266a1c5c4788d2d0c6a06c422c84f4824b1a640c8818d08be1e2435c914704ba463c889856b081a134424184b481cf32546b78d770e861cd2051c0a3074600da05fc0bf0b3a166c68940bf9a3e167c6c540b9817e5e9c06040a7814600dcaec809180ae028c01b81d1074620fc8da972f0122247a051c0010d7a098a000c03725260002049c6b3285625b404940558156338a000c263006e015c05c805704c600dc1f480010146088402a8da90b36371a02ac05704c600dc110800123620fa478380a300aa039c05387790249039e110805506260744af987552f8a0f440cb81a701ce166c6d440e7a362068c61e8c6917562d2c62d87410e3e039a0d1d1b115921a740e895f306261d54be283d10bfe07a439c81a311ce25cc45486cb0b36300c28d8b8483d3303c5ce8a791bd9069e0e895f30c3618644eb85f1121216f2053c4790ef229fc24e859b14ba296c6d68be7170a3694390867904aa0b6c2e086051c924fec46588c906be0d848c3889d104e432c466875d04f2114c21183ff014e54ea092cd8f1b8e372c6248bf31b862e3439086050352049446586f70a39068e390821a832f46c41f48d8f1b8e372c6248bf3171a1d0439080e68147028c05cc26503e5028e1108dff23622e8433c91d901460fa46e78c6d03a257cc60986a105b6065c31180b906ba0f2413d89b1025e130426e86cd19ee2324413974c825f157c2de40b99bfe304c6368ba10c4629e46f88e010e42068c1e483c504f626c405c90dd1e463fec0ce81a11fb604bc7cf41a38c4609546ff86a11b62380439e836f06e2275c2de85412af61d8c473882b034e09e434880a12d29049616d86a10cf21c8439e93fb0d96232c46481252c49065e8d88ba106260744af987552f8a0f442ff8a791be2186c30c838f01050496413831f0c7d039e18981d12be61d5410d97c511ce0f4445483ec8147088402ad1b107d20744af98447124a277402a877b0aaa08fc7068225214a12dc01384168003015c01b826304420fa400091b104ee04946bc871d0e724bfc479889d043607cc051859b034630e2051cc4501ce028a092c057006e098c13b91b10442000409284af22f223d447988a9113a065c0f481f3034630ec5a18ba5186e18140d441e9a36212bc8bc88f3113a23d445481d12be601d410f81e8832f46c425783e91b1a30cc39c821b03e6039c5ed412580ae00dc1318221000209dc8d883e90e82065c2cd81f305ba049462341f383a257cc0f94277a3624764189822107d20744af9827685bb039c20d422187d20744273838b2ee20f942c4400185ba00dc02b826303a257cc18991b1000201d43aa97c507a217fc1108be91b5636bc5c386a10e35088601b805704c6065c6bc871d0e7a088497f4001806e015c0e895f3000207ce70180d5232a1b0448e82ed221a11744eb84ba832f098c01b805703e6065a16ec05704c60b741fd82fd06450b7602b803707d2098c0e895f3062647648d88277888e24941bb89dd0ef626c498a943d1c1a381cb4e8277096e2554aa889650b1109de2d68330842301d44b58388834b3c1471440558d721d1c2fe85e706260ddc1fb85e30d721d1c2fe831300aa0ddc1fb858904ed068e35183830e4a4aac2cd88f511e623b4454889d218623e48cd81a3076a2f8c4b38be112d22f9442d86751c5a4a7430296551bfa08ac74d83612b45068e6a292ab11ea22a433a8d470e16350a092c2af1885039e4ab849f11ea22a46a88d551aa6181415781a916f9028e5f7841b17b5000602b803707d204948d88001175a31ac6318c67169a1a9c3914001a55623d445480011b562fa46d78da7170e19d44fa4001a55623d4454920311e61c943be8509000230446068975181625e496e86752cbe37f434d8605253a0c1411582111d361514b6e40018a124aac47988f511521c943be849d1aee58941838305000235f433a8dfd05b62dea000c6a7255623d4454882b11da1df46bc800115222e7c33a825505b65d3413c81a92ad21b3c05180e7085e114c1db41258efa36446e48dcd1b8a312c5fa871d0d361814aac8c8b11e60b6c28e8b8f06020e52054d55911ee202c47a92030e4a1a740d281a30152049428082ab05ba237430387c08a034e0403286070c124eaa257c71d0e4a30ea10fc1f303a257cc189875504365f1439c83d117d20fb45c341e9893a36bc5f28c3b14aa295c5c1869d0e4a556416d938100ca23d42ff842f10565d340f4815307a107ce0e895f31c0603544ad95e5043e063c0f9840d19d1065e02b867504c600dc8d881970e3a1cf48bb822191e6227410dc1d12be61ae418987552f8a0f442ff875f06ba0d4c1aa821b044217cc0a589d71d010f463aa91d92d06538c1c484090436062c0a58a5087131d54b4194e3081a0f420cbc6b9093a12bc0cb8388876f1eeca4543898b3630420cbc3830b361a843aa867518d60e245cf9559032e095416d806511ea0edc9c0882b10ba)) (q (ReplayFast.packedGroup 6 0x187204cc68b09be47d422a8789132a0604aef80d30b861cac37796410c4a1014a73911480b702a4b94805583fa351400981fd00aa02a404c80a70346164434e845516fa30cc6c7805b2ab223d44b980751b12225c6c391bb0e56590202dcb7d1866363c5ed95590e4a56bc16d88f51b0e4e0441586910bfe016c31f41a3814e16846da8013014e4b440b6c5911b1e2f6c33a85df2362325a04cc0a900aa07f40b6801307d202645a18c3d182e263c2f4821f1749026600983e90762026452f8ca10346087e06a86c12f9a59340f4ca7d221a0aec21a80828347004c5f3821f14fe11b204cc01307d20ec405392ab0e4a23d441588a90132035436097cd2c9a0aec0258435098228440d18c9d17020c0c34182570c8229f40bf85d5223d068e34e80651d360b5c2ff96bd078250fc0e48ee881331c941f480130b4209d433a81a30606177c5a08257013209da0d1cb53176256bc0d4863f09c6326a0b6c01303fa02a402a92d1223a039e08d92d1223a05b4968911d255623b488880e7179219d488e85df1909046e34c878908aa30f45f38a5f194211b453f8125228e068c78e40a980aa029c05481fd002607a408d80b98b2216842c38b7d19a202ac79f93d9261e02e47bc41e980261acc34692d105ee337425c95071faa18c40f48373044107a61d08a732832081a08dc1e908be046a054c0130152015405385a10b0e0a240fe8db505524b441d8859116fa334426780ab06090aa6154859118650aa6154955911da44442c88bdb1cda325a144c0a9014e168402a8383236207f44ff80a70b420aa414489c6855316446c742898d3a13a447a88a90512465416b977d05510a26274828905531644668428991ea20ac2c88b7d2e9a2f6a0fec0a70b2a0152054c0550152004c0fcc0a70b425dfc0bf8193076207e42ca82750d3a2d940fe8b43187a305c51386a484eb2e045f18da90bd232720fecb6503fa2e1466a88b117cd07f639284e911ea20ac0fe83030bbe190412b8b4083fb2d4c638974d176107e6be6964d086a0a22054c0130151065e12f819328060e9c38b839a8153015405385a12efe064c96880a90b2a30f40b6cc39182e06545d240a980aa029c2d0977f03264b4403380a9194233546d48be714be1a741d9846d04b21cdc53f87ad14c2231c51640a980aa029c2d0977f0326019c96892ab11da444407380a902d9039e5f18e6d193902a695588ed222223d4454887b0e4a4b440c8818d02fe19d405483031cda19045dd864f099e4f8c23885ff07ba08445ac8be10c022f7a054c6750d3a4aac47a88a924061c949688191031a064c0bf826f0efe12746388bb1137226f44df93e32efa17fc11c82df06e60e2464685c1239e180430382a90556326c45e96e70e561a4c0fe93af089a0ffc8b588c303f20a544388869262a06c48e28837055a02a2033c595014d015605385a10246039c0cb8013059a0ae402a89052aee0bf494c861c80ab01546d88c3f1b222e1c66b83e10d06113c05588f512e621ec415847508ee13041ee85db04ea367a02ac0a7063e01542c68ca71b9e2e3c671825707c20b74033431f8b42271a02ac055060f16346e7427583da4b8cae4827480ab0f8447a882b0b1a2e3c671805505ba437c13a825505ae46545fa42dd83ce07b43088dbe859b039c00980a7032e0b7418382cd1b6230fc6c88b871b56439447a88ed105622a4888831f17d2436c65183030e590c1e22a8013014e048c2d083b1060e36c461f8b871b56439447a882b11520c7c5f4895b1c7650fc3488d9f03da1614818431fab5e18fc0d484e31b3d0c1e16680a6860b3ca4ad0908c80ab01545c742dd814e039c0cb801305ba36c461f8d91170e36ac66b867507c202ac26788f510f6598a16ec0a7032e0b362c68d58832f039c053819703d3004c1f483b1012607a414cc4df07c907a6359801308be1684bbf81e909ca47544ca81ad208907a62d0845f034e004cbbf858b1ad651540f48fa4832f004c1f483b1014e16840cb80d50d825f34b26804b086a0a2415d910d1b250a26abe939b078d065e00983e90762029c2d0874b06e6065c10f827728aa0a2404089b112ba06ac1e3428986e6168414481cd039206ac1b28b9685130dcc2d083c7214609ec2ad83751ffe30b46184277843e0dcc534845f0f1215dc380871711e222dca11827700f602044d884db078e06bc8a98b7484ef1d2c922855b22d6285c27095ce843f0dcc53486b90bce0fdc15d85d505fe0f1a0cbc01307d20ec40b6c5a1032e5dfa073c0132362048c968816d01ce1acc346972905ee337447d84b905723f543188d67043e08863a58220843f0bdc1c082991d86266c1dd973a81cf46c40b692d101ce06966518db1187e36445f48dab04b219d4181872503061902073c0a7236205b496881230e960dcc0d2821f06e61d2c073822084cb0b34826422194d225742ea81450f9d06961b98a690e961ae42f383f70baa27741e287cf05120a04be294bb0e220c5c0d240e783fa039a10fc0e70e5618ac5ac843d0ee9039e99185a1043e360c9e288f301ce271a10fc58d1b91086e3398cee842f16345fa41f3aa06446c4bb416d88be05b408dc6b305ee337408d81a7808a012c249416d88be46c496880a70b42069c0c8821b0e960dcc53481f3042e1c0c89d831510621dcc71e911712fa) (q (ReplayFast.packedGroup 6 0x1de39c83e908be069c642846d053e2022039c077170d00e661280a71a9601cc04c8b6d02361a5422a924f10c2351c2c88d8b1b0e00e45ed409980e6352c05380b90132164439c8d8b0152334403a8d890c0a4f8c465918707f102e64a5924f07465afca0c82090b4216445cc839919a101ce6a580a7244e0fa42d080732f9a593421a957d27365bccb5e8349079101ce5b68d470e72047c5e4846d116231c2032c065014e016c0398035017216842f640b9814e02e46a54065814e01cc2d089c7014e015401a805b1a9601cc05c8065023711542c88a4301520354360978d03d24772032c0a700b6015401a8d4b00e602e44a5809908aa16846da85910d3a19e46c7879511ea25cc28d8d870d2221845ed82db00ca168c0c640998b223632039c055006a016c6a580a708be0fa403981a701ce02645a18c3d182e17a414f8ba481cf024c22f8807034e06044b683690e4d026603b83e907621684bbf817f01321c8407380ab19aa126463840e78126162c794409988be069c1f4829f024901de22f81a707d22e0c5a9873908da0a7c5a04073806a0fa41d8805500b6352c05385a103f2156484992f918f24e442d1869d212e019484782d705b612244048e95287e5af2033c0d52eb20bc4b5e91e70886090c47d8a530baa0dc41e4405b80ce00d402a80a70b1a356405383e900b6195c91385a10ab20ec4849405b814e16842ac86570246016c66780ab16f5016e02d93d91e79016e22f87890aee1c0438496511e7a3f947db930f0336403a01ac05b0d1a1acc039878525d20bdcbde83ad006a1cbc66e972926860a14124865080e7026402d86b300aa029c17b92d100e647d419585ff00ee039c2ca811b095e309495588f311da2274888816d0e721d74404846d180105b664f8e6d17c901de26b914880e74b4405385a100ee01cc073c59501cd01ce88083a1054201ca03bc0a70b42117cbbf81a7205201da092cc9f1b5a334c1a38be48133016c05385a101320bdc482833b03be160a04cc12300b6015405385a105ee4b440398099065617fc092816d1b6230fc6518be91b221454955416d82da31b463592ff0e7a150c38e927682db088439e85430e421d7447087c30f260c1a092c4df23ea048c2d085f9132a156439882610b0204940d68727050e3ffa04cc0a70b42048c03992d1013236c461f8cd719462fa4257868106060964320817f03065dfc6c84099814e1684091807325a20bdc04c826b014e085c10f85a10b0e1acc955872511e623b447b889d22221f14110854308d217fcac884c10b5620f40df83032db205fc0db81f30371026609185a108be069c03bc58b0c7901ce35991490c99016e039805b08aa0154053807701324b3c2ca91b101cf0c7c2c880a9992e2f6cb898d8c813301dc0398055014e46c4968859502da02a203bc05b00ee016c03980a7223a165496880e680e7016c22a8055014e01cc8d88099259e352c1d6932118624c8c2d087310ab232543c183031d62360439e86f9240a35645ec81832db102668d8807300aa029c96881a5042e168464a80990a8606362ac96b4813315a4700407380b6015488e807300ef0eb43d340739afa029c2d085590e6242e476c8d4b0b424c846c08c310e7a32546c18a410cea4a741618d770a0e0494090405b80aa029c039807700b64b442ca8099015335e461c8739023d02662d08099138e02a439c846d266502a66c68cd317ca19dc0e240998b4238d202dc5a100b61a5c1d385832ace0e5203bc07300aa029c03b8595184a0264054411f993a11b45f140998e72117c967811f0b42026464240a988be4b3c97486970b4202643c48d79193e334c52c8be5099e11b41d983ad0e7e368c0d1908080ef029c2d0809900e60154bbf817f031a06449688067015230ec61e8c17144e1ce403b40a9832e1ce40548c9d0de22f8a054c0a919aa2eec0ca8c7081531a7426780a904b62f9c1a68e9b17c217fc10840a98d3a26fc650834d01523a6a0cbcd79193e36b40ca8be48133065c0c9977e80e70154053809900e607f4968825f1b5e30fc6c88dab19ae328c5f487210606060c227867704b21a84100948284d71634625425f875a168411085430ab2160c84842218b1a37320fec0730132015405385a10ab21cc41d68c311a96117c96786970f0a32543c183031afa333c5ec93210246168435084cf2116360452081a31aee181428e88cb1241068e22f86b90cde098412e88bb080901ce04c8055014e168496881a30b0e3b7410f81fd1b2236ac66b8ca317d219d4350807283fb087c2d0858703fa085a10fccb51c0217ac6e741fd8b42271c2d091730ad2150c20190b91b92338c49e85308347029c2d0977f02fe06340c881a31b6212bc61f8dab19462fa433a8b4e8347068c65a8c6d152a37fc67b8c130606133c33b86a12db2215445486c90bfe0e2431141a3834626a46358c67183e2eb42a190c90cea133c350929d11ea318c45494130711068e955872511e623b444e911103460c0cb6c8c1112f630342a18469253a17fc1c48c0a83471c944ed8cb118ee32cc2678469069a02a62ff83891919026612f862f223a029c02dc5a10af9015605380a900aa016c04c868b23ea004c1d8890513ce12e417e89591d860f1204cc0990b421e2c34591f50d66115400984d7120a19bc17e826b2262) (ReplayFast.packedGroup 6 0x1e92047ce711cb6067470d406784120492032c263006b00d404780670776425a01ac08f039a074403383bb02ee00d40cb81510eae0194b6f92110381065e04781d100ce00d412f8274822728140c780288133023c07b8067006a0eec0e883bf02a21d5c15b96df0e2e14342888e1523a258dc04c81bd011a3df2081c73926361d82049d5032029023e049808f0662044c047806703fa00d2049c03500ce023c08982770f0a05ec0cb854b0b5a15ec2bf824102a20adc1b791d70652266caf983c7121a5ee40cc8f7d02061e6c0494241aa062bc20cbc08f262a00d40338113002609041d181510eae06dc19481972f765b7a120c03500ce023c089891f03fb09dc1e383ad28562bc2089c263006a019c047827704ca0a1408985bb02f60dbc2ec4113850a011401a808f00ce09dc132854b050e054415b87c9036e0ca41e380cf07620a240fe858922ea0a5c362803500ce023c13b8265050a01141438151036e0ca42a587c9019e0adc1e383b1051207f42c49175052e16b4066836f28a61d5c4e485a11c4a349436191971f6a044c1204297a70a05b44e84113884e09bc34695d30226123c2f78027079a172cafc8297126e24cc237803f02aa2e4478d4297884e595c26c41fd856e1d5c0a895b50d3224340fe8297133d0a2601a8067011e09dc14382b7078e0ec413782650a9605443ab85ad28a616847848d250a321b0c81c8fb5047210bc173883510721fd444384d908ce27241208937119e24ca143c08f006a019c13b8265050a01142a580ef0f910a16578803484ef05ec12581510eae0adc0db81bb065203cc69491752f7614fa132c03502a2023c132833104ca06ec0228067011e05ec01a942b01de540c0469283036e27a41c883952f723df43ab8a8284cb023c033803504bf065c2c2408f806a023c132809504d5023e12f803504ee023c135c1510eae0adc46d826a84ef475c01a427591b61612132c265006909aebdc8182844308848594265856e592446d811a84bf097c4e0426386e6019a0fec7171efa07f48e8425fa8a6019a120c2412011096e2d19078830300bc0198fb0829b1d243948791016a1dca089c6e10dbe10e4357841481af1d5c4da40a981d65502018c0a900625ec4839403180623ff2054c9e51ff9019e089803500ce074405480d728aa584cbd883a32d3a15ec0c04125ae4a315462b40d7a1ae27047bc857f1efe2f0a054c06703a2044c01a96132be6050c2a5854f056e3e0a033c0d7039a072401a825b01ae04940d681ab28fa044c1de81cd039200d40339085212e16142c5850d0ada02a41798699028634a40a640a9806a146412f4067824a044c06b81cd039200d4ac782f30eae29a405480e700cd049606b8113077a07340e4803504b6098a032c12500ca5702131cb1d212d035e01a8151006a044c8eb95f3065206ec3ab9191062a0c5c0c680d684bf41cc7b18fc51e5a3ea406d8087119e1fe43fb884d0fc646fca6e9025287e410212dc01300cd044e08983c9039a07240e880350786096c05a821711b21ddc0d581af1daa44fc60a8243059622948188fb920fa0c845d1425b8792074401a81cd0392019a110c6c72175044e01a83c90392044a0a6c53f0e920534b5284948417082c82b903b05663d7a10fc54d13b1085e05a89d88423418c7af905f0fae3f62089c1130265083e32d89f284030b841328f9883fb078cb4741f98be638f20f9c7f50f7907a63ad892e838b1d6ca8741a7880222fc4b841a5a19a10046a641a38eae25720cbd48922e906563328d4c831b00a47be840a830714dc0258f9a80cf054403341258df61c0429c40f581ea04920c0c90d02a21d5c1bf411babe605443ab811a82db33642f9895e823f23bc27f811e82370ca408d414d888254d20a1c75701510496256807280cf1d5c8c880a90e2e019a08fcff902be058c7c3411baf723e6c0a6819881cf154c2a8808281732d345a38591168902ae31089268153054498e919081473964734409983ba23aa049cf49133d02469288135262a050a03bd4192f7101ce21a850280cf14fc032d2a71a51016e0bd855a80ab47c401cc7f71d0d00d601c806500b6015c05191a9006a083c8da86890f421c0cbd481d100a9016e032878700b600d467c805b0b2e352a032c09100ca016c01a8cf90b1e34f2032c06700ca016c01c80131a8d019e01a83e9041d01969be805b006a33e402d806509963512032c039006a489c3ac85a10ab213ec85985970e61016e048859326fa00d404885951a110156b97891e807300e402a8c24807301546a48039006a015467c826300b6163c03280670f0e362a033c7250efa4bcc3c3874d193a35e49558da1060623cc47692dd2222141c35f90cf0c922f8a032c69f09963a6c3a687b51a85016e962803880ab00d41318593006a341c01c803500aa1e1c681405584c64b143a68d050a864a74680403980aa00e401a82630b2e33e202ac03504c6165401ccd4b006a098c2c98d09006b1af401a8055014e016c032803900ce01cc18f80a680e72d0c2d080e7012615645b797911839019e01c807300ee0a6405385a110ee02642c886891486019c054409999ae328c6c8830304ae174a03bc073170e2df42c880a680e700e405385a108be039c0d383e9012615640398d4b1a8e1ce403b8f3d015631c4236829f1775))))) (q (q (q (ReplayFast.packedGroup 6 0x3205fc7070e261c5437f9587103602fa01ac00f006902fe16680c0816f003c1fa865d0b8619542e293ef016e29dc05f82a11cfa1b641188ee285431c5437f87130e0e53dc40d8a770b5e0f1c98a83ab0b1102fe05b865d27de16bc0078655017e39f436c82a104c22cc2118ced11c4651e423782308543003c73e85af0cba195436c824d801e0a8459840bf816e19749f785af0caa4e7c05f42138412099205fc74f048d02de75d93ef001e1c1c38985c50b8e02dc0ba9499262a0ea4a15884b1c2201ec4c88f0e816f199c38a80b713e23dfcbd8828f07720d042bf8d56816f4fbc2d783c927de090432e87070b5e003c38986670b8a17242e380b72856384416895f903724d14aae807b04263c3a05bd3ef04823acc05b83df02f6197432a939f0e0e1edc09186650cce17141b7893505a2540c66d85790a96475405f40b78e2a1bfc38993ef0e0e206c974817b04823acc32e8655273e1edc09186650b120dbc05b8d29010612d42a580be838f003c0e397248483003c32e85c30caa171436f8632838f003c2e185c528ee071a114c24104c900361fa80331cee08a40064247801e170c2e28633166101361dd83bd009908c659a8cec838f003c2e185c518b1039e0e3824680b7523c1979141053a355a026c00f0cba170c32a85c50dbe18cc8b0400f809a347400783bb1d750136007805b046205e4073804d0e0e1bfc1ea83c281cf003c02d80ff01ce110476140e7801e05dc02d80ff13123f7202dc231001e1c1c37f805b01ce28943b840e78462016c383865d0e2a195437f87710dbe302445b405b801e0efc156404d8e0e1bfc02d804d0ee1016e02d84451dbe02d400781790c6d016e6f5800e809b0eec007c3731a3a0aac38386ff06e61dc411884451512016c026800f1dbd013638a833f067a05d417c400f85561c1c37f83730ee209348c28a8900b61954118804d07ea0f7433285c50b8e4cfc1709435092a003c07397cf01463b04ac782c285c30b8437f805b0caa1e842c542e185561c1c37f83730ee208c42228a890aae3d5a16fc4410b5a4e6a156c04d0eda3afc75994b507ea0f742e18e7f16510aae5a4805b10f208c2153c341054d08aea478264826f057490c405b9dbe08c405a87070dfe016c0ba8e8929ee04dc11887070cba199438985ad0f6e2c8c2bb82aa816b153405a41378ab611143b8405b8e0e1bfc1b9813700b6277209bc3730e0e1bfc3b8823106e61114156822b026e0b7c00983f507ba199432a97b12fc90b7e5448231009a155c48c8f56826f08c432e85c30caa171436f813705be02d44be42df84620dcc32e86550dbe5134156822b009a1c1c2a687b7164640a44e142ad8cba170c32a85c522f6092436f8136845701341b98231045617142e382ad016a5f3c05182c387ea39dc7688e851c86397c755823312fe5332156c22b049a08c422283f507ba1c1c37f8557042a3f3c7bf83f51cee3b447198e23084e11bcac642ab809a270a115c231088a197432a86df26c208ac118804d0e0e197433287130a9a1edc2bb8b23138509963338655053a0fd41ee85c30559003600692188147028c8e18e8a848f1c541a0944284830fd41ee87070e261c342e186ff048e0cb42ae40e5801a39940728e0a838307041fa42299d0a08a4746414d85ce319473840a3808600f471540859c7e52ca026c04d00ca0df438386ff010a1dc468e8958810b021411887070e2a170c2e286ff06461dc2042c231009a0b7c05a80850caa01341de865d0e2a1b7c17090ef116d0136118804d0482028c120814d05be0c1c75a4241846201340ba814d08820b7c115c0b50ab501360a6804d04c22f14ac38eb480b746143b8404d84620b7c0a68441016a0b0c02d824101f6353c92a826504de0aac74b83f50b8a171cbe78ecb083e156c0b79469009a054c1fa8033121e1b14192822b22690b0e1618e050b8a171c11882df016a5f3c0a687070cba199438a85c924ba0c7c0ed84bf2f1a06c412f431f8cba4974091823105be02d433286ff00ae26842ca8597008a27dc4fc430fa7860192161c2df060e0532051d4f7014505360328ce7061e08c43b682df07ea0f743328655063e1254195814d016a162c1618dd0865708c41878175088a0b7c2ad431f846205d4222876d05be1c1c32e87150b8619542e286ff063e00642ad8fad016a1b7c191c33d049204da18fd31504610c3e118876d0cba1c542e186550b8a01944968341026e45ec36f42e186da0192115c22b05c10c1e93892e924550c1632a86ff24c90b9e0b381651ccd0b867188e8e85bf004c11887070cba1edc2a682dd8b420002166d2e90b1108c638386ff243d08ae118822b1cf10b0e38386ff29ee58443b942bd86660f0200cc01900d204c215dd15911560d443aa96b085730dac45542ad9cfe317c5b942ab84825ec46a742978cba195414b86da855301b403587b0854339dc721819b0342397cbd88e228533197432a86db07920a5e6fc86de850f0c2c8ac828706a10a261858cbc850f1d54b308340850b1ccc187826c83c70d44335823f057a078c417822484ef24ac8a1427587520192132c3f507ba4f64afa849084c733ac51b4261a92239a212fc35b06a9090670e8e72803f23447f24017803e005c00e8261229507f624494488383107c2148ec8832f1abc31c41258b06) (ReplayFast.packedGroup 6 0x139c27b84f90f9237d48c996ab028a3d5a00bc01701ca15e457a81f700a1039602888db0b11014600b85a100a215e40008af480a3014416e81730b7a162449280e511ea23b445490c315fa035c260869d2ef6467436785ff05ae448c0a48ad5161e2b141a683b301cd05261e4859f08ae0dc44eb8ade80a30b74581401780a215942de818309ba13cc27680170292046a00bc565138500360068016858700345cd42bf801a17e215ac00d113d0ab600682b48557003459242a9801a5a1a153c00d059d0a86006843e84ff003413f429d801a4d8a14dc00d13590a660068e18852f00344a0428f801a359a138c00d06850996006914a84c30034ac0424d801a56e2123c00d05910906006959a84630034abb422b801a12a2114c00d057d087e0069430842f00349d94213801a4e3a08cc00d023107be00693bc839700348ae418f801a19ba0c5c00d0e3101462de818309e213742d080510aca168408d800080a315940328001257a01420c1c5650b11052618987c90eae0f241a983550292381a0a7c14f030501de0fb82dc80a30194028810d073e07bc8ad929b031601dc0c781ca8237046c8eb40c58d3a0312104d29300c907deb7280648397044c7be8a6d0cb60fac44a85dc838f142ca6c40e5a2ee039495441c192a245da0b9c6750d022b6a0b4cb190b362c320a6c021004e118c47e4135826a4944012807f07dd04be22e85b482475f0c3704113a832044a07dc5a1258a0002073cb0b26f62ab2072d1790e3a2bfa06bc73916ed02fe1b58f3481731a743548aea816f1c0c36840a394d2035a050c21f042d026635581ca8127055c4444091833a4d4a036c0a1151901a61d481f680cf00f4261405ba1ee0f5a026c165134501260e89144806b1a0c352400f898219c2006cedf001e1c1c389800d00da00d402485af21ee4e2a01ac00d006a016a024c00d0a76003c154804b0092011c2e2804c80b7003c154804b0092011c38387130b86171487b8fa71a1e29645248a4d149e180c76b8e74806b003c00682a90096012402387070e26171487b80350b5a01366878eac806b0034389870721ee01a4036800f025d003675d804d077a01341dc805b006a00340079465017e358202dc035009a003400787070cba199438986ff230a34d43db84390a6a12d44d081da809b195437f805b0f42019c048803500b64ba42e186550b92013491580e48123016c97480912456019c2e186550b920392048c00d001e195432e80670dba00d4a2d93511dc500d601a800d001e1c1c3898559294610dca4c853e80cf00d402d8707001e17142e186330f5e003432e86550dbe269c03e806725b60244047c065115d019e01a86650e26023a01ac05b0caa1bfc3d08035077a028a02dc00d0dfe26842c240359d76003c32e85c30caa172401a92e900b6024c36d822925b6019a049c00d006a016c974800f0e2a170c2e285c90dfe18cc32382970682268405b405ba5d2003c32e86552456090436e824725b6026201ac0a3012600d402d82291c86388c0cf91f91cbd00d6049800f0b8617143198241052e269c12484d70069024e006800f0e0e19742e186550b8a1bfc04982410dba1edc75981231af235c47718dd70b2226843018dba81473aec051800d0172039c6f3824c81cf003c1fa83dd0e0e197433287130b8a39f48c28d3528b629dc21c8d5d198614d425a8c611a7e0ff467e40bf9cee169476d40b99d76028c006865d0caa0a3c915942b1c2202e436c800d01460a3c915942b1c22093405cc00f0e0e1c4c73e827128b614d402b40a3817200340518307017d039696d8212817f1d3c02d40b9801e17142e182990c6502de3338655053a197438387b718aa317c05c40a38cba195436f800f0a523b442d38e76810b04040424093801a0c1a042c44121e9016e007865d0caa1b6c59840358cce1c5432a82a6801b02dc01a8101001a016c27b97431eae05a4a2b405b816e195437f805b0f42003401a91850b5a0214a32865d0e0e1edc2d6800f293202fca33857909ba43aa042c0b70caa1bfc02d87a1001a00d42d681730496442405f405b801a00d41dc949c801b02dc32a800d0b5a00d48c281c713d655bca1285b100b609842e28e5d1d99016e05b86550dfe00343d08035230a071c32e94210e0e1c4c38a9587150d003601a80b7230a19540e389eb284a028c2d681c10cba50842d885a11efe27c40428325001900d600780b70caa197401a805b0db613dc3d8807d01265e7c9284093801e02dc01a805b0caa197436d84f70f6201f444d86650e261624047d3650aed016e2d8800f0b861714319809300b608ac1e5405b8b6216b404980e5001e17142e186330e0e16841fa803307ba19542e486ff00b64ba418292db29320534a329455012208242fa88531a5e0704a348d0f2432554c047405b801e17142e186330b62024c02d80e701f60cdc13240fb801e17142e186330b92084a073c6670b86195414e83a922d902fe32e86650e2652642c494670aee214c7989365097e5e4a02dc6670e2a195402d40938cce195491580930536523c1e54093a45603ec24483a92236024a01ac0b70b5a16c400783f50066197438a8655010a071c27b86db113644ac14b84f90f6244cca128227125a09240e08e8b017e03943e68813016e16b42d880850b4200d4073400d8e9e)) (q (ReplayFast.packedGroup 6 0xfc09d87f90fe6208c4268dc1237e0d8c1528f99063a5eac0998fd9003a022482b87b905660f3c7af87d320c50066003804702d629c47cc801920ce03fc0d58fd9035e04240278f5f039e020c113821120d625f460a856284233e647ec8109039e415c835906904223f640458f990212001c751800d1e42036c0b0812929521f9c21887dd20da537450b903a8423001c7518251001a41aa0e7cf99083a110421d843520d2417c8318161079e129c28f83ff10d61fa4095c12906d204aa0cfc24920d904e605a8364803329c47cc9051077641340af81ab1fb200bc0b58047039a06bc0278f5f01da129499687e1109228d48368019010643ec76a84450422418c28f906881f70d2c14b40d381ba299c4c540c7a58e031a067d4991f3101862218a16800f001c8354019849246fc80e401187de417a003c0111f82168400c90690b5e16b4a4c8ff520ce3e64075815d01a6033c83081b11ebe018429690630842001c91c40cf81a6006483485af1fea00447e094991f3205742d6906701d616840e1880f102a21a443780cf0a9614b483184a12a265524a79896320bd034e28c80cf803241a42d785ad20ce00447e094991f3201847af81b120c216847fa80eb02ba070c408921d01a6205443780cf011a03bc07d849d13861afc94440cf80223f0400c90690b5e16b483394991f3201847af81b120c216847fa80eb02ba070c408921d01a62054437816f13c255ec96280cf1385034e2d690670b5e3fd40088fc1008e05344a685792c3a2782067cff520ce03ac24e80d3019e03ec4f089dd2af503eea81952108ce53f482f40619fea16840308fd926fa03ec03bc03700ee000207dc0111f820d1c1e4406182ba066c058401980223f04023854101ca16c400c851f20c652640088fc103563f64833842d0b423e640b080fb1e4203dc0d7804f1ebe03b4252932d0ae21f842338061018103ee01780111f8206ac7ec906702d63e040cf81cf035e013c7af84a5265a542c3f0905f0f9a089c219401980223f04023854101ca06ac7ec80111f82011c2a080e50b62419c21685a1035e3d7c07684a50116031c3f0888b00323e640b0854680c33e6419f802f02c24134828829512761f3200cc35b002304e4030906b0022419c2d695f101c9004600880fb00c241ac00c80e4802300447af80fb00c23fd475194f702ea3f642528ea50a32149c83194bf052e10dc484802529cd004607d80611fea03ac83585a1008a0d0ca15950301de039498a848d29ee05d41d2905f1fb2004401b8e55130a089c0e5cd2920c50046030906b068603eca81848d20be00cc02280e5262a043475194bf039604140ba80ef1fea055c28c854b0a5604f400890630fee089c4fd4343808a03ec030906b1e420ddc1a18b3e86ef011407d80611fea03ac26081570b42070c408921d06ee545c057905f08ce546c83185bd130a0dfea7b8fd886ef018483580891fb20d0ea7b80e481f701847fa80eb02ae16847cc80fb00161f940e140fb9f320d0c834806120d6041c7fa80eb0b420ddc28c852720c60dfca8180ef091a15fc82f8093209a05ec6948909044e03ec72a437f80c20df609c81ba86ef01847fa80eb02ae1684a9488ce86eb264c1ba94f28687192c030c5a10686419c0308fd9021641ac2d790690a4210b4a3a43759ebe119ca814361aa36417a1afd2a11f31018683592a11f32018482f834320ce16bc8348521085a06b47af80ed136e233c83187f72a3621bc23393dc80c306b41a1906725423e640aa836106be109c019803f0b4203b426a95ff110622043f580610e1e0da618e806486c306b42528f5e86bf119c23797211e410d6ea4c8fc086ab03ac06e90670bb23d7a1a3c3490362415c81d8f5f05960acc55541fd885641b2006d49524564e5c0fe868d00190d0e2d8906a867f0eec828424f849e3b5219ec559108d019e78885a51e7900f6043803d01c600b40339218866f1614500433181ca16e2196c0471a550cae1d1970685c70b8c614830b06d6464402b42e3863a019457b41c786061c8434e87410c1a07b45038a631076393c146821b046e0b8c0e34203840650fc12296bc864b019418243238e3a1ce4b57431f81ca16da0ecd0c70d7e1d4435b81d886370c2c97b8ce706ee1322183c61f23ce149427781c906e237d2182c2690f4615ec0ff42f98b7e183445c42e780d202fca4c82e084fb056413e82b3108a1fc440f8b5f1d0d0b861b582ba85bb0dac03242cfaf3e0192166d1ff164d0abe39d82ae800f038425180068593152c2a78f56849711144c391d4830703942a6878d26fa03ec581912101ca15542ab89dd1eca1e342a680fb06e6284c0c181ff93de2bd20b9c3730e960c2cab1937f0f3a52640b9418386e61d2c3c49123052e0ec4185937f0f3a05ce44c81fe81cf08d481240e5a6fa005e07380170af6039457a411badca0052073d37d01cd0146bb3805123cd044e27385bc81cf044c07380170af605cc08d89ee82e7039c5814113802e15fc0b983130d12493c1d1918921a20f1c87e831b2382044c9f4866d05f60bf4380910307b63b5436c4173802e46d418983a3078e0f14936824b05fe04042de41498cee1a1455140e7a6fa039607285a1002a005c2bd811a81cb005c03bd5d900c9014627c84f70f91005e9be801700ee2c0200bc5bd002e) (q (ReplayFast.packedGroup 6 0x647e085210a8206b47af801100ba018c01c807f02e205dc7cc904d04c6233c4db823b12761fdc831906d03ba1f8c0fc85f3054a050c20c849d019500e69508038802300647e08521002241340bb80392f56229c8a082b8808f150402b8547065a10740414039a0ae06b47af80191f8214842a0800d1f32041c2e6906701fe073c0418d99065a40ec16582b312d5004600c8fc102b604fc3fc884d06c60c7403297ab20550036113821106ba0034834816700220d9400c8fc10a4208040f4819e802300449078fd8801b01f404080070ac600447ec821129ee3e640068fc1020e089c02f400d801a001c296897c8023004410880070072011c7fa80191f820564085805500ae146409e87fb111e01ac83485cf0a8e419c214835a80d7011c7fa8019000e015402b803902fe01ac0064055808e3fd400c8039002205fc006805500e641a4035c52b04220d741138ea3037a0f0c6fb8297040101560238ff500323f04085807d00f208441ae8227010201ac02a8f95248d01ce2d1906b0912419a035c0471fea00647e0810b000e084411380812716017e3ac80559f820564a86404780720044023848920d5011e0238f5f009e08440b18039002205fc1138079000e419c726805700be1464058913120d63d6c00e848d007a52fc02a405f808e3d7c1088163002205fc0038057281202c483580650d62161202ac88d20d2416c2a34047842206fc01c8011001a0d7403c8ea328561a6402a8047251212cc15683ca80ab1204835404781aa0034108835d01023a8c10982170d76395c20c403d8912123483380a920bd00e6008846702fe084479080391fea2cfc0b18a8a807300e479080890022119c0068211044e001c00c8fc102b2042c74387f90fe6213490e87ff06c60c7403280af030a3e042b280f5095a1e1c57240399e42004410882271ebe00f47fa80191f82056408580471a3600e2023c0191f82056406d804720ce1294ab54047808e417c241906a808f011c0fe403d9ebe013c790801108ce05fc0068211044e01e4040800702c6292c048934b075e1274263906700e61a2c4ce84192812478c572401182fe003410880790102001c751805f009e3d7c02a8ff502c600f427e8133093a3c8459f950901a61f7c2d290690536004201ecff501ba058c0bf822700fa01e4040906700d600f405d81a5003a127499687e10f9a00bc0988f98807b3fd47908b3f007906968338ff502c6022c06080bb0042104c28c81a51f8214b4834884729be48942a341a581ba042ca3587f706b2414414a901c80ab017c7af804f001a084411380790102001c75180191f82056408580551e4202ec010813320ce03b40d284130a3204f43fb954106c1069683380ed042200647e081591ebe1274ab5413396c65124255828e80ab084400c8fc102b201e4003800d044e020401680db00aa419c27e849d2a36542482f87e1008e07f43e6405581b600b410880191f820564006822700aa01ae213836080bf0034108822700fa001ca81887d1e42419c0168f8100be3fd400c8fc1007e05640858e870ff21fdc426954123e20d9c82f842d0eb25a94834405f801a001c43e90670422089c03e807900d6169ca81817f1496058c003887d1e423e0401690672696070c48d846f1026486451a905f099a41b41f88627164100467cc810927450036040906304fa0d1c7ec81331fea084400c8fc1021606943fb87e300223c8483580071d46265c0068f5f29b6419a008c3471fb200b4108906302663fd400c8fc1021606943fb886d02b209f403c8081000e092402f8f8109fa127429383ff1c2e0f3400842498086089c03c8081000e30148f8906d0846107c210906920be419caba86290a09069600c8e871f8104ce1a39063008608441138163034a3c84525802d01c604cc833842123e504ce040806b00f201f4113821120c609f41a38fd9034a3c8452580e3005a010c0038505068641b41248627203a04cc211841f20d255d482f413381c600b40b180071d4648648f885a50fda41a41848132868708440b18043044e10948f941a5a0d60d2c1a3807900d602040038ea3001a069483380570b520d0a1a5c27d000e160a1a3c36904fa418c03e8079000e4d64790834b1fea0d1c211841f084a41a482f906d2d4a18b4aba434b9e423f0400380e3069608447e08159044e20cc72387f900ca2134a98436980320d96108835d2dee3fd21adc48520bd09f613e906a86971464291834392fa41a213ed06300860844113827d1e4200b41a18ff500323f040ac834b20ce3e0421091f1068e1fdc7ec810b1d0d0d2e10883431fea00647e0827d1e42119c831848320be107c1e783471fb2042c74387f310c60f8a1a3c21100323f040ac8227035a3d7c06d8805094e4e621a1c27d1e4200b4233906300860844113807d02c6038c1a190670906417c20f83af1fb24d947cc800b1dc90d0e071802d20c6010c21090ff0b4e57fa13ec46720c60844244848d20ce417c13e83431fe909f683183cf042200647e0815921fe09f407681ad1c963f621a1c16301d609f61138a2884a33fd40058b3f22824142108c36f209904ce14d8f98808f01f404080ff142e40ec00c8fc1008e042c0838fd91f3206b4bd58f5f20ae0c7413e404780323f0403e808101fe285c81d8249203a075c0168159044e) (ReplayFast.packedGroup 6 0x1dec1b991b121b60f0cabf823f0111002e00f81cd1442007c00581ab23f9002e8d8877b06e62884013801f02d65b341e1800b0102090c73080b503a2156a005ca21003e05ac3bd83730e960c4c31a839d0632198c11280ab00163982013ca21003e0c4c0d5839d072e0ef4107401fa5c2004c00f85bb03060194580401f86e60f1400f8e61016a004c1f485e100ad007e131877b06e60f2411f83c514420c4c3c5801f016a11140f78119012a11fc0298617044a009c28b405386e60f24131801f088a0254970806515561dec11f91b10ed205042ff82d700261d140298b03018a2bf2029caa7165a2cdc53c8aba803f0dcc1e4877b2362098c0a0823f002616f400f82ff04da47f200fc78b0e960c4c1b99571120e1dec1e48263028246c470685ff14424b8488d943f00261d6406c80f905de09f42de811f07060a3c2c5858508ce1594132801f00a627045fe81871002200c42487d906ce02bc1198f1684cb2704132428f940225dc132427d8b7a09b615b8193066e015a132caab163e2ad45508a791641050617e814084c71d2c18997c484a705bc0bd40899cc20dcc220808907890946b3d9266809b182c90c40218042013200cc021003109260108330842f00842f2421380420c7a028c02100a108460108306825f008409742018042284a0fec0210591005e0108016830700840c140e5804203920a6c021029902160108084834f00840d340ab804202aa0c6c021031907e601085d483d3008414f41cf8042189a0e5c0210671070e01084ee837f00843e441a580423c520cfc0211f5906760108ce883370084421418b8042275a0bfc0210b6905ee0108e9082f30084512417780420f520b2c0211125050601091ac827f00844a7413d8042463a04dc021013504ce01091528093008402440ed804244b2069c0212205033e01083108197008487a40c3804254ca05dc021208502c601090fa815b008481340a980423df204ac0211ecd024e0108f64812300844dd408980423d72041c0211ead01fe0108f0480fb008477a4073804223f2035c02122ad00a6010802880c70084041405f9d860086010836b14d1008603289188037250c7b4401180360084012802704da004202ac411036d013608683110315012e1fc9187119603540258dfd04a65fb2025c5c10d3618141fc88b3230e432c46584490f55011e0328ab8807b123430a40198592153c2a586e32eaa16b489340118f0a1a24132400d866650fa005cd290bed001e0038ea300223fd400c8f5f00963f0401f8157001641a40068f21005a038c01e9067008e3f6404a906b0b4a148402a887d01ea1f4c243847b09061ad482f818f08520b1c026854704a2223413191f080ab002c834804b00223fd42d280070a6e015a023c0191ebe00f483380111fea003479080e300be4874005906900963f040ab8007021606744a4846710fa418c40c9376807b002c83480111fea012c0238fc0801b002c83480111fea00f483385a9001900f600c806b1ebd0036003805500323d7ca81800d0ff6223c3fb800b20d200447fa804b1f82055c01f906b007a1694031854680bf1fcc006c00b20d200447fa804b1f82055c290813e8017002c0088ff51c9a00447fa804b1f8200647af800d0bb205d40bd8f99209a52bc3fc87f1109a203c8df83f3203a41446fb8f20801700647af800d0016419c2ec817502f63e6482680191ebe00447fa805f01c63c84035c08d292a41aa02fc04b1f82041c00880931fe9002e0088ff500963f040ab80191ebe0034075805f1f32041c049904d02f601ac46787f70fe221bc40781c3001603bc1ba81ca80d7001c02a405f86fe05d40088ff500963f040ab800700be3c8443a934b0a3211bc450905e80bf012c7e080191ebe00447fa800d01de336c694843d20c6417c2939501097a2a3a025c0cf00223fd4003804b00be41a42d282e280bf00447fa800d02de0d52025c04b00323d7c0d88fd900223fd40cd8c2e809700447fa80191ebe06c47628fd8803301ac28c80111fea00647ec805f29ee3e6402580dd00e62c4c7e0407382a201ae003805700323f6402f80111fea41aca7b8f990096169c83395871e4201ac24e84a70b26165c8318b110e9a3c2a035c08702ba213a02fc0111fea41a40b2804b000e16944c58813111601ac216805e80d700447fa804b20d205942d2898b1026222c408921d101e1f7400c8fd920d603740038ea11d3a419cac38f21010e02bc05682d52a121a1412a86ad118210a402fc54700ab146402b404b80323f640258fc100223fd483580072932002cac390670b4e054402b404b8022030c1be4047800e01160ab85a9085a015c28c8039a8e604fa00cc01902fe030c00884d2803305fc0088ff501ba3e6483080190fd2204461740199f3200449d08ff4802300647e0800d002241a40bc80391fb2042c0238f5f008a03c42ec8d290106419c831843d0a4e417ca8088730ff60502023c0390032030c0de403986be06b47af803920ce1294076801120d200647e0800d02aa041c4c99063009610dca958f212652542201cd057035a3d7c008906902f200647e0800d01fe11046948d990106418c81d82cb0a4e0acc8c5896a80230cfc82680191f82148400881c91fb2042c3de87fb111e056c0068007039a011c52885a3038a419c221906c8023)))) (q (q (ReplayFast.packedGroup 6 0x41447968f632a064a2423e848b0451030e0879072811705440d58fe10186424c0d78f6314e23ea484b80c701b6423c0458feb00ca1224915810d25e2162a045cfa90212424c0b0808b02521f9c3fe818481b7168c02b40c7a12e16c42d08fe11f52042484981611ec6423c07084a5265a1f843f581a9063a4acc01b81268187030c2d79096818705440a581ab035e030c9da8fa88187031c07b80c312fa04ca061c0f726fa076c0ca857712fa156438080c31061031e7f081091ec6022c7968feb01b62bdc57985930b1a031a0c2c18515ee163457940b3a0e608b411b823b0466059c820905121324094059908682f310dc3b6876706920a741ec937082cf41cc1198167204903be0728af6817b054c0ac806306de41ca046d30504de02340778ebd017a0a0c149902504564a2423982a505d60b0484c83351b7a4104843908903ae07c49ab93b082cf41cc75e822d046e08ec820905121324d7c13f410f86924102059c10f01660efc839410f82f2424c07e85d7048a3af40b8810f0222045489f80bb1f8a3f847a49089211e0b0429187d71ec502ce0bc909302ce0d742148105003a00940ee82451f520694a1f82070516172c059908f03be119c37485b1212d077e1f3885f0fde06a6032812881673cb40ee82070b9650fc13780650165066e3a387530abd05ae939855a827311049b5404795be011c062c1410b2e02041714047808e2c0a04cc58b027902060e8806f80320922023c047258a2bfa023c16b008e2c041a6874d15f5011e9be803b80262bfc01d8adf02d6011c037857b010101be8b495390f4a0cec32c865b013201bc56140998112449c182404795ee06a456f403b82d6119c36280c50f3600ec27d90b480774df406287990e5e04343c28adf08961a7c0b5867708ce00ec1d183ad158607bc04c8aab03a204e45b98ab704ae0c0c0ef80470cc63bdc454972d0552478471082731d0504e63c1844b0d3e19dc0f582f880770314397810d00262b7c225869f07460eb401d40c595be031457b937d0351031609c80c5027215ec9be801913850206040859d160504e60098adf08961a7c0b5937d07460eb41d5819b0f3e49fc32d803b00de2a5c5588139159501be225869f0cee07bc04c806f155507be3c18aa9157a2cbc12b85bf2c3e146a037c1d103de2aa455e806f165d07be225867703be07ae12b8a9a83bf1e0c34f82f9156e0c0c02388a92c8e0b32023c855071a59940a0403b959e2a940238b2b0f06095c18187db0056210416b93f5007506a62cb8b028337119c36284fb02d642d200dc3b305b6006a0c3c9c300324fba0b5c4c515bd05062cf8af2827f042c2a441398e4218340f6821a824b077c092411f8752094208cc5730111005e2d880168207005c2db409183a2277473082f505e60242057d17d03a21e8caec801700ca00641824089815e20fc17182690b22022207cc019018b074407240af856e0e8c87192930cb60c9409240aba9320aea029c71f0c1a19cc39c8903120225cc454889d0e6a4f3c2e8977b1c92503c3e38509085207ac49c404d847a320200ac757056900164d787a9000a2ee405592ad2dca32fc5698595002900d60cd92f6800b00d42ff805319960014ad48cc4800b00140268ccd0cea031460d85df18de56bc05740c5800a013466686752526177c6374053800a013466680350bfe183466280ab1ec22d6c2f4929318dd01360558035000a004c665860d2e36331201ac0050d3a02ac0298c6f076601341d583a9199a00d45ad404d81560c2c0298c6f04b20ecc00286c5009a33340098ccb0e723da44818901115206a45ad9407198a56c429e404d800a1a7433a86e4800b3324002979f0155001608c8ccf000a2ee402683b318de014e94980aa809b33240628cc701f200145dc8119199e047c6658ccd0d4e1c744ef89e30c76240444e804d05ee2d6c2f4805318de4a4c60d404d8e76074480389cf0b42001c8c980e906ba0dac081875f00ca10c40264005999a047c665871d199203e44f1813918de5d9c028836b0d0e1a341c28c1b198a00145ad4139a55a02aa08fc0f90562332208dc50d027e162c89341198f0e332207cc2e319921e1c66780f90b2a32fa07cd6e5015503160558cc9018a5e7c66640c5adca1e1c66780c5021a0c3463787550c8a5c0466282230cf6177c5dc40c5804e32fc3c3859b199d02be8d88b5a81570194569402781020b8c9be8d59004e309c2ca96e51a79009e18e8026812b183438f869d0e720ae40f3828d0b46086a040c089190e4df40408d588113082457a4081804e0e0c2d087a902362bd2013c06515e9006600c801fa6fa2c0a00cc54d15fe1ce42a08027003e2c0438e8081153602243ae85ff00320c8c57e408991c2237c42887c3218643941c3863b156628cc56140198a9e152c04186e10032139c57a859d15bd02062a68aff003e2c0438e80270e72153c2a5854101260c8c57e868d22562b7c354919b120223fc44e87c30eba17fc37084f124ae2b4a00fc027003d014e39087391471009e0e8854f0a960adc5788ac307662aac04a9193019a06fa00fc1510eae1e1428c96e500ca0a5c7d78b3b1f8d002e510877b06e61d2c18991b10f16002c00f8027079208fc12987772ae255fc05d86d7120e088c95a402781fe05ac0308e61088216cc09c401f8016) (ReplayFast.packedGroup 6 0x541dd8029014207440e48143290e01a2045c15904ed021e165808d116900a60a8937d03a206ac04581af004a00a4165808700ad022e01487092e02022a043c20b010e4d0404c8be90b262f1a04cc5950b2e2efa046c061143100a6014808b80ca07440a8805726fa022a014c02903a202c41dd815107520eac9be814b035e526477d81dd047a209410281f90c3202ccac9809903b500a60e880b10776054418d83ab063a4df41a7814b035e06ac01289990432023405e81f9056a107404f82d1013a19b4014807307b206740ed409f8446054402b86630cc21b04003804f03b604f474980730b1652642ac809f091212340358981030208dc6398fb71ee2057c06f94c4817b197cba740b38d7201fc20484be81630d2402040a9ae0a3bea043c0870b2a4cca021c04323b9029e77f83211e2d027613382a7048e0b42046c3152dd901ae12d907a80931a2c24a4001804a0234000969d009253dc0128001001a06e2024c001004a16e430782e280435b9401b400180420b3c42b82e3059e00943c380e503fa0002010c08d00d600944e0806500d6064404e80490b420082024c56d0f12064417883e900d6019417b809d07720a1410f803700920b8a04ec025011a01ac48f408d85ee50acac78025037101ae03580252c4d01ae01294f701ca29ec01294f701ca0444178809d03625e64032979f0b0a15ac2b683e900d6029c0f1808c814f009407282e280d7009407282fb05fa01ac0e588472f92101c02b409d804a52640dd402187720bc41cf82f7050a0bec01282e3013a066401087890119027608b8286804300cc2ac839f05ee50f4bcf82f105fa00940cc87890a1a0084b5582311ad5008601985590a1a1e24bcf816f0a5e020c010943302350236423860f013a087a045caf30b2a2c0a043cbf50b1a2fa200ec01d00461d5c0a7407b82a24ff403240698eae4632031caf7108e183c0e1858680bf074c0ea8025039e1b8202ed5a12c060304b6486e100f601e40cb405b87620052022c703175d010e04d812e802f16b400b4041878600941e2403f862a087201ec0a900b500e604d817e80671d2cad5879d06e600941e2800b05ee004c1d84025877a0052006c00d285609d4012402f85d20af4bb64025801a50ac9899503004a0194b7280692ac634cc01b82e10e12168406a857503b50096006942b00ca06bc15c836b118900367f3903f19e20034032831d065e52641de8b60802b00bc7e280151f52041c0aa812b005e3f1400a8fa9150a1f9a00ac025007200360178fc502160094006908f01fe00540198441017a04ea019c02f1f8a424c17287bc802b1fe4426803321260094006908f01fe05c42208063044e00bc7e280bd002a53ec3ac805f06ce41ca019c7f9109a00bc7e2810b004a003484780ff002a05c42a0815b05ca2bcc032831d0066018c113837906c641ca019c02f001a423c7e28443213207141b59072801b0054012802f1f8a01047f0800d01b203f407880f7000e3d8c79680332126056c216803d093a128c8449183210e00fc3f987f7243a1f8c68d94d505b252e201fc0411fc200cc849802f1f8a056c998403d805e26347e24033804a003403d8ebd0066425a006c015004a3af40069097276a16bc98a811505861562006d093085a00bc7e2803f001a056c01e8f2d27561fc402093311fc100f60068025212e424c0178fc502b601047f0810b007a421c0218f6318ba0a8a021d09300820054017942b26260b9457985a3006d003684b9093004a05c4113805d00863cb401e9087008a119c00690991daa28c4844400d8476003483940458c2a0092021c227004a05c4021846708de421c09a816701620ccc073909880870174849842d005e3f140208fe10216010c02284d905ca07cc44140458b46424a021d0930b460174849842d005e3f140208fe1021600940b882e5027e1ef430987f7276a426443780b3049e53cc844403382e216bc0194041a542009201cd2a11fc100560128ebd276a045400a947c801b08e411a822f20a24094820828b001900968018ebd004a16842d385a5211e424c220829a806705ac14b402585c600cc0ba802f1f8a400c75e808d0072146409894f7052e00940828fe10a5651ac91890890fee425c0c4886d0b5a534c84790870942544a01cd003011a00cc0ba802f1f8a400c75e813129ee0a5c012801d020a3f8401c9089130a149c0c4946b212e52543fb94d3211e21b4a809086807310dc0cd97ce8067092401782e521263f14801815700ae14dc84b8033211e4d748438429007100ce0178fc5008a424a017c08b02a2031c017824900ad00be0b78151005e157c06380a70116400c75e841d087a10dc2208445210e422484790990066010c07580c32432058c0ae907301f63ea2017c0c7005e1554171402f818e029c0a8808b20063af404383490eda017c3b5836d2082426406c81792236010411790891f5210940178136810f1d2c3ac80c7014e022c801907302c6125c8288087021a1cac88d82e31f52023409681e12485021e06380a702de022c8018177042a067c8478f631e5a021c4c140c782a2022c063900281b7110425840c78b4e16948479097212605bc09c40c3847608bc061408d81d6023484740a782a2029a046c0e901c6037406390511e5a3d8c26e808c818f3af407480e301ba)) (q (ReplayFast.packedGroup 6 0x94423835102020bfc0089499051100de2d08037000b0014579404785fa1acc01282130496032c020403b80020bfa01ac00527822bca00bc0052dca2bca002c01f0e820014561801706e600ec180934715560ba48c98034807700ec00b874b000a165457b81d10122060cbe289dd017616ea01dc005158600ec55983030e824d1c55592d10b3e012a01dc017023e001200bc017000a00ec1d482e680771d04561801715560ecc355919b11fe214446a8ab2802f005c01ac59515ed005e0028ac3002e4b44b688053006a167c5754035811a167c57640178d1a0142002c095000a004401a8172800b027404c801f0e824df45618783000a2aac35583b32d6e240c47f885100762a6c2f482db008e59fc00b403b80762a8a002c09915fa027404c801f15862bfc029808d00ea001204ec053003e025416296050b3e2b7a04cc053012a004400f8ac3153617a4bee8aaa812b2bdc2ca801e806b0dcc02080350071023633a808d0bbe2aac0628ae901aa1b0404d910d14fa2bcc2ca859b15ee2c5c0c58532811b19d438e97e90e3a2274b2a835d230e597c106835102a20abc579403b80762ce42f48acc81131684040c1f700ed01e6273810280b70b7402040118022016a031c01100c501c60088b1c80bf0044090405d8022345a029c0111601012e0088aee808f004456e403b80222cda01cc011076100be008858a804300442c440138b7205ec2dd40118022004a00bc255105611ac13c400595fa011c0024011815e168400b8021002100ae38b8315023a03b200ec75704e1006e2c280138056004c00bc0650021004e009801705325a6c1d580bf2932027c04e82e32f3e0044002801b0b2a351200dc2b903ce0dac185869d012a19dc26785951a820074a03835716da006c5e4401d9a82350ca03860516da4f8c12b88c9104e437a00bc09d05c616440134013a1f2027417182990b2a3212008c09f013a004400b8ab3021a4a1c1d5801315ee007457e809515f20ae41b580bf03f602aa00bc0110232004c555809d002e027a00ec09f013a004408c979f1566004c55580178e7211b45614013802202740098af70b221654579972b004d004600880048027026400880130afe0012009c0110026005c3d18abe802f04645614013867649fc04f8ab3002e1c84008809d03a2004c56d8b2915465814913867f01722bac58c84510179004e00e889d013e027493f8739002616ec2dc84410a8200642af875d2eae05bc4518ad0803b027434e833b24fe2b2400988cb0b7616e426080190d9e5d5c03840178d120142008c09d0022007401780170af60cac56180390d120434559872f2e72112402583b311aa2154bbb8ae70b3e02045844017807200bc00e809d0f5200ecb838017030d00ee04e8011007200bc3d4879b0075012e0288aaa8077270c0e880190b7100e6017801d0d12004489584e7004a00543cd85ba805f00743448467005e00e41d681248073004401d8ac3007200bc04f809d003a1a240868ab30e5e119c009805d153607b4b8980a5155500ee008802f0e02500c044403980221cbc57c402f803a1a2404f80110e5e119c04e801300562b0c0178aab2eb2479c221973500f2084431c402f8e721aac1d9919b12062b7c90b8af880570e8c00a401d95fa0044397810d0e021bec04f809d0f521e1401d80b115ee492c0448ac300565c6455592d10d825dac050801d2f72098400c80ac8057027c008809d0f5200ec380872f01622bdc92580891586027c0868ab30e5e027457c8027122e244c02940118056493c0158039145e2bdc01c802b0d1e119c009802f04de012c008805f0119004622f868f0f0a1acc0c780b321ce069c0c880110e66387cb0c919881672bdc046c3270139012e06c809c805f2bdc01c802b0d1e119c04e87a9002600bc362803b0b2a017c579402f95ee119c046804b2f3e00bc551408d813a2bf4bde85971531017ebda9174809702cc5594039804e00e457b8591013900e60158467013e027439c877f2e364bac93f80390292017c55580c1011a2c64360807500962c5a060c02b24fe02742cd80f915e5017e55985a12e262b345638a9705b6166c0038af3004a006407740398f52005c2d0805f01de00640ff402b813e02743d480390186031c06e92eb01825e7c3448ab32d8a005c8f38aab00562c542ce8ae680571aac33e802b15c62a64560844f017900ae33e86ab0efe112c015859d153d00ae2df82550fa200ac43382d702450376063809d0f5200e457240c78072027406380d995ee165c56f40c7813a1ea401c803b0af61e7cb62865915d6449c0a040c380720e8c8fb80c1813a1ea401d8afc814b127417880d5040623ec0438f171eaa054c0e480a5109e2a0205ec257060616fc39087390efe3be42b393f28073026404e809f156600e417180b10167027c04e873915fa47dc1d18ac308da07a455540b18e722be430693e31196227449f940f0b222bcc2a088db004d00e6975801d0f421e7c1d1803901f2028201cc01d15662bf457c8a9b158627ac0e885ff13a900763448afd0ca6119c05083d308b65ecc0448019013a118400e80390369028604f8ab3013a0c14579891715f22a6c0e38ac2813b027400f402f875602fc34b82e705d200bc30a92d2813f004c57f809d80ca02661d58014811b2b5c0238b1880d3) (q (ReplayFast.packedGroup 6 0xc002800900c900169be80888007074403280292ac61c240018029037a017c00640038776019401481cd039200940d6800300924a8400e4003877601940468019035a00a41a8820d2ac61d5403d82e3063a0094001806b000a011c25b8981004601746888e2d1a8d00160038fe9044214840454003801e0eec03281ad254207240148351039a018408680251df60074054823d133243cc21d81f88003014c0088005003e00043d483e9115d000601080010022001400f91b1009500060018011000a00041ae801f0f52002c0e892e112a2035c3418021038223cc44e8013160a2c6c2cf80150ec1004e001801f0f52004400281d125c21a0c00581c111e62274000835d12a2035c2ce80171a8e2b840098760802f166c00f401595c6004e2a0801a80230adc0094003803e004457b8003064d00460018005001646c40138011006600ec0e880168023009c0018005236200ac00885a10029009e0158003000a07448ca96f304920bb412980268057000c002937d07d2270a00bc55f04910056555800326fa001c16d8a9f006e2aa2001c2b7002e000a005c00b0029009e00283e91c061afc02189c2804701347e5852121590086016829907d2000a008c0110d7a01440c9804f00050046873960d00a20082006c06926fa00340088345115d006600592f70005003e1d4800e802b00d40014013adca000a007c3a1000500261b58022800701940028015007200440a88757036e0ca413580190012000c0158013001e063402a825d0089004e0a881b7065209ac05a80190026009a015c02b004e1d5c0a8809b042e033401f802f007a010401881bf0e09013e14c8004809b147c9c6401b80f2006a024c0870035011e362816c808b0afc00d40418936006a01dc6c504f500ce36289b08063093400d40018002006a017c6b5003500ae346801a804f01a457840018002464a00dc0270b42006a013c02b05c6009c35e858f1a0500ae1718d7d0b22009e01381f715f9009e013802b005a07646a280570b2a35f2016c5a126fa01dc010402b80ca2bf2010c3e90009006e00d81d1004201bc0024021a6fa2ce41f482b702d1006e9be8080802753c4b544001804a004c1718001005e282c01280130012000401782e30056183a000c00102a2009417882fd05ee006caed96aa8037000400982f100660bec00d80710a1a06440a8802c8003004c0048001000a425c869801a80270004012806f000a1e2c1f4803b00260104bb88047004206dc1c98230802700ec0188001004a01bc00283e905ee0bec0b791d9010650f421e8445130e012401080128083009417882fd2d5500ee01882f105f6009427382532f3100c6000802500de0014970878b05e20bec10981130daa1b4c069824106e205140be9455036500b63ab96df034614fc2078d2c802705bc009402b804a02141e24023808200241e4401d850e013477d401180d20012007c31700461d5c230825e80134df4016801d001200cc2ac4009805a009400881b72f6206ec079801d00e602441dc800f00ea282c2208f77224a018c05d8455005615846d9856f048a1d64022966d29ee09141138cbd0012025473d80e3014e271a007c3b9004a06ec70681b72f6203cc1948065063a53dc018804f048a00ec06a91251f6a07d40078f891fde08b450a404fad3a00c4498831d068232ec38b80cf06c621143f8804f05be03d42418058809f3ed40fa800f295e3e22016c025002206dc0dd801d00e602441dc860f00ea00047a34011803a01cc04883b9004a004403e860f00ea06c4bd88067009e01b40168065063a211c0a280bb00fe0684049808f2711024e2d290ba811f205ca4c8fb680ff3ff48078817202501f60d897b102de036c505807529ee01941858cbd06360b4c5838cb91ad207d4018803b13023c447c48f5320260a940af823b019101d600d81930009004600e8073012200940dc801102de211c03182f10da61b5403a8d85048101d60488025108e1b5c30789e7005d018e0318c0680e70e8404c4011804a06e404b8091003a0ee40398315063201f4706933906a601d4384857700fe0804008407f804a06e400e809d01aa076a03ec2e9013a024a03ac66d062a06e40798e0d03ca091417f80d503b6244419e4073829600940dc8097012200741dc808f00e61964334866100fa01fc15084fb06f6211c03a8558811f00741cf8345011d01ce01281b901e600741dc80730402024c703837b00ea0042039c0250372007404e80d501a201cc0ed409d9362026613a8004812f024401280830132025c8d5801d0002001204cc6b309ca092c423409589d64082048c01d00ad01d645b874b2f9601d410a406381aa09ea00ec2e300c65b94032801c8057040417f82532de50076012860f000600740158b190b222ce2031c01d003500ae1dc802b05e20bec012979908c2068a015c2fb00660004171801d004a051c00d806302ca282a00ec1510a1a0ee400e8577029a1194051401d82a214343c483b906a2251c9fe8757047e0074155853f005600e42b682e905220a048aa81a2811b01a40488005011a00a4510409183a21564014830e811b07442ac4075816e111402240518b42019414c8076806f01dc01b404b953e00de2cd8a9c802300dc171827b1362157c01280111c0e04044234011806e0b8c13d89b10abe) (ReplayFast.packedGroup 0 0x100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33420 : (runProg 6 (evenMask 217) (s33420,get4 s33420 0) p33420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h42 h46 h47 h64 h78 h79 h91 h96 h106 h111 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33420 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R (R Z7449 u30 30) u46 46),(R u1 Z7 1)⟩,⟨Z908,Z4530,Z908,Z908⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨Z2667,Z5872,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3690,(R (R Z7735 u30 30) u95 95),(R u68 Z173 68)⟩,⟨Z1104,Z4706,Z1104,Z1104⟩,⟨Z1959,Z5540,Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6394,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1235,Z1235⟩,⟨Z2080,(R (R Z5712 u42 42) u106 106),Z2080,Z2080⟩,⟨(R u121 Z2933 121),(R Z6754 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z608,Z4265,Z608,Z608⟩,⟨(R u96 Z1439 96),Z5161,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2395 u106 106),(R (R Z5787 u42 42) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R (R Z7521 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R Z4566 u42 42) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5365,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,(R (R Z6025 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z228,Z3762,(R (R Z7802 u64 64) u128 128),Z228⟩,⟨Z1127,(R Z4761 u78 78),Z1127,Z1127⟩,⟨(R u47 Z1982 47),Z5557,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2810 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R Z4033 u78 78),Z436,Z436⟩,⟨Z1302,(R Z4885 u78 78),Z1302,Z1302⟩,⟨(R u47 Z2196 47),Z5729,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2950 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z663,Z4305,Z663,Z663⟩,⟨(R u96 Z1528 96),Z5192,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,Z5807,Z2454,Z2454⟩,⟨(R Z3206 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4588 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5390,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6154 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3808,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,(R Z4815 u78 78),Z1161,Z1161⟩,⟨Z2030,(R (R Z5664 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2848 117),Z6602,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4158,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1338,Z5064,Z1338,Z1338⟩,⟨Z2242,(R (R Z5755 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4389,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5260,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5829,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3327,(R (R Z7237 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,Z7671,(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z4622,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z5410,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6294,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3859,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1195,(R Z4850 u78 78),Z1195,Z1195⟩,⟨Z2060,Z5685,Z2060,Z2060⟩,⟨(R Z2910 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4213 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,Z5131,Z1410,Z1410⟩,⟨Z2293,(R (R Z5771 u42 42) u106 106),Z2293,Z2293⟩,⟨(R Z3075 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4474 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5280,Z1724,Z1724⟩,⟨Z2610,Z5852,Z2610,Z2610⟩,⟨Z3385,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,(R (R Z7467 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z915,Z4549,Z915,Z915⟩,⟨Z1797,Z5305,Z1797,Z1797⟩,⟨Z2673,Z5966,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1113,Z4719,Z1113,Z1113⟩,⟨Z1965,(R (R Z5544 u42 42) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2781 117),(R Z6410 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3935 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1256 u27 27),(R Z4870 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2095 57),(R (R Z5716 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4274 u42 42) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1470 u30 30),Z5168,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5791,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R (R Z7545 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4574 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R (R Z5375 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2705,Z6054,Z2705,Z2705⟩⟩,⟨⟨Z243,Z3778,(R (R Z7817 u64 64) u128 128),Z243⟩,⟨Z1131,(R Z4767 u78 78),Z1131,Z1131⟩,⟨Z2007,Z5566,Z2007,Z2007⟩,⟨(R u53 Z2820 53),(R Z6520 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u42 42),Z4133,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1316,(R Z4890 u78 78),Z1316,Z1316⟩,⟨Z2219,Z5735,Z2219,Z2219⟩,⟨(R u121 Z2973 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4312,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1537 96),Z5204,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2472,Z5812,Z2472,Z2472⟩,⟨Z3211,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7637,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z4596,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z5395,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6186,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3827,Z304,Z304⟩,⟨Z1174,(R Z4819 u78 78),Z1174,Z1174⟩,⟨Z2036,(R (R Z5668 u42 42) u106 106),Z2036,Z2036⟩,⟨(R Z2880 u64 64),Z6634,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4170,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1375 91),Z5083,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2267,(R (R Z5759 u42 42) u106 106),Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R (R Z6900 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4398,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5268 u42 42) u106 106),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5834,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,(R (R Z7271 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R (R Z7681 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z4649,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z5415,Z1925,Z1925⟩,⟨(R u117 Z2749 117),(R Z6310 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R Z4854 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2065,Z5689,Z2065,Z2065⟩,⟨(R u57 Z2917 57),Z6719,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4219,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z5140,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2320 u46 46),(R (R Z5775 u42 42) u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3092,(R (R Z7015 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z875,Z4489,Z875,Z875⟩,⟨Z1739,Z5284,Z1739,Z1739⟩,⟨Z2635,Z5858,Z2635,Z2635⟩,⟨Z3413,(R (R Z7397 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R (R Z4554 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,Z5311,Z1808,Z1808⟩,⟨Z2681,(R Z5990 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3733,(R (R Z7759 u30 30) u46 46),(R u65 Z207 65)⟩,⟨Z1117,Z4727,Z1117,Z1117⟩,⟨Z1971,(R (R Z5548 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3993 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4282,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1479,Z5174,Z1479,Z1479⟩,⟨(R u47 Z2404 47),Z5795,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7098 u95 95),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4579 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z5381 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,Z6094,Z2710,Z2710⟩⟩,⟨⟨Z251,Z3784,(R (R Z7832 u64 64) u128 128),Z251⟩,⟨Z1140,(R Z4785 u78 78),Z1140,Z1140⟩,⟨Z2016,Z5583,Z2016,Z2016⟩,⟨(R u117 Z2834 117),(R Z6549 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4144,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1327,(R Z4894 u78 78),Z1327,Z1327⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R (R Z6852 u46 46) u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4381 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u78 78),Z5226,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2495,Z5816,Z2495,Z2495⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1018,Z4605,Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z5401,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z6220 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3831,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1179 u95 95),(R Z4838 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2046,Z5672,Z2046,Z2046⟩,⟨(R Z2885 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4182,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5105 u42 42) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2276,(R (R Z5763 u42 42) u106 106),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6942 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4410,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u65 Z1689 65),(R (R Z5272 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z5838,Z2582,Z2582⟩,⟨Z3357,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,(R (R Z7693 u30 30) u46 46),(R u68 Z165 68)⟩,⟨Z1077,Z4678,Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z5523,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2753,Z6330,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),(R Z4858 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2070,Z5699,Z2070,Z2070⟩,⟨(R u57 Z2922 57),Z6733,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4238,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5150 u42 42) u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2344 u111 111),(R (R Z5779 u42 42) u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3100 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨Z1761,Z5289,Z1761,Z1761⟩,⟨Z2646,Z5862,Z2646,Z2646⟩,⟨Z3422,Z7428,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7506,(R u65 Z25 65)⟩,⟨(R u91 Z948 91),(R (R Z4562 u42 42) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,Z5333,Z1816,Z1816⟩,⟨Z2695,Z6006,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1123,(R Z4757 u78 78),Z1123,Z1123⟩,⟨Z1975,Z5552,Z1975,Z1975⟩,⟨(R u117 Z2789 117),(R Z6480 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4012 u42 42) u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z4879 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z6809 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4291,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1497 u95 95),Z5185,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 Z2412 47),Z5799,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3202,(R (R Z7117 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3551,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4584 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z5386,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,Z6110,Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3801,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1153,(R Z4796 u78 78),Z1153,Z1153⟩,⟨Z2026,Z5654,Z2026,Z2026⟩,⟨(R u117 Z2844 117),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R Z4150 u42 42) u106 106),Z493,Z493⟩,⟨Z1332,(R Z4900 u78 78),Z1332,Z1332⟩,⟨(R Z2238 u111 111),Z5751,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3000 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4385,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u96 Z1643 96),(R (R Z5248 u42 42) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5822,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3319,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3596,Z7660,(R u4 Z151 4)⟩,⟨(R u53 Z1038 53),Z4612,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5405,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),(R Z6254 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨Z1183,(R Z4842 u78 78),Z1183,Z1183⟩,⟨Z2056,Z5681,Z2056,Z2056⟩,⟨(R Z2906 u128 128),(R (R Z6685 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4197,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5127,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2289 u106 106),(R (R Z5767 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,(R (R Z6970 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z817 1),Z4418,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5276 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z5845,Z2602,Z2602⟩,⟨Z3376,(R (R Z7342 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3674,(R (R Z7722 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1100 u30 30),Z4690,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1950 u46 46),(R (R Z5532 u42 42) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2757 53),Z6350,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,(R (R (R Z4862 u42 42) u78 78) u106 106),Z1224,Z1224⟩,⟨Z2076,(R (R Z5708 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u57 Z2929 57),Z6740,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4251,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),(R (R Z5155 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2376,(R (R Z5783 u42 42) u106 106),Z2376,Z2376⟩,⟨(R Z3104 u128 128),Z7042,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z897,Z4520,Z897,Z897⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨Z2661,Z5867,Z2661,Z2661⟩,⟨Z3428,Z7439,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3446,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z911,Z4532,Z911,Z911⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨Z2668,Z5954,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R (R Z7739 u30 30) u95 95),(R u68 Z174 68)⟩,⟨Z1105,Z4713,Z1105,Z1105⟩,⟨Z1961,Z5541,Z1961,Z1961⟩,⟨(R u53 Z2762 53),(R (R Z6397 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R u57 Z1242 57),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R (R Z5713 u42 42) u106 106),Z2081,Z2081⟩,⟨(R u121 Z2934 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z609,Z4266,Z609,Z609⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5788 u42 42) u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7071,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7525 u30 30),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R Z4569 u42 42) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z5372,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,(R (R Z6026 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z236,Z3763,(R (R Z7807 u64 64) u128 128),Z236⟩,⟨Z1128,(R Z4764 u78 78),Z1128,Z1128⟩,⟨Z1984,Z5558,Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,⟨(R Z1310 u30 30),(R Z4887 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6837,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4306,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1530 96),(R (R Z5198 u42 42) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2459 47),Z5808,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3207 u128 128),(R Z7131 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,(R (R Z7601 u46 46) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4592,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5392,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3809,Z281,Z281⟩,⟨Z1162,(R (R (R Z4816 u42 42) u78 78) u106 106),Z1162,Z1162⟩,⟨Z2032,(R (R Z5665 u42 42) u106 106),Z2032,Z2032⟩,⟨Z2857,(R (R Z6626 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z523,Z4161,Z523,Z523⟩,⟨Z1339,Z5079,Z1339,Z1339⟩,⟨Z2248,(R (R Z5756 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6888,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4393,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5261,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5830,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R (R Z7253 u30 30) u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,(R (R Z7672 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z4634,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z5411,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3860,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1198,(R Z4851 u78 78),Z1198,Z1198⟩,⟨Z2061,Z5686,Z2061,Z2061⟩,⟨(R Z2911 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4214 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5133,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2294 u106 106),(R (R Z5772 u42 42) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3076,(R (R (R Z7000 u30 30) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4475 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5281,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2611,Z5854,Z2611,Z2611⟩,⟨Z3386,(R (R Z7387 u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R (R Z7473 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z916,Z4550,Z916,Z916⟩,⟨Z1802,Z5306,Z1802,Z1802⟩,⟨Z2675,Z5970,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R Z7754 u30 30),(R u1 Z186 1)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z1966,(R (R Z5545 u42 42) u106 106),Z1966,Z1966⟩,⟨(R u117 Z2782 117),Z6422,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3985 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4871 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2099 57),Z5717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2938 121),Z6781,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4275 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1471 u30 30),Z5169,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5792,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7087,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7551 u64 64) u128 128),Z35⟩,⟨(R u4 Z976 4),(R (R Z4576 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R (R Z5378 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,Z6074,Z2706,Z2706⟩⟩,⟨⟨Z248,Z3780,(R (R Z7822 u64 64) u128 128),Z248⟩,⟨Z1134,(R (R (R Z4774 u42 42) u78 78) u106 106),Z1134,Z1134⟩,⟨Z2009,Z5568,Z2009,Z2009⟩,⟨(R u53 Z2821 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4134,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1319,(R Z4891 u78 78),Z1319,Z1319⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨(R u121 Z2974 121),(R Z6846 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4373,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1539 96),Z5206,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5813,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u47 Z3231 47),(R Z7137 u95 95),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z7641,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z4598,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z5396,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6206,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3828,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1176 u95 95),(R Z4820 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2038,(R (R Z5669 u42 42) u106 106),Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z6638 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4173,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1377 91),Z5086,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2273,(R (R Z5760 u42 42) u106 106),Z2273,Z2273⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4402,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5269 u42 42) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2560,Z5835,Z2560,Z2560⟩,⟨Z3352,(R (R Z7277 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4665,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z5416,Z1928,Z1928⟩,⟨(R u117 Z2750 117),Z6318,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,(R Z4855 u78 78),Z1212,Z1212⟩,⟨Z2066,Z5693,Z2066,Z2066⟩,⟨(R u57 Z2918 57),(R Z6722 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5147,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2328,(R (R Z5776 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3094,(R Z7018 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z879,Z4490,Z879,Z879⟩,⟨Z1744,Z5285,Z1744,Z1744⟩,⟨Z2637,Z5859,Z2637,Z2637⟩,⟨Z3415,(R Z7401 u30 30),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R (R Z7488 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4557 u42 42) u106 106),Z940,Z940⟩,⟨Z1813,Z5312,Z1813,Z1813⟩,⟨Z2684,(R Z5993 u95 95),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1118,Z4730,Z1118,Z1118⟩,⟨Z1972,(R (R Z5549 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u117 Z2786 117),Z6470,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4009 u42 42) u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4876 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z5721,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z6796 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4285,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1481,Z5176,Z1481,Z1481⟩,⟨(R u47 Z2406 47),Z5796,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,(R (R Z7566 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4580 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5382,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2713,(R (R Z6098 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z254,Z3786,(R (R Z7836 u64 64) u128 128),Z254⟩,⟨Z1146,(R (R (R Z4789 u42 42) u78 78) u106 106),Z1146,Z1146⟩,⟨Z2022,Z5585,Z2022,Z2022⟩,⟨(R u117 Z2835 117),(R Z6550 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4145,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1328,(R Z4895 u78 78),Z1328,Z1328⟩,⟨Z2235,Z5744,Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z4382 u42 42) u106 106),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1568,Z5228,Z1568,Z1568⟩,⟨Z2498,Z5817,Z2498,Z2498⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z7157 u64 64) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3593,(R Z7653 u95 95),(R u4 Z148 4)⟩,⟨Z1023,Z4606,Z1023,Z1023⟩,⟨(R u53 Z1888 53),Z5402,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3832,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1180 u95 95),(R (R (R Z4839 u42 42) u78 78) u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2047,Z5677,Z2047,Z2047⟩,⟨Z2895,(R (R Z6672 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z546,Z4185,Z546,Z546⟩,⟨(R (R u91 Z1389 91) u95 95),Z5106,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2278,(R (R Z5764 u42 42) u106 106),Z2278,Z2278⟩,⟨(R u121 Z3039 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4413,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1692 65),(R (R Z5273 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,Z5839,Z2583,Z2583⟩,⟨Z3359,(R (R Z7292 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1088,Z4682,Z1088,Z1088⟩,⟨(R Z1946 u46 46),Z5524,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6334 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2071,Z5700,Z2071,Z2071⟩,⟨(R u57 Z2926 57),Z6734,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4246,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5151 u42 42) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2345 u111 111),(R (R Z5780 u42 42) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3101 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z890,Z4510,Z890,Z890⟩,⟨(R Z1762 u106 106),Z5290,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z5864,Z2649,Z2649⟩,⟨Z3424,(R Z7430 u46 46),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7510,(R u65 Z27 65)⟩,⟨(R u91 Z952 91),(R (R Z4563 u42 42) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R (R Z5353 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2696,Z6010,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z218 65)⟩,⟨Z1124,(R (R (R Z4758 u42 42) u78 78) u106 106),Z1124,Z1124⟩,⟨Z1976,Z5553,Z1976,Z1976⟩,⟨(R u53 Z2807 53),Z6486,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4023 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z4880 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2190 47),Z5725,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z2946,(R (R Z6817 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z653,Z4297,Z653,Z653⟩,⟨Z1498,Z5189,Z1498,Z1498⟩,⟨(R u47 Z2413 47),Z5800,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3203,Z7123,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3560,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4585 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z5387,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2717,Z6122,Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R (R Z7848 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1155,(R Z4797 u78 78),Z1155,Z1155⟩,⟨(R Z2027 u111 111),Z5655,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2845 117),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4152 u42 42) u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1335,Z5061,Z1335,Z1335⟩,⟨Z2239,Z5752,Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4386,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u96 Z1644 96),Z5249,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z5824,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3321,(R (R Z7172 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3606,Z7662,(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),Z4613,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z5406,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6274,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3841,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1186,(R Z4845 u78 78),Z1186,Z1186⟩,⟨Z2057,Z5682,Z2057,Z2057⟩,⟨(R Z2907 u128 128),(R (R Z6686 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4198,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5128 u42 42) u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2290 u106 106),(R (R Z5768 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,Z6976,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z819 1),Z4420,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,Z5277,Z1706,Z1706⟩,⟨Z2607,Z5846,Z2607,Z2607⟩,⟨Z3380,Z7351,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3675,(R (R Z7726 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1101 u30 30),Z4692,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1952,Z5533,Z1952,Z1952⟩,⟨(R u53 Z2758 53),Z6354,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,(R (R Z5709 u42 42) u106 106),Z2077,Z2077⟩,⟨(R u121 Z2930 121),Z6742,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),(R (R Z5156 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2377,(R (R Z5784 u42 42) u106 106),Z2377,Z2377⟩,⟨Z3105,(R (R Z7052 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z899,Z4522,Z899,Z899⟩,⟨Z1773,Z5294,Z1773,Z1773⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3430,Z7442,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R (R Z7457 u46 46) u95 95),(R u1 Z12 1)⟩,⟨Z913,Z4545,Z913,Z913⟩,⟨Z1792,Z5303,Z1792,Z1792⟩,⟨Z2671,Z5958,Z2671,Z2671⟩⟩,⟨⟨Z175,Z3692,(R (R (R (R Z7740 u30 30) u64 64) u95 95) u128 128),Z175⟩,⟨Z1108,Z4717,Z1108,Z1108⟩,⟨Z1963,(R (R Z5542 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2763 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z4868 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2082,(R (R Z5714 u42 42) u106 106),Z2082,Z2082⟩,⟨(R u121 Z2935 121),(R Z6769 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4270,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1459,Z5163,Z1459,Z1459⟩,⟨(R (R Z2397 u78 78) u106 106),Z5789,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7072 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z966,(R (R Z4570 u42 42) u106 106),Z966,Z966⟩,⟨(R u4 Z1828 4),(R (R Z5373 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,(R (R Z6028 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z238,Z3775,(R (R Z7811 u64 64) u128 128),Z238⟩,⟨Z1129,(R Z4765 u78 78),Z1129,Z1129⟩,⟨(R u47 Z1986 47),Z5559,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2818 53),(R Z6494 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z452,Z4125,Z452,Z452⟩,⟨(R Z1311 u30 30),(R Z4888 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u47 Z2200 47),Z5731,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z2953 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4309,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1531,Z5199,Z1531,Z1531⟩,⟨(R u47 Z2461 47),Z5809,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3208 u128 128),(R (R Z7133 u30 30) u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4593,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5393,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3823,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1165,(R Z4817 u78 78),Z1165,Z1165⟩,⟨Z2033,(R (R Z5666 u42 42) u106 106),Z2033,Z2033⟩,⟨Z2859,(R (R Z6628 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4165,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1340,Z5080,Z1340,Z1340⟩,⟨Z2252,(R (R Z5757 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u121 Z3026 121),(R Z6892 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4394,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5266,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,(R Z7674 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z4642,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),Z5412,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6302,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z4852 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2062,Z5687,Z2062,Z2062⟩,⟨(R u57 Z2914 57),Z6716,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4215 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),Z5136,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2295,(R (R Z5773 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3086,(R (R Z7005 u46 46) u95 95),Z3086,Z3086⟩⟩,⟨⟨Z859,Z4482,Z859,Z859⟩,⟨Z1735,Z5282,Z1735,Z1735⟩,⟨Z2623,Z5855,Z2623,Z2623⟩,⟨Z3390,(R (R Z7391 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R Z7478 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z917,Z4551,Z917,Z917⟩,⟨Z1803,Z5309,Z1803,Z1803⟩,⟨Z2677,Z5974,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R (R Z7755 u30 30) u46 46),(R u65 Z202 65)⟩,⟨Z1115,Z4722,Z1115,Z1115⟩,⟨Z1968,(R (R Z5546 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2783 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3986 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R Z4872 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z6783 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4276 u42 42) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1472 u30 30),Z5170,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2402 47),Z5793,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3158,(R Z7091 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3533,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4577 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R (R Z5379 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,Z6078,Z2707,Z2707⟩⟩,⟨⟨Z249,Z3782,(R (R Z7826 u64 64) u128 128),Z249⟩,⟨Z1135,(R Z4775 u78 78),Z1135,Z1135⟩,⟨Z2010,Z5570,Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R Z6542 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u42 42),Z4141,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1325,(R Z4892 u78 78),Z1325,Z1325⟩,⟨Z2224,Z5737,Z2224,Z2224⟩,⟨(R u121 Z2976 121),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4374,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1541 96),Z5207,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2491,Z5814,Z2491,Z2491⟩,⟨(R Z3233 u64 64),(R (R Z7141 u46 46) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3586,(R (R Z7642 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z4600,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1877 53),Z5397,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2732 53),Z6214,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3829,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1177 u95 95),(R Z4822 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2042,(R (R Z5670 u42 42) u106 106),Z2042,Z2042⟩,⟨Z2882,(R (R Z6650 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z532 79),Z4178,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1381 91),Z5087,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2274,(R (R Z5761 u42 42) u106 106),Z2274,Z2274⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4405,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1659,(R (R Z5270 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2576,Z5836,Z2576,Z2576⟩,⟨Z3353,(R (R Z7282 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,(R (R Z7687 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1070,Z4674,Z1070,Z1070⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6322,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R Z4856 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2067,Z5694,Z2067,Z2067⟩,⟨(R u57 Z2920 57),(R Z6727 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4226,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1424 91),(R (R Z5148 u42 42) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,(R (R Z5777 u42 42) u106 106),Z2330,Z2330⟩,⟨Z3098,(R (R Z7021 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z882,Z4497,Z882,Z882⟩,⟨Z1750,Z5287,Z1750,Z1750⟩,⟨Z2639,Z5860,Z2639,Z2639⟩,⟨Z3417,(R (R Z7410 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R (R Z7500 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),(R (R Z4558 u42 42) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1814,(R (R Z5330 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2693,(R Z5994 u95 95),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R (R Z7764 u30 30) u46 46),(R u65 Z212 65)⟩,⟨Z1119,Z4732,Z1119,Z1119⟩,⟨Z1973,(R (R Z5550 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2787 117),Z6474,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4010 u42 42) u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4877 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z5722,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z6802 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,Z4289,Z644,Z644⟩,⟨(R Z1495 u95 95),Z5177,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 Z2407 47),Z5797,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7112,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4581 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z5383,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2714,(R (R Z6100 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z264,Z3787,(R (R (R Z7839 u46 46) u64 64) u128 128),Z264⟩,⟨Z1151,(R Z4792 u78 78),Z1151,Z1151⟩,⟨(R Z2024 u111 111),Z5586,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2836 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4146,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,(R Z4898 u78 78),Z1329,Z1329⟩,⟨(R Z2236 u111 111),Z5745,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2998 u106 106),(R Z6859 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4383 u42 42) u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5234,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5819,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z7162 u64 64) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3594,(R (R Z7656 u46 46) u95 95),(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),Z4609,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z5403,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6234,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3833,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1181 u95 95),(R Z4840 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2052,Z5678,Z2052,Z2052⟩,⟨Z2901,(R Z6674 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),Z4186,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5108,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2285,(R (R Z5765 u42 42) u106 106),Z2285,Z2285⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4414,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1694 65),(R (R Z5274 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z5842,Z2585,Z2585⟩,⟨Z3373,(R Z7297 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3671,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 Z167 68)⟩,⟨(R Z1097 u30 30),Z4685,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1948 u46 46),Z5525,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2755 53),Z6342,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2072,Z5706,Z2072,Z2072⟩,⟨(R u57 Z2927 57),(R Z6738 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4249,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),(R (R Z5153 u42 42) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2346,(R (R Z5781 u42 42) u106 106),Z2346,Z2346⟩,⟨Z3102,(R (R Z7036 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z891,(R (R Z4513 u42 42) u106 106),Z891,Z891⟩,⟨(R Z1763 u106 106),Z5291,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z5865,Z2658,Z2658⟩,⟨Z3425,(R (R Z7433 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7511 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R (R Z4564 u42 42) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z5354,Z1818,Z1818⟩,⟨Z2697,(R Z6014 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z219 65)⟩,⟨Z1125,(R Z4759 u78 78),Z1125,Z1125⟩,⟨Z1977,Z5555,Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4025 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z4882 u78 78),Z1288,Z1288⟩,⟨Z2191,Z5726,Z2191,Z2191⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,Z4298,Z654,Z654⟩,⟨(R Z1499 u95 95),Z5190,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2415 47),Z5801,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3204,(R Z7124 u46 46),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,Z7586,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4586 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z5388,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2718,(R Z6130 u30 30),Z2718,Z2718⟩⟩,⟨⟨Z277,Z3805,(R (R (R Z7851 u46 46) u64 64) u128 128),Z277⟩,⟨Z1156,(R Z4798 u78 78),Z1156,Z1156⟩,⟨(R Z2028 u111 111),Z5662,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2846 117),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4153,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1336,Z5062,Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R (R Z5753 u42 42) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4387,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u96 Z1646 96),(R (R Z5258 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5825,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3323,Z7191,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3610,Z7665,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z4615,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z5408,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R Z6278 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1189,(R Z4847 u78 78),Z1189,Z1189⟩,⟨Z2058,Z5683,Z2058,Z2058⟩,⟨Z2908,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),Z4206,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨(R Z2291 u106 106),(R (R Z5769 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3073 u64 64),(R Z6978 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨Z2608,Z5848,Z2608,Z2608⟩,⟨Z3382,(R (R Z7352 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3677,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1102 u30 30),Z4698,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1954,Z5534,Z1954,Z1954⟩,⟨(R u53 Z2759 53),(R Z6362 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,(R (R Z5710 u42 42) u106 106),Z2078,Z2078⟩,⟨(R u121 Z2931 121),(R Z6744 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,Z4257,Z595,Z595⟩,⟨(R u96 Z1433 96),Z5157,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2382,(R (R Z5785 u42 42) u106 106),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7058 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z903,Z4526,Z903,Z903⟩,⟨Z1782,Z5296,Z1782,Z1782⟩,⟨Z2665,Z5869,Z2665,Z2665⟩,⟨Z3441,(R (R Z7443 u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨Z914,Z4546,Z914,Z914⟩,⟨Z1796,Z5304,Z1796,Z1796⟩,⟨Z2672,Z5962,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1110,Z4718,Z1110,Z1110⟩,⟨Z1964,(R (R Z5543 u42 42) u106 106),Z1964,Z1964⟩,⟨(R u117 Z2780 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3934 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z4869 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R (R Z5715 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z6775 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4273 u42 42) u106 106),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R Z1469 u30 30),Z5164,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2398 u78 78),Z5790,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3528,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4573 u42 42) u106 106),Z970,Z970⟩,⟨(R u4 Z1831 4),(R (R Z5374 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6042,Z2704,Z2704⟩⟩,⟨⟨Z242,Z3776,(R (R (R Z7814 u46 46) u64 64) u128 128),Z242⟩,⟨Z1130,(R Z4766 u78 78),Z1130,Z1130⟩,⟨(R u47 Z1995 47),Z5565,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2819 53),Z6514,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,Z4126,Z461,Z461⟩,⟨(R Z1313 u30 30),(R Z4889 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u47 Z2207 47),Z5733,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2955 57),(R Z6843 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4310,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1535,Z5201,Z1535,Z1535⟩,⟨(R u47 Z2463 47),Z5810,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3209,(R Z7135 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4595,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z5394,Z1865,Z1865⟩,⟨(R u53 Z2728 53),Z6174,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3826,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1167,(R Z4818 u78 78),Z1167,Z1167⟩,⟨Z2035,(R (R Z5667 u42 42) u106 106),Z2035,Z2035⟩,⟨Z2878,Z6630,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z526 79),Z4166,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u91 Z1370 91),Z5081,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2264 u42 42),(R (R Z5758 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3027 121),(R Z6897 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4397,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5267,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5833,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3641,(R (R Z7677 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6306,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R Z4853 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2064,Z5688,Z2064,Z2064⟩,⟨(R u57 Z2916 57),Z6718,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4217,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5137,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2308 47),(R (R Z5774 u42 42) u106 106),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3088,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z864,Z4486,Z864,Z864⟩,⟨(R Z1738 u42 42),Z5283,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩,⟨Z3412,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R (R Z7482 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z924,(R (R Z4553 u42 42) u106 106),Z924,Z924⟩,⟨Z1805,Z5310,Z1805,Z1805⟩,⟨Z2679,Z5978,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1116,Z4726,Z1116,Z1116⟩,⟨Z1970,(R (R Z5547 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2784 117),Z6450,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z4873 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6787,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4280,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1473,Z5171,Z1473,Z1473⟩,⟨(R u47 Z2403 47),Z5794,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3534,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4578 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R (R Z5380 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,(R Z6086 u46 46),Z2709,Z2709⟩⟩,⟨⟨Z250,Z3783,(R (R (R Z7829 u46 46) u64 64) u128 128),Z250⟩,⟨Z1137,(R Z4777 u78 78),Z1137,Z1137⟩,⟨Z2013,Z5571,Z2013,Z2013⟩,⟨(R u117 Z2833 117),(R Z6546 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4142,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R Z4893 u78 78),Z1326,Z1326⟩,⟨Z2225,Z5740,Z2225,Z2225⟩,⟨(R u121 Z2977 121),(R Z6851 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4377,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1544,(R (R Z5225 u42 42) u106 106),Z1544,Z1544⟩,⟨Z2493,Z5815,Z2493,Z2493⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R Z7650 u30 30),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z4604,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5399,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z6218 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1178,(R Z4823 u78 78),Z1178,Z1178⟩,⟨Z2044,(R (R Z5671 u42 42) u106 106),Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R (R Z6652 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4181,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),Z5103,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2275,(R (R Z5762 u42 42) u106 106),Z2275,Z2275⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4406,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u1 Z1663 1),(R (R Z5271 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z5837,Z2581,Z2581⟩,⟨Z3355,(R (R Z7286 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R Z7691 u30 30),(R u68 Z164 68)⟩,⟨Z1076,Z4676,Z1076,Z1076⟩,⟨Z1937,(R (R Z5522 u42 42) u106 106),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6326,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),(R Z4857 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2068,Z5695,Z2068,Z2068⟩,⟨(R u57 Z2921 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4230,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5149 u42 42) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2342 u111 111),(R (R Z5778 u42 42) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3099 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z885,Z4505,Z885,Z885⟩,⟨(R Z1760 u106 106),Z5288,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z5861,Z2645,Z2645⟩,⟨Z3420,(R (R Z7422 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,Z7501,(R u65 Z24 65)⟩,⟨(R u91 Z945 91),(R (R Z4561 u42 42) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1815,Z5331,Z1815,Z1815⟩,⟨Z2694,Z6002,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1122,(R Z4754 u78 78),Z1122,Z1122⟩,⟨Z1974,Z5551,Z1974,Z1974⟩,⟨(R u117 Z2788 117),(R Z6478 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4011 u42 42) u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4878 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z5723,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,Z4290,Z645,Z645⟩,⟨(R Z1496 u95 95),Z5184,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 Z2409 47),Z5798,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7114 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R Z7574 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4582 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5385,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z6106,Z2715,Z2715⟩⟩,⟨⟨Z270,Z3789,(R (R Z7842 u64 64) u128 128),Z270⟩,⟨Z1152,(R Z4793 u78 78),Z1152,Z1152⟩,⟨(R Z2025 u111 111),(R (R Z5653 u42 42) u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2843 117),(R Z6562 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4149 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,(R Z4899 u78 78),Z1331,Z1331⟩,⟨(R Z2237 u111 111),Z5746,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,(R (R Z6862 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R (R Z4384 u42 42) u106 106),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5247,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R Z2502 u111 111),Z5821,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨(R (R Z3263 u95 95) u111 111),(R (R Z7166 u64 64) u128 128),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3595,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),Z4611,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z5404,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6246,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z330,Z3837,Z330,Z330⟩,⟨Z1182,(R Z4841 u78 78),Z1182,Z1182⟩,⟨Z2055,Z5679,Z2055,Z2055⟩,⟨Z2904,Z6682,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),Z4190,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),Z5114,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2287,(R (R Z5766 u42 42) u106 106),Z2287,Z2287⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6967 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4417,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5275 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z5843,Z2601,Z2601⟩,⟨Z3375,(R (R Z7306 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3672,(R (R Z7717 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1098 u30 30),Z4689,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1949 u46 46),Z5531,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2073,Z5707,Z2073,Z2073⟩,⟨(R u57 Z2928 57),(R Z6739 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4250,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),(R (R Z5154 u42 42) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2347 u111 111),(R (R Z5782 u42 42) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3103 u128 128),Z7038,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z895,(R (R Z4514 u42 42) u106 106),Z895,Z895⟩,⟨(R Z1764 u106 106),Z5292,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,Z5866,Z2660,Z2660⟩,⟨Z3427,(R Z7434 u30 30),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7520,(R u65 Z29 65)⟩,⟨Z956,(R (R Z4565 u42 42) u106 106),Z956,Z956⟩,⟨(R u4 Z1822 4),Z5362,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,Z6022,Z2699,Z2699⟩⟩,⟨⟨Z225,Z3759,(R (R (R Z7796 u64 64) u95 95) u128 128),Z225⟩,⟨Z1126,(R Z4760 u78 78),Z1126,Z1126⟩,⟨(R u47 Z1979 47),Z5556,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2809 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4026 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1290,(R Z4883 u78 78),Z1290,Z1290⟩,⟨(R u47 Z2194 47),Z5728,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2948 57),(R Z6825 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z657,Z4302,Z657,Z657⟩,⟨(R u96 Z1527 96),Z5191,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2418 47),Z5806,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3205 u128 128),Z7126,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,(R (R Z7587 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4587 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z5389,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6150,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3806,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,(R Z4814 u78 78),Z1158,Z1158⟩,⟨(R Z2029 u111 111),(R (R Z5663 u42 42) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2847 117),(R Z6594 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4154,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1337,(R (R Z5063 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R (R Z5754 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,Z4388,Z758,Z758⟩,⟨(R u96 Z1649 96),Z5259,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5827,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3325,(R (R Z7201 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R (R Z7666 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z4616,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z5409,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3858,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1192,(R (R (R Z4849 u42 42) u78 78) u106 106),Z1192,Z1192⟩,⟨Z2059,Z5684,Z2059,Z2059⟩,⟨(R Z2909 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4210,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,Z5130,Z1409,Z1409⟩,⟨(R Z2292 u106 106),(R (R Z5770 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4473 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5279,Z1718,Z1718⟩,⟨Z2609,Z5849,Z2609,Z2609⟩,⟨Z3384,(R (R Z7358 u30 30) u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3689,(R (R Z7732 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1103,Z4702,Z1103,Z1103⟩,⟨Z1955,Z5535,Z1955,Z1955⟩,⟨(R u53 Z2760 53),Z6370,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,(R (R (R Z4865 u42 42) u78 78) u106 106),Z1231,Z1231⟩,⟨Z2079,(R (R Z5711 u42 42) u106 106),Z2079,Z2079⟩,⟨(R u121 Z2932 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨(R u96 Z1438 96),Z5158,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2388,(R (R Z5786 u42 42) u106 106),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z905,Z4529,Z905,Z905⟩,⟨Z1787,Z5297,Z1787,Z1787⟩,⟨Z2666,Z5871,Z2666,Z2666⟩,⟨Z3443,(R Z7448 u30 30),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33420 ok33420)
