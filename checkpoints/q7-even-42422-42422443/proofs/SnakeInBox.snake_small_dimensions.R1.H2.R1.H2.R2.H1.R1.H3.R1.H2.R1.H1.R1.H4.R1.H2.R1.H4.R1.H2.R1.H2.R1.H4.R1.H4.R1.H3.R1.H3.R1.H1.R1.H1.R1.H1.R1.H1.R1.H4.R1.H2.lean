import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 7674521155976508391444) (lf 90117)) (node (lf 12013838499) (lf 1135030260460388448) (lf 8117423179721670639676) (lf 12013838499)) (node (lf 34638307647519) (lf 12080283700) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709555343520) (lf 15234875406) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1646745) (lf 3391821) (lf 6125039690877872898070) (lf 1646745)) (node (lf 3959775243) (lf 1008919572671741980) (lf 118761215164496) (lf 3959775243)) (node (lf 13490512069) (lf 1135030259721961526) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1022431476971077688) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3391859) (lf 6936768493214165762080) (lf 14027071633)) (node (lf 131404458745999) (lf 138549069316126) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192777) (lf 131955757547606) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 6493974566855176880140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302675) (lf 1026919680013271092) (lf 7010591501604692099110) (lf 1302675)) (node (lf 9002839869819446395028) (lf 1144008871808499756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1008923970718318676) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306680024) (lf 7674512145478718750734) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1204359) (lf 3195173) (lf 87970862596116) (lf 1204359)) (node (lf 125906229436579) (lf 1144001175226662940) (lf 8117540273311982485564) (lf 125906229436579)) (node (lf 13624713411) (lf 8265105214304626065460) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1022425977131155478) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42333143932939) (lf 3391829) (lf 7305658333195195957270) (lf 42333143932939)) (node (lf 33538124849165) (lf 1144037459110920220) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695947) (lf 963872580610654266) (lf 1695947) (lf 1695947)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 46732801187861) (lf 3359103) (lf 7674701306558673305632) (lf 46732801187861)) (node (lf 132503030849709) (lf 963857187447930910) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 139654083887216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 6936723446222775697420) (lf 811091) (lf 811091))) (node (node (lf 51131384569869) (lf 13825515598) (lf 118758396592166) (lf 51131384569869)) (node (lf 12416622761) (lf 1144009971319881774) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 6789122473134578204686) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1220741) (lf 3244337) (lf 7674674278363839266836) (lf 1220741)) (node (lf 127005338443943) (lf 5100716060) (lf 114361960628286) (lf 127005338443943)) (node (lf 1630279) (lf 15301640246) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 124805307940896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 7674692293861860409366) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 7600842271570151194654) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 8855446063959214129210) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 5460875833932270125068) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 5637373959) (lf 114359947362336) (lf 84023517546408279848181766)) (node (lf 3959840787) (lf 6862972516317008347180) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 1026943867054456908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 7674692288364302270476) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844549646) (lf 15435874309) (lf 7674728336952530599984) (lf 10551960982613844549646)) (node (lf 12819325107) (lf 1135002771931103278) (lf 12819325107) (lf 12819325107)) (node (lf 69825498701903) (lf 9372026976508780085344) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114710206) (lf 828740403070435342) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 598041) (lf 3391803) (lf 7674728321559367811092) (lf 598041)) (node (lf 7046832169) (lf 15033171996) (lf 990899676470018116) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 1144027563506122806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 1022425978204897318) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 3457383) (lf 114359276273686) (lf 3288473615)) (node (lf 34637770711055) (lf 1008893184392478750) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 123159127523406) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7305577262904345001996) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 7969840206738331500580) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 123156845821996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 8486466157483194499150) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 108861046964236) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625473221738958618640) (lf 117656804573268) (lf 846777891324133432) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 8412724199592309817390) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800657) (lf 1022425976460066828) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 891790797853736974) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 82473304375316) (lf 548871)) (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 7674728343549600366652) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 126455917625396) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1022413882368851988) (lf 843875) (lf 843875))) (node (node (lf 2885787659) (lf 3539277) (lf 7305631311597431685142) (lf 2885787659)) (node (lf 11611234443) (lf 123151745450012) (lf 127557308317776) (lf 11611234443)) (node (lf 14027399365) (lf 1144052852273938486) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 103360737558588) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3539315) (lf 7305739403486046912544) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 963857187447865374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 126458870415456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587504) (lf 7305631306099873546252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1532051) (lf 102263507337270) (lf 7010609516003201613862) (lf 1532051)) (node (lf 34638441930775) (lf 9298167914032467279916) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210304249880) (lf 1026943867054456916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135255501242552) (lf 6124994650483552600078) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7231862348601457147924) (lf 1335435)) (node (lf 8412490009117514285188) (lf 11543085084) (lf 120958896275516) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 9298167918430513791028) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 124804636852246) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 7231916392896497319958) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 1080990361923141660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 8265069188806141919290) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 810731505810817156) (lf 3473791) (lf 8560145022098342395936) (lf 810731505810817156)) (node (lf 132503030833297) (lf 8265105202209998159902) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 1080977167783411788) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 7010555458514021908492) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 688135) (lf 8560118009296671146032) (lf 1302559)) (node (lf 34638710399019) (lf 11677564974) (lf 34638710399019) (lf 34638710399019)) (node (lf 68725987057741) (lf 8855464093750886432854) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104597278908) (lf 7969714093854136991758) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 188423) (lf 3424565) (lf 7674692292762348781588) (lf 188423)) (node (lf 1035920284480454790) (lf 126450682740764) (lf 990896377935134782) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 17046683702) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3440993) (lf 103364159832086) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 8412499010814847860766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 9372026955618059157562) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 6789041407241773760524) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 10603446277) (lf 120957017227296) (lf 118208171532435)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1144037459110920268) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 103363488743436) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282391) (lf 16912449541) (lf 891809489551409200) (lf 105014166282391)) (node (lf 1548349) (lf 8412643134799017001006) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 9372081021903331885156) (lf 52232641437727) (lf 52232641437727)) (node (lf 3449251) (lf 846754801579950094) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 3522875) (lf 891794096388620308) (lf 1187975)) (node (lf 12416524455) (lf 16912449564) (lf 127556503011396) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 131948912214070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 15235072038) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 3359083) (lf 120956346138646) (lf 5435957261)) (node (lf 105015240155307) (lf 837756397747126302) (lf 105015240155307) (lf 105015240155307)) (node (lf 936862535504150670) (lf 138552290541646) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040714415) (lf 81373255860236) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 963865986829303854) (lf 7674728330355460833316) (lf 10268893333)) (node (lf 103915996995749) (lf 138550008840236) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 8412724217184495861838) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 972854491634925580) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954585) (lf 131950455947348) (lf 7674701319752812838968) (lf 123705863954585)) (node (lf 1135011022429913260) (lf 9298185929530488422446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738600517712) (lf 124803965763596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 972855591146553358) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 6936696429023057936404) (lf 286739)) (node (lf 55528894341157) (lf 927828389891653660) (lf 107764756545596) (lf 55528894341157)) (node (lf 105015844126878) (lf 927840484519936052) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 1022431474555158548) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3457359) (lf 720658410059857942) (lf 11476770955)) (node (lf 12550758563) (lf 138546787287068) (lf 14764720220) (lf 12550758563)) (node (lf 15638077641) (lf 117660227125306) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 12617474108) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3219847) (lf 101165807632416) (lf 12013707411)) (node (lf 62125695688749) (lf 927828390294700062) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 126459138850916) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085497268139327664) (lf 87970325725196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 33537319477269) (lf 12482723845) (lf 7969849215037097885734) (lf 33537319477269)) (node (lf 93696104730989123407855654) (lf 98967723868206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 1144037459110920276) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 7305586271203111387150) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3440941) (lf 7010510426915794632724) (lf 1597603)) (node (lf 1368103) (lf 1144009971319816220) (lf 8117450202418946539582) (lf 1368103)) (node (lf 55531042086981) (lf 9372080995515052818484) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1022413883174158368) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 79174300680324) (lf 3178841) (lf 6936804516513626652694) (lf 79174300680324)) (node (lf 103915460059301) (lf 1144052852273938460) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 963872580610719802) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1022438076188426328) (lf 7315497005) (lf 7315497005))) (node (node (lf 98966248267908) (lf 1105925) (lf 882793494203629600) (lf 98966248267908)) (node (lf 1080961229026328720) (lf 8855446048566051340318) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 123151745450060) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))) (node (node (lf 34636831121423) (lf 15033171973) (lf 103365904662576) (lf 34636831121423)) (node (lf 11585104751533025091626) (lf 123156980039726) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 51132995575837) (lf 9372026971011221946454) (lf 51132995575837) (lf 51132995575837)) (node (lf 14093884496544902529118) (lf 7674593210272011567118) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3473719) (lf 103364025614356) (lf 1237127)) (node (lf 2751782949) (lf 102259682131996) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 113812943986883) (lf 131948912148534) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454243881) (lf 1022431475628900388) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 6420178585566483398790) (lf 3375461) (lf 855766398881218582) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 810734799445983262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 15033172044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 78074720927756) (lf 8523735119) (lf 8523735119))) (node (node (lf 963857191877664902) (lf 927828393717252126) (lf 7010510435711887654948) (lf 963857191877664902)) (node (lf 1482805) (lf 963864884029079596) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 1135033558256894028) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007221) (lf 8117423153333391573004) (lf 2007221) (lf 2007221))) (node (node (lf 12819095695) (lf 17046741118) (lf 936845485825196080) (lf 12819095695)) (node (lf 33539064438813) (lf 963865983540953134) (lf 33539064438813) (lf 33539064438813)) (node (lf 12913288357932668928030) (lf 1022399588180606988) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3383707) (lf 855762000834707470) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3227973) (lf 114359142055956) (lf 1187973)) (node (lf 15637749925) (lf 117653516156956) (lf 114362497499206) (lf 15637749925)) (node (lf 5973286983) (lf 1026938369496236086) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 1022424879364341808) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3506539) (lf 7010501426313609642016) (lf 9731956877)) (node (lf 131403519221927) (lf 10603823134) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071970524325265550) (lf 15301640276) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 6936651388628737638412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 1144009971924451374) (lf 118758262374436) (lf 10805780629)) (node (lf 103916265447573) (lf 1008900880974053420) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 9371954909019137376334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 9396011020) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108132504) (lf 1144031962157006934) (lf 8560145035292481929272) (lf 123156108132504)) (node (lf 138551150149804) (lf 9372026949020989390894) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890961617) (lf 1022405085873045518) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 9530228750) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7674566191972782178324) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 1026907583170199580) (lf 108864268189756) (lf 88255274414894044227608580)) (node (lf 139650795946142) (lf 963869282075836468) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280612) (lf 1022407285433204758) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3244369) (lf 7010501420816051503126) (lf 13624270987)) (node (lf 26941055131661) (lf 1080981565829988380) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 131953878499386) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 15235268670) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 3441021) (lf 846764697184600096) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 8486430102297896402974) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898670280) (lf 131956831289446) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958515) (lf 7969732107153134878732) (lf 958515) (lf 958515))) (node (node (lf 51131384602653) (lf 1026922978548154426) (lf 891803991993270310) (lf 51131384602653)) (node (lf 11511025036863824265240) (lf 1008901980485500974) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810643) (lf 1144040757645852756) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 82472901722126) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 172037) (lf 3457327) (lf 7674638249566820237332) (lf 172037)) (node (lf 88858040197222780681601030) (lf 98961147199516) (lf 891817186132803646) (lf 88858040197222780681601030)) (node (lf 109964384813188) (lf 13825065014) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 1022425977802244128) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 25840603750411) (lf 3293529) (lf 828744801116946454) (lf 25840603750411)) (node (lf 97318390243469) (lf 6641611579735509680158) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 8412679170193105797178) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 120952923603036) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447049751) (lf 1089564) (lf 8117459193125526880288) (lf 47832447049751)) (node (lf 3691421747) (lf 9298239963929923944478) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 1008923970718318668) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 7674674273965792755724) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 15301640197) (lf 7969849220534656024624) (lf 52228882882575)) (node (lf 12819341499) (lf 139649654702126) (lf 12819341499) (lf 12819341499)) (node (lf 16913268957) (lf 9298185957018279116896) (lf 16913268957) (lf 16913268957)) (node (lf 115457101795695841518534718) (lf 792711606051405838) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598023) (lf 3227961) (lf 8117423157731438084116) (lf 598023)) (node (lf 3288670245) (lf 622620) (lf 936856480941473860) (lf 3288670245)) (node (lf 118211393151171) (lf 963883575726948406) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282160193960214593576) (lf 1022418281623388198) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842271574514024582) (lf 3506533) (lf 107762206408726) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 10603642910) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 16912449612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 6493920523659648335884) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 11543085061) (lf 96768029491236) (lf 3825410071)) (node (lf 31339638464533) (lf 11543347244) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1026933971449708622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8117450174931155845132) (lf 2023543) (lf 2023543))) (node (node (lf 18144022470673) (lf 126452763508812) (lf 120958090969136) (lf 18144022470673)) (node (lf 68723570810925) (lf 1144009971320127534) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 1022413881831981068) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 882783598598979598) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3227975) (lf 120956211920916) (lf 1253521)) (node (lf 1400875) (lf 138546787221532) (lf 120959567364166) (lf 1400875)) (node (lf 7047028805) (lf 1144031961552699446) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 11811971120) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3441009) (lf 6789149504627947126816) (lf 10805715085)) (node (lf 105015105904807) (lf 123155906297886) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192783) (lf 17046683732) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 675616916227932172) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 98964972601396) (lf 7674638259462424887334) (lf 14563942553)) (node (lf 103915996881045) (lf 8265069181109560524844) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 8855473096552094679118) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 6124985643284297842702) (lf 16443580633) (lf 16443580633))) (node (node (lf 2617548835) (lf 1035951068523839584) (lf 12348801080) (lf 2617548835)) (node (lf 69823216705591) (lf 1135006070465806388) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709823844560) (lf 936826794463068174) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293461) (lf 6493929535256949604372) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 7969669061156398088212) (lf 548869)) (node (lf 11476983971) (lf 1144037459715145824) (lf 855787289602146364) (lf 11476983971)) (node (lf 69823216672815) (lf 117659824472116) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013430876934635680) (lf 1022405086275698708) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1646761) (lf 3440973) (lf 6789122477532624715798) (lf 1646761)) (node (lf 11745468587) (lf 1080977167783411740) (lf 990906273539784784) (lf 11745468587)) (node (lf 14027399367) (lf 1144037459110920246) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 15235219512) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3424627) (lf 7010555469509138186272) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 139648580960286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 138552827412566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 6789122472035066576908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660235) (lf 1026919677798285319) (lf 8117396146029278461990) (lf 12550660235)) (node (lf 9002857884217955877012) (lf 8265105209906579554348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1035945568885194836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 135256306679992) (lf 8117234003248553295886) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335431) (lf 3227941) (lf 6789140490831622602772) (lf 1335431)) (node (lf 99517413531813) (lf 810742494416699420) (lf 972880879913992252) (lf 99517413531813)) (node (lf 14161584323) (lf 9298122882434240004148) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 1022431474689376278) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 42333143965709) (lf 3424597) (lf 8117315072439892623382) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 1080989262411497500) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 1008908577555447866) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 7969849211738563002400) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 1080950779504394270) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898621072) (lf 139654889193596) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 7010510422517748121612) (lf 811059) (lf 811059))) (node (node (lf 10478164998020239958036) (lf 13825531982) (lf 990883183795601446) (lf 10478164998020239958036)) (node (lf 12416622745) (lf 102266258800686) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767885) (lf 9298167937122211463254) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104127525053) (lf 6936696425724523053070) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1351813) (lf 3309873) (lf 101165002326036) (lf 1351813)) (node (lf 127005338427555) (lf 5637586972) (lf 8117540274411494113342) (lf 127005338427555)) (node (lf 47834058006599) (lf 15435874358) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 1044959918857977888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590043142) (lf 3342687) (lf 7969840199041750106134) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 783713202218582046) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 9298167921729048674362) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047))) (node (node (lf 87421443301523) (lf 117656804573212) (lf 972865486751203360) (lf 87421443301523)) (node (lf 92484965266054652776169490) (lf 95669054717996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 1035951066443415628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 7969840193544191967244) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805829783) (lf 15436128358) (lf 8117450194722365145136) (lf 10805829783)) (node (lf 12819325099) (lf 1144009971320061998) (lf 12819325099) (lf 12819325099)) (node (lf 53332689936415) (lf 9372081019704308629600) (lf 53332689936415) (lf 53332689936415)) (node (lf 140204243271870) (lf 101164599672846) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 598057) (lf 3440955) (lf 882786897133862932) (lf 598057)) (node (lf 7046897705) (lf 15301640220) (lf 120959433146436) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 117653516222518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 936839988602601510) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957263) (lf 3539303) (lf 972859989193064470) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 1026907583170396190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 125358150811726) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 7674512144379207122956) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 11677319173) (lf 846766896207855652) (lf 3825475609)) (node (lf 103916265447603) (lf 125355869110316) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 8855401038958056620110) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 8117504218126684389388) (lf 7986798647) (lf 7986798647))) (node (node (lf 87046200935750735069642768) (lf 123154362794068) (lf 8560136028093227171896) (lf 87046200935750735069642768)) (node (lf 139100906021037) (lf 8855446057362144362542) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 936825694951440396) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 108861181181966) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 6051252713483388846100) (lf 155659)) (node (lf 1351717) (lf 1144040758250029158) (lf 7969876248729490063420) (lf 1351717)) (node (lf 140200551866543) (lf 131953475846196) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 1022418280415428628) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3359055) (lf 7674566193072293806102) (lf 5033271307)) (node (lf 11745452195) (lf 125351037141020) (lf 120960775323736) (lf 11745452195)) (node (lf 14564270277) (lf 12482871354) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 3422724115) (lf 3252619) (lf 7969822190140798730272) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 1035914782559535134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573321) (lf 131956428636256) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 7674566187574735667212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1532043) (lf 1089590) (lf 103365233573926) (lf 1532043)) (node (lf 31339772698647) (lf 9371954890327439704108) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1035951066443415636) (lf 123709622509769) (lf 123709622509769)) (node (lf 134155989614776) (lf 6789077437138304417806) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1597579) (lf 3227943) (lf 7674584206371291693076) (lf 1597579)) (node (lf 8412526037914533249156) (lf 94563100622876) (lf 12617236540) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 15234940950) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 8117360108436166410262) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1135033558256893980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 8412643141396086767674) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 990906273875329104) (lf 7315693613) (lf 7315693613))) (node (node (lf 83572884127876) (lf 3506559) (lf 104464342564896) (lf 83572884127876)) (node (lf 797232803100295312) (lf 8855401012569777553438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933395) (lf 1135020364117164108) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 7231916387398939181068) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 1106004) (lf 101166881374256) (lf 18144022421519)) (node (lf 34638576115755) (lf 113261375242286) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332555702301) (lf 8855473100950141190230) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104060407996) (lf 8117288046444081840142) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 319495) (lf 3473717) (lf 7969840197942238478356) (lf 319495)) (node (lf 1035923583082487942) (lf 138546787041308) (lf 120959030493246) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 113254932774966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198713999) (lf 3473761) (lf 7674701301061115166742) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 8855220868584682405918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 13825065036) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 7010402336126691033100) (lf 8523735143) (lf 8523735143))) (node (node (lf 711652314142883974) (lf 10604290078) (lf 10738188320) (lf 711652314142883974)) (node (lf 12550824099) (lf 837764092583657516) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1080989262411497548) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 7231979437793722482700) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282383) (lf 16912523388) (lf 8560181059691454447664) (lf 105014166282383)) (node (lf 33539064504365) (lf 8486430111093989425198) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 1022395190134030348) (lf 69825364418591) (lf 69825364418591)) (node (lf 3482023) (lf 103363622961166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 3350935) (lf 108861583835156) (lf 1253511)) (node (lf 15637749927) (lf 17046683676) (lf 8117504250012521594950) (lf 15637749927)) (node (lf 1646665) (lf 138546787287094) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 1022418282294476848) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288604689) (lf 3391851) (lf 10067099670) (lf 3288604689)) (node (lf 97318524510351) (lf 8264979101420431556638) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 139651802185806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 5903633720499123699724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780631) (lf 1008901982968873006) (lf 107763145932836) (lf 10805780631)) (node (lf 103915996995733) (lf 139649520484396) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 8486511193479468286030) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023639) (lf 118756651761676) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954577) (lf 138546787287047) (lf 7969849224932702535736) (lf 123705863954577)) (node (lf 138551150198964) (lf 9371972905825460846638) (lf 138551150198964) (lf 138551150198964)) (node (lf 106389051217826615441096736) (lf 1044959917515800588) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244303) (lf 118756785979406) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 7010483405318030360596) (lf 548883)) (node (lf 88253503491431971867082756) (lf 86867055984668) (lf 7674737350748855124028) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 98961684267060) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 124804502634516) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3490127) (lf 87970996813846) (lf 13624254603)) (node (lf 12550758539) (lf 139646433132572) (lf 127558113624156) (lf 12550758539)) (node (lf 15638143177) (lf 123157785346106) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1022431477373730878) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3375485) (lf 7010609512704666730528) (lf 14161191059)) (node (lf 62125695672361) (lf 7896134291938117009438) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595473) (lf 131956697071716) (lf 132505178595473) (lf 132505178595473)) (node (lf 974965) (lf 6789140486433576091660) (lf 974965) (lf 974965))) (node (node (lf 51129505521685) (lf 12483338298) (lf 8117423167627042734118) (lf 51129505521685)) (node (lf 93696104730988573316399126) (lf 11677384750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 1080989262411497556) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 7674521152677973508110) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 91269397528596) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 98959670804508) (lf 882809986878046270) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 12482723894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1022420480244023328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 94567463469188) (lf 3211609) (lf 7010591492808599076886) (lf 94567463469188)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 1008908577555513402) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 124809066037336) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 8926167047) (lf 8560172043696106668064) (lf 1237015)) (node (lf 1080961229026295952) (lf 9371954882630858309662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728707) (lf 125351037141068) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165839) (lf 15033475168) (lf 7231979457584931782704) (lf 52229017165839)) (node (lf 11585104750433446281258) (lf 125356003328046) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718556701) (lf 9372081014206750490710) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093884496544902529086) (lf 747675609777618958) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3522871) (lf 7231979442191768993812) (lf 1368199)) (node (lf 3288670247) (lf 1008908577555300380) (lf 891820484667686980) (lf 3288670247)) (node (lf 118211393167559) (lf 138546787221558) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 1044959919126413348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600770206283894702214) (lf 3391845) (lf 8560145016600784257046) (lf 7600770206283894702214)) (node (lf 1433647) (lf 810734799982854174) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 15301640268) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 5534689831825006821388) (lf 8523735087) (lf 8523735087))) (node (node (lf 963857191810515078) (lf 963857190736281630) (lf 91270471270436) (lf 963857191810515078)) (node (lf 29140480991253) (lf 1144008871808253996) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1144046255204073548) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 855760901323079692) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 17046757502) (lf 114361021104176) (lf 855771900802154638)) (node (lf 68723570860077) (lf 1035923578652622894) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1022405085738827788) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 104463134605326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3260741) (lf 972858889681436692) (lf 1253509)) (node (lf 12416589993) (lf 123151745384476) (lf 972886377472131142) (lf 12416589993)) (node (lf 7047028807) (lf 1035945568885194806) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1022425978875985968) (lf 909421) (lf 909421))) (node (node (lf 10805715087) (lf 3285391) (lf 7305649331493499338784) (lf 10805715087)) (node (lf 105015240155279) (lf 113260301500446) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 15435874388) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 7010438364923710062604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 12080021509) (lf 120957285662756) (lf 12416393365)) (node (lf 101716973625493) (lf 1035922479140929580) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 8855464089352839921742) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577798361) (lf 127552744914956) (lf 16577798361) (lf 16577798361))) (node (node (lf 123156108132496) (lf 1026943869269082208) (lf 104465953177656) (lf 123156108132496)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1022413881966198798) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 127552879132686) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 7969714097152671875092) (lf 1335429)) (node (lf 95119098552483) (lf 1035914782559158300) (lf 8117504244514963456060) (lf 95119098552483)) (node (lf 1597507) (lf 1008905279020630068) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022408384944848918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1400971) (lf 3260753) (lf 7305649325995941199894) (lf 1400971)) (node (lf 33538393350181) (lf 1135024762163740700) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996995) (lf 138550948364346) (lf 5167996995) (lf 5167996995)) (node (lf 1071986468854513834) (lf 1022425980218163268) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1466515) (lf 3473789) (lf 103364830920736) (lf 1466515)) (node (lf 11216124826914660876304) (lf 8855364983772758523934) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1008921229322158224) (lf 138553901154406) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 90169349013516) (lf 974947) (lf 974947))) (node (node (lf 33537050976269) (lf 1080966174076698682) (lf 108862791794726) (lf 33537050976269)) (node (lf 11511025036863824265240) (lf 1035923578652377134) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 1144046255204073556) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 6051252710184853962766) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 303109) (lf 3522863) (lf 96766955749396) (lf 303109)) (node (lf 88859811084653856798556166) (lf 1008905279020367900) (lf 108864402407486) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 688182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 1022431475360464928) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863667727) (lf 3342681) (lf 101165136543766) (lf 43433863667727)) (node (lf 130304007577765) (lf 783713200205316126) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 8855401027962940342330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 15235514460) (lf 15906676909) (lf 15906676909))) (node (node (lf 84022336846697872777953286) (lf 229383) (lf 8117504229121800667168) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 9372026940224896368670) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1035945568885194828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 101164465455116) (lf 1728691) (lf 1728691))) (node (node (lf 52231030431767) (lf 15301910628) (lf 8117423173124600873008) (lf 52231030431767)) (node (lf 103916399648939) (lf 927837185985052718) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001999) (lf 9371972933313251541088) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114775790) (lf 96766553096206) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 204817) (lf 3277113) (lf 855765299369590804) (lf 204817)) (node (lf 3825541157) (lf 13825064988) (lf 8560226106682844512324) (lf 3825541157)) (node (lf 127007486173379) (lf 1008919572671742006) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 1022420480646676518) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3359079) (lf 891795195900248086) (lf 1187857)) (node (lf 26941189316623) (lf 86866519310366) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 17046683724) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 6936642381429482881036) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 11543814188) (lf 6936804524210208047140) (lf 5972893719)) (node (lf 33538661720085) (lf 113261241024556) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 1080977167783460942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 882782499087351820) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528793629) (lf 963883579015348302) (lf 11811930160) (lf 53328528793629)) (node (lf 68723570810909) (lf 8412679163596036030510) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690018385) (lf 1022418279878557708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 107761669537806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3260743) (lf 9932881940) (lf 1384593)) (node (lf 3154485291) (lf 139646433067036) (lf 13288325190) (lf 3154485291)) (node (lf 5973352521) (lf 1026943867054456886) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 15235153968) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3457393) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 105015105904783) (lf 125354929586206) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 123159664394326) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 82472767504396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139161) (lf 927840488210939956) (lf 8560081975002093977638) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 8855364991469339918380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 9371981930616901648462) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443580601) (lf 6493920524759159963662) (lf 16443580601) (lf 16443580601))) (node (node (lf 3422855203) (lf 1035951068658057312) (lf 7231979464182001549372) (lf 3422855203)) (node (lf 34638576082975) (lf 102266661453876) (lf 34638576082975) (lf 34638576082975)) (node (lf 1013430876934635680) (lf 1022431474152505358) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326229) (lf 6789077440436839301140) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 8117243013746342936596) (lf 90119)) (node (lf 12013854883) (lf 1035953267547095140) (lf 8560145037491505184828) (lf 12013854883)) (node (lf 69823216672799) (lf 123157382692916) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 1022407285298987028) (lf 1859683) (lf 1859683))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 6936696430122569564182) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 1144027563506122780) (lf 120960238452816) (lf 11611234467)) (node (lf 14564270279) (lf 1144039658134208566) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1022421581634715708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 3473779) (lf 7674638256163890004000) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 927828389892030494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 139652339056726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 6936696424625011425292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302667) (lf 1035926879268028468) (lf 8560118003799113007142) (lf 1302667)) (node (lf 9002857885867424645268) (lf 8855401020266358947884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 1080981565829988436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135256306548920) (lf 666610816484802574) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597575) (lf 3260709) (lf 6936714443421567451156) (lf 1597575)) (node (lf 125906229502117) (lf 94561624227868) (lf 118759872987196) (lf 125906229502117)) (node (lf 13624729795) (lf 8486511179185817124916) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1022435872735952918) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42334217805837) (lf 3473749) (lf 91269531746326) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 1135032458745249820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 1144016568389828666) (lf 1663171) (lf 1663171)) (node (lf 7584194605) (lf 124807858077766) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 8117423164328507850784) (lf 83418980732527781374738436)) (node (lf 132503030849681) (lf 1134993975838146590) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 113255335444556) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 91268860657676) (lf 679987) (lf 679987))) (node (node (lf 10478164998020239958028) (lf 688133) (lf 11140841510) (lf 10478164998020239958028)) (node (lf 101716906541208) (lf 837765193840148526) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057749) (lf 9371954913417183887446) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104597410012) (lf 7010483402019495477262) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1613957) (lf 3195187) (lf 7010609506107596963860) (lf 1613957)) (node (lf 783718705347707014) (lf 117653515976732) (lf 972881979425620030) (lf 783718705347707014)) (node (lf 56630687899719) (lf 16107044918) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 15235022880) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96216999387275) (lf 3375457) (lf 8117414151631694954518) (lf 96216999387275)) (node (lf 130304812884109) (lf 7895990176750040891422) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 9371954898024021098554) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 6124958620587021942796) (lf 8523751535) (lf 8523751535))) (node (node (lf 118207768879251) (lf 126452763508764) (lf 118757993938976) (lf 118207768879251)) (node (lf 12550840499) (lf 783720898263105580) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 1080987063388209228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 8117414146134136815628) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829775) (lf 16107044869) (lf 882802290296651824) (lf 10805829775)) (node (lf 12550824107) (lf 927837186387722286) (lf 12550824107) (lf 12550824107)) (node (lf 69825498701855) (lf 9298194966416557129828) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 7010609502809062080526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 107762072190996) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 15435874332) (lf 1044942872669569092) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 123151745450038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 1022431475763118118) (lf 16175145189) (lf 16175145189))) (node (node (lf 2214731789) (lf 3309929) (lf 118757322850326) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 102265185058846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 126457662455886) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 8117234002149041668108) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972959257) (lf 11678031918) (lf 103365099356196) (lf 5972959257)) (node (lf 101716973740197) (lf 126455380754476) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 936825694615896076) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756950164884619280) (lf 125351037140999) (lf 103366441533496) (lf 10625756950164884619280)) (node (lf 139100905971885) (lf 9298167915131978907694) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 1022431474018287628) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293453) (lf 8117504219226196017166) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3408159) (lf 6493974571253223391252) (lf 286731)) (node (lf 55528894275619) (lf 86865042718748) (lf 8117450201319434911804) (lf 55528894275619)) (node (lf 140200551866527) (lf 138550545711156) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3408207) (lf 7969714098252183502870) (lf 9597722763)) (node (lf 12550791339) (lf 126450682986524) (lf 14496284760) (lf 12550791339)) (node (lf 15638012101) (lf 113262180548666) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 12617277500) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 3449251) (lf 828750298675085344) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1134993975838081054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 138553498501216) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919390896) (lf 8117288045344570212364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102265185779850) (lf 139646903238710) (lf 7231979452087373643814) (lf 102265185779850)) (node (lf 34638307680279) (lf 9372026947921477763116) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272279) (lf 1080987063388209236) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 6936651389728249266190) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3260711) (lf 90169885884436) (lf 1335443)) (node (lf 8412526040113556504708) (lf 94563637493788) (lf 127555966140476) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3424599) (lf 792716004097916950) (lf 81000834017453136398098436)) (node (lf 97318390292645) (lf 1144040757645852700) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 8855364999165921312826) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 124808529166416) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 3539327) (lf 7305793446681575456800) (lf 810731505810817156)) (node (lf 1080961229026328744) (lf 9298122870339612098590) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761491) (lf 1144027563506122828) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 7674638245168773726220) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 14362386518) (lf 7969840213335401267248) (lf 34636831121431)) (node (lf 94905178124558541550665770) (lf 11677630510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 9298194958719975735382) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139544861982818492) (lf 87970459942926) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 581639) (lf 3408183) (lf 8117414150532183326740) (lf 581639)) (node (lf 1035923583015338118) (lf 139646432886812) (lf 12751454270) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 117653516156982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1022420480512458788) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113810124955787) (lf 3490145) (lf 7969849206241004863510) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 810734797969588254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43435743043599) (lf 688204) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 7895918115861830975622) (lf 10603446279) (lf 127554087092256) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 11543167020) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1135032458745249868) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072821) (lf 7674701295563557027852) (lf 2072821) (lf 2072821))) (node (node (lf 10671546511) (lf 16912539772) (lf 108863462883376) (lf 10671546511)) (node (lf 33539064504349) (lf 9298086850338686091310) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364353055) (lf 666609717308719116) (lf 69825364353055) (lf 69825364353055)) (node (lf 3514795) (lf 7674701296663068655630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3547567) (lf 8117504222524730900500) (lf 1384583)) (node (lf 11879653541) (lf 113254932774940) (lf 936857580453101638) (lf 11879653541)) (node (lf 4899528773) (lf 139646433132598) (lf 4899528773) (lf 4899528773)) (node (lf 16175145161) (lf 1022420481317765168) (lf 16175145161) (lf 16175145161))) (node (node (lf 5436088337) (lf 3441003) (lf 127553416003606) (lf 5436088337)) (node (lf 105015240155303) (lf 8412553054010376405022) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656526) (lf 14362001492) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974385) (lf 6124994649384040972300) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 1008901983103090734) (lf 108862657576996) (lf 12416393367)) (node (lf 99517816152213) (lf 927836086473424940) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 8855446074954330406990) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 990868890144440332) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521290481808) (lf 1008923973335646294) (lf 8117423177522647384120) (lf 88521290481808)) (node (lf 138551150198956) (lf 9298194936729743179822) (lf 138551150198956) (lf 138551150198956)) (node (lf 12986944728738600517664) (lf 15234859020) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260687) (lf 990869989656068110) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 7231844334202947633172) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 963857187447488540) (lf 7969885255928744820796) (lf 88255274378863047984037892)) (node (lf 139650796044446) (lf 1008905279020564532) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 15234924564) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171595) (lf 3178833) (lf 6125057705276382412822) (lf 1171595)) (node (lf 6862972516324592599178) (lf 1026938369496236060) (lf 15570108510) (lf 6862972516324592599178)) (node (lf 8560262142083443769540) (lf 125356808634426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 104460249186366) (lf 1859787) (lf 1859787))) (node (node (lf 1237139) (lf 3391869) (lf 7674692299359418548256) (lf 1237139)) (node (lf 11215841098488869093392) (lf 8265069173412979130398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 138553766936676) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 7010501415318493364236) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 12483354682) (lf 855775194974240806) (lf 33537319477261)) (node (lf 1515577) (lf 927837185984872494) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1144039658134208596) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347548) (lf 7969669057857863204878) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3522861) (lf 6936768486617095995412) (lf 1089541)) (node (lf 56628003266595) (lf 837768490630152220) (lf 107764890763326) (lf 56628003266595)) (node (lf 97926681079912863791333380) (lf 1008908577555300406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022421579755667488) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 94567664820356) (lf 3227993) (lf 7969822184643240591382) (lf 94567664820356)) (node (lf 103915460059277) (lf 774706002426953758) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 1144016568389894202) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980517101) (lf 1044959922616074328) (lf 16980517101) (lf 16980517101))) (node (node (lf 47830836387863) (lf 102263507337244) (lf 107762877497376) (lf 47830836387863)) (node (lf 1080961228892078224) (lf 9371972897029367824414) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 131948912214092) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 7010591487311040937996) (lf 2023603) (lf 2023603))) (node (node (lf 52231030448159) (lf 15033171975) (lf 7305766433879904206896) (lf 52231030448159)) (node (lf 11585104751532957909034) (lf 131953073193006) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718491165) (lf 8486529217773582450784) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884496544902398014) (lf 91268994875406) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3178809) (lf 7674701299961603538964) (lf 1630343)) (node (lf 3825541159) (lf 1135009369000722460) (lf 8560181070686570725444) (lf 3825541159)) (node (lf 127007486189767) (lf 139646433067062) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 15235055652) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842263877932630150) (lf 3424613) (lf 104463671476246) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 9297969747952281223198) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 15435874380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 5903624713299868942348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 94566925910060) (lf 7010555471708161441828) (lf 1677910037)) (node (lf 33538930286629) (lf 102266124582956) (lf 33538930286629) (lf 33538930286629)) (node (lf 65427317907479) (lf 1144052852273938508) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980549813) (lf 8560145011103226118156) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 123154228576332) (lf 118759067680816) (lf 1318945)) (node (lf 68723570860061) (lf 1080959575597416494) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051161) (lf 1022407284762116108) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 7305793436785970806798) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3162439) (lf 118757188632596) (lf 1384581)) (node (lf 15637815465) (lf 125351037075484) (lf 118760544075846) (lf 15637815465)) (node (lf 5436416069) (lf 1080981565829988406) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1022431476434206768) (lf 893027) (lf 893027))) (node (node (lf 11879456911) (lf 3375473) (lf 7674584212968361459744) (lf 11879456911)) (node (lf 131404458762415) (lf 10603888670) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 16107044948) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225344864161882050265136) (lf 7674521151578461880332) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563877013) (lf 12080685108) (lf 11006623780) (lf 14563877013)) (node (lf 134702591025317) (lf 1135001672419475500) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 9298185947122674466894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 5534689832924518449166) (lf 16577798329) (lf 16577798329))) (node (node (lf 1008894837821472912) (lf 1026943867054456839) (lf 114361557975096) (lf 1008894837821472912)) (node (lf 34638576148527) (lf 12080037940) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890896033) (lf 1022420479036063758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 8117288049742616723476) (lf 1597573)) (node (lf 99517413499043) (lf 1080950779503951900) (lf 936852082894962748) (lf 99517413499043)) (node (lf 4765294659) (lf 1026919677798547508) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022413882503069718) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1663115) (lf 3342673) (lf 90170020102166) (lf 1663115)) (node (lf 26941055082509) (lf 1144031961552699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 139650460008506) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 1022431477776384068) (lf 1941613) (lf 1941613))) (node (node (lf 1728659) (lf 3506557) (lf 7231979448788838760480) (lf 1728659)) (node (lf 97318524526761) (lf 9298086841542593069086) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360086160) (lf 139653412798566) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 6494001588452941152268) (lf 974931) (lf 974931))) (node (node (lf 51129237020685) (lf 622597) (lf 936839988267057190) (lf 51129237020685)) (node (lf 1405154423445192728) (lf 1080959575597170734) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1728715) (lf 1144052852273938516) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 6125039686479826386958) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 565253) (lf 3178801) (lf 7010591491709087449108) (lf 565253)) (node (lf 96218610196643) (lf 1144013269854748700) (lf 7969930293024530235454) (lf 96218610196643)) (node (lf 125357547602052) (lf 14362001462) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407143297191) (lf 1022435873407041568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81604190059559036492267526) (lf 3162463) (lf 7010609507207108591638) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 95668115193886) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 9371909862027747311674) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 1859678) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517438318590189256710) (lf 1105948) (lf 936836689732173856) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 9372080983420424912926) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1080981565829988428) (lf 51132995510293) (lf 51132995510293)) (node (lf 1108019663920054450) (lf 7010609501709550452748) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 52231030431759) (lf 15301640199) (lf 855780692532379696) (lf 52231030431759)) (node (lf 12685107379) (lf 95663149383726) (lf 12685107379) (lf 12685107379)) (node (lf 69825498701911) (lf 9298194964217533874272) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204243271870) (lf 7010591488410552565774) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 335889) (lf 3309881) (lf 8560145015501272629268) (lf 335889)) (node (lf 7046766629) (lf 688156) (lf 114362363281476) (lf 7046766629)) (node (lf 127008023044291) (lf 1026933971449659446) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 1022421580158320678) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 3408231) (lf 108861718052886) (lf 1140973581)) (node (lf 34637904994319) (lf 86867056181278) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 13825114190) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 7010429357724455305228) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 11543830572) (lf 101166076067876) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 11543412780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1144027563506171982) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 107761535320076) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528777241) (lf 1008919575289135182) (lf 127555160834096) (lf 53328528777241)) (node (lf 68723570745373) (lf 8855401021365870575662) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018337) (lf 1022420478901846028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 7674737325460087685134) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646737) (lf 3342663) (lf 127553281785876) (lf 1646737)) (node (lf 3959791659) (lf 113255335444508) (lf 127556637229126) (lf 3959791659)) (node (lf 7047094345) (lf 1035951066443415606) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 11812167728) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3482023) (lf 8560036935707285307424) (lf 14026940557)) (node (lf 105015105872015) (lf 126454441230366) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 125358687682646) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 6051252709085342334988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576596) (lf 98961684070407) (lf 96768163708966) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 9371873825534146887724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 9372026966613175435342) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 6789068429939049660430) (lf 16443449529) (lf 16443449529))) (node (node (lf 11208532131) (lf 1080987064797626464) (lf 7674701321951836094524) (lf 11208532131)) (node (lf 69823216705583) (lf 12080218164) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823844512) (lf 1022435872199081998) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162391) (lf 6936651393026784149524) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 675621314274443284) (lf 155655)) (node (lf 12013887651) (lf 1144039658604183652) (lf 104466221613116) (lf 12013887651)) (node (lf 69823216607263) (lf 125356405981236) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022408384810631188) (lf 827491) (lf 827491))) (node (node (lf 1006739467) (lf 3490125) (lf 7010483406417541988374) (lf 1006739467)) (node (lf 12550774955) (lf 117653516222492) (lf 13959413840) (lf 12550774955)) (node (lf 15638012103) (lf 1144040757645852726) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3506547) (lf 96767761055776) (lf 1204243)) (node (lf 8781442908838841073806) (lf 86867056361502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298454544) (lf 125359358771296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587536) (lf 7010483400919983849484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1532063) (lf 1144013269854748677) (lf 101166210285606) (lf 1532063)) (node (lf 34638441930791) (lf 8486511174787770613804) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1144031961552699476) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1108019664322756792) (lf 81373390077966) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1204363) (lf 3309861) (lf 7010501419716539875348) (lf 1204363)) (node (lf 6641602578041397330052) (lf 837764092583575580) (lf 990895278423507004) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 8855446060660679245876) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1022438071759241238) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 7010555464011580047382) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 1144039658134208540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 927843783457488954) (lf 1663115) (lf 1663115)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 855771896439357472) (lf 83418980840614172431630340)) (node (lf 132503030833321) (lf 1144001175227105310) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 1026933971449659468) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 6936768482219049484300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020038557708) (lf 1089620) (lf 127554489745446) (lf 10478164998020038557708)) (node (lf 1531963) (lf 8264979110216524578862) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 8486529212276024311894) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104597409980) (lf 7674566188674247294990) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 122887) (lf 3375413) (lf 7231970434992514236436) (lf 122887)) (node (lf 8486285992611741450374) (lf 125351036895260) (lf 118760007204926) (lf 8486285992611741450374)) (node (lf 56630687883331) (lf 16912449590) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938927759) (lf 3408225) (lf 846759199626461206) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 8264925058224903012382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 9371972912422530613306) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 6493893502061884063756) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171548823) (lf 86865042718727) (lf 990879885260718112) (lf 118208171548823)) (node (lf 12148170915) (lf 9371729710346070769708) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400518164) (lf 1135030259721961548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 846753702068322316) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819112095) (lf 16107217008) (lf 107763951239216) (lf 12819112095)) (node (lf 855787295844221098) (lf 8265069182209072152622) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364418639) (lf 9372026978707803340900) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 7674692289463813898254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1106053) (lf 3506491) (lf 8117459186528457113620) (lf 1106053)) (node (lf 11879653543) (lf 16107044892) (lf 13154107460) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 126450682986550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388457) (lf 1022435873809694758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473613) (lf 3342697) (lf 990874387702579222) (lf 3288473613)) (node (lf 97318524510375) (lf 837756397210255390) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416656582) (lf 131955220676686) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718383) (lf 666609716973174796) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 11678048302) (lf 104464611000356) (lf 5973155865)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 9371909873022863589454) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 114358605185036) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164750401552) (lf 126452763508820) (lf 7305766438277950718008) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 9371954891426951331886) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332287299617) (lf 990868890479984652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 114358739402766) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3473695) (lf 6789122476433113088020) (lf 548875)) (node (lf 55528894308389) (lf 10603446300) (lf 882808887366418492) (lf 55528894308389)) (node (lf 140200551768223) (lf 139650057355316) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 1022421578950361108) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 3440975) (lf 8117288050842128351254) (lf 1155211)) (node (lf 11745452171) (lf 131948912214044) (lf 127557845188696) (lf 11745452171)) (node (lf 14564335817) (lf 12482936890) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 15235252284) (lf 1958115) (lf 1958115))) (node (node (lf 1220755) (lf 3187075) (lf 8560118000500578123808) (lf 1220755)) (node (lf 1450033) (lf 1144001175227039774) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 139653010145376) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367650955440) (lf 720652912501719052) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888187405) (lf 139647037456438) (lf 7674701309857208188966) (lf 18143888187405)) (node (lf 34638307581975) (lf 810743594062610478) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 1135030259721961556) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 7010438366023221690382) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3375405) (lf 6789149498030877360148) (lf 1597587)) (node (lf 8412526040113757855876) (lf 11677319196) (lf 7674728344649111994430) (lf 8412526040113757855876)) (node (lf 55531042021443) (lf 9371981916323250487348) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774698310208405636) (lf 3473751) (lf 96767089967126) (lf 774698310208405636)) (node (lf 103915728511147) (lf 1144046255204073500) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140421) (lf 9371873833230728282170) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 15235416144) (lf 8389500973) (lf 8389500973))) (node (node (lf 98966046916740) (lf 98964972404743) (lf 7674728328156437577760) (lf 98966046916740)) (node (lf 8855234388183685070992) (lf 9371909846634584522782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 117653516222540) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165847) (lf 14362402902) (lf 846773493277622320) (lf 52229017165847)) (node (lf 11585104751533025091634) (lf 117659421818926) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718556749) (lf 9371981935014948159574) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3424567) (lf 846758100114833428) (lf 1171591)) (node (lf 1384489) (lf 12482723868) (lf 127556100358206) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 123151745384502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1022425978070679588) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113811198828687) (lf 3514795) (lf 8117423158830949711894) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 14362001484) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 8117206980551277395980) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 10604306462) (lf 6936723459416915230756) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 927836086473244716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1080990361923141708) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 7969849200743446724620) (lf 2007269) (lf 2007269))) (node (node (lf 12819095703) (lf 17046683653) (lf 8117504237917893689392) (lf 12819095703)) (node (lf 68723570860085) (lf 9371873826633658515502) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913153249393488019486) (lf 1022398488668962828) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 7969849201842958352398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3195205) (lf 936830092662407188) (lf 1646727)) (node (lf 12416524453) (lf 5637767196) (lf 8560226107782356140102) (lf 12416524453)) (node (lf 5436416071) (lf 1008923970718318646) (lf 5436416071) (lf 5436416071)) (node (lf 16175145129) (lf 1022421580829409328) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436219409) (lf 3457387) (lf 6125057710773940551712) (lf 5436219409)) (node (lf 97318524477583) (lf 8855274911780210950174) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416623758) (lf 15033172052) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 114360215797796) (lf 14563877015)) (node (lf 103916265447589) (lf 963864884029259820) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 9298167932724164952142) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 120955675049996) (lf 17114783959) (lf 17114783959))) (node (node (lf 1008894837821472912) (lf 1035945570965700694) (lf 855785090578890808) (lf 1008894837821472912)) (node (lf 1135011022429913260) (lf 9371981913024715604014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738600452128) (lf 1022399588314824718) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326223) (lf 120955809267726) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 7305631310497920057364) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1008893184392282140) (lf 891816086621175868) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 8265069185507607035956) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3211601) (lf 6936714444521079078934) (lf 11476787339)) (node (lf 1417261) (lf 1035945568885194780) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 126456320278586) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1044959920871243838) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3416479) (lf 8117414157129253093408) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8412643126002923978782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 139653278580836) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 7674584201973245181964) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 102263507484730) (lf 104464745218086) (lf 51129505521677)) (node (lf 31339772813353) (lf 963865983540707374) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1080990361923141716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 675618015739559950) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 106501) (lf 3408175) (lf 7010555462912068419604) (lf 106501)) (node (lf 56628540203047) (lf 12080021532) (lf 7674737351848366751806) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 622646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1022424878290599968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3277145) (lf 8117396137233185439766) (lf 1171471)) (node (lf 103915728511141) (lf 9371720695450234617886) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 8265105217603160948794) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177901) (lf 15235481688) (lf 16175177901) (lf 16175177901))) (node (node (lf 47830836371475) (lf 229381) (lf 7674737335355692335136) (lf 47830836371475)) (node (lf 1466419) (lf 8855473070163815612446) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 139646433132620) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 7305739392490930634764) (lf 1859795) (lf 1859795))) (node (node (lf 34636696838159) (lf 15033491552) (lf 7674701315354766327856) (lf 34636696838159)) (node (lf 105016045559987) (lf 138550143057966) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 8855464099248444571744) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 7674638246268285353998) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204807) (lf 3211577) (lf 7969849205141493235732) (lf 204807)) (node (lf 7046766631) (lf 1144016568389681180) (lf 108864805060676) (lf 7046766631)) (node (lf 127008023060679) (lf 113255335444534) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 1022413883576811558) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842271574581174406) (lf 3457381) (lf 882787996645490710) (lf 7600842271574581174406)) (node (lf 26941189349391) (lf 9371756724247253647390) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 16107044940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 6051198665889813790732) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 7969786163542802956324) (lf 2214797335)) (node (lf 33538930286613) (lf 9371783753541599313964) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 963883575726997582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 104463000387596) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022470681) (lf 123154362794060) (lf 990888681353740336) (lf 18144022470681)) (node (lf 33538661785629) (lf 1135002771931168814) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 1022408384273760268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 7674728318260832927758) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3211591) (lf 990873288190951444) (lf 1646725)) (node (lf 15637881001) (lf 131948912148508) (lf 990900775981645894) (lf 15637881001)) (node (lf 5973286981) (lf 1135024762163740726) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1022435874480783408) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 3408241) (lf 738678306127511584) (lf 14026940559)) (node (lf 131403519221903) (lf 117658348077086) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 16912449620) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 8117243009348296425484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 12080701492) (lf 6789194543922755797030) (lf 12416458905)) (node (lf 134702591025301) (lf 927836086876094508) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 9371972923417646891086) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 5903624714399380570126) (lf 16577667257) (lf 16577667257))) (node (node (lf 123156108083344) (lf 1026943869403299936) (lf 118759604551736) (lf 123156108083344)) (node (lf 34638576148511) (lf 1008905279020384308) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622460577) (lf 1022425976594284558) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 6124994653782087483412) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 720657310548230164) (lf 1138823)) (node (lf 125905692565667) (lf 1134993975837704220) (lf 114361826410556) (lf 125905692565667)) (node (lf 13356277955) (lf 1144013269855010868) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1022420479572934678) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3375445) (lf 6936723451720333836310) (lf 1155085)) (node (lf 33538393350157) (lf 1080987063388209180) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 927843783054819386) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 15235317828) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 3539325) (lf 7305766425083811184672) (lf 1220629)) (node (lf 97318524526737) (lf 9371873817837565493278) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080987069898670224) (lf 138554572243056) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 6789149493632830849036) (lf 974899) (lf 974899))) (node (node (lf 51131384569877) (lf 1089612) (lf 114360350015526) (lf 51131384569877)) (node (lf 1405154423310975000) (lf 1135002771930923054) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14765670602) (lf 8412724221582542372950) (lf 14765670602) (lf 14765670602)) (node (lf 14020088509751603462204) (lf 6493974567954688507918) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1155205) (lf 3211569) (lf 7305739396888977145876) (lf 1155205)) (node (lf 127004935774371) (lf 442396) (lf 936853182406590526) (lf 127004935774371)) (node (lf 125357748953220) (lf 15033172022) (lf 125357748953220) (lf 125357748953220)) (node (lf 135805189808295) (lf 1022438072430329888) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370651179753903570950) (lf 3277151) (lf 7305757412386998288406) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 783713201681711134) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 8412724206189379584058) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399366828) (lf 15571116136) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 84023517546404981246148614) (lf 5637373957) (lf 8560226086891635212320) (lf 84023517546404981246148614)) (node (lf 3959840803) (lf 783720896786710572) (lf 3959840803) (lf 3959840803)) (node (lf 64327135043605) (lf 1135024762163740748) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7231970430594467725324) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613844549654) (lf 15301927012) (lf 104465416306736) (lf 10551960982613844549654)) (node (lf 12685107371) (lf 1008901980485681198) (lf 12685107371) (lf 12685107371)) (node (lf 53332690001951) (lf 9298240000213807661152) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114775742) (lf 7674674275065304383502) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 598033) (lf 3359035) (lf 104463537258516) (lf 598033)) (node (lf 3825606697) (lf 14362001436) (lf 972885277960503364) (lf 3825606697)) (node (lf 127008023109831) (lf 1080977167783411766) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 1022424878693253158) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731791) (lf 3424615) (lf 936831192174034966) (lf 2214731791)) (node (lf 34637770743823) (lf 963857187447685150) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 117661569302606) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 95666571755566) (lf 7010609514903689986084) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 117659287601196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 8265105228598277226574) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 8117459182130410602508) (lf 8523800631) (lf 8523800631))) (node (node (lf 53328528777233) (lf 1144027564110495822) (lf 7010609525898806263864) (lf 53328528777233)) (node (lf 103916399665325) (lf 9298122879135705120814) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 1022421578413490188) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 8117459183229922230286) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3375437) (lf 6051252714582900473878) (lf 1384601)) (node (lf 3959808043) (lf 963883575726948380) (lf 972891875030270032) (lf 3959808043)) (node (lf 7047159881) (lf 1080987063388209206) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3359091) (lf 91270202834976) (lf 11879587985)) (node (lf 131404458746023) (lf 131951999451166) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418129) (lf 126458199326806) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 6125039685380314759180) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550660243) (lf 1008905281503756340) (lf 6936804525309719674918) (lf 12550660243)) (node (lf 9002857885867424759956) (lf 1008900880974118956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 9372081009808703979598) (lf 53332287348761) (lf 53332287348761)) (node (lf 15638143161) (lf 7010429358823966933006) (lf 15638143161) (lf 15638143161))) (node (node (lf 11476967587) (lf 1080987064931844192) (lf 7969849227131725791292) (lf 11476967587)) (node (lf 69823216705567) (lf 113261777895476) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709823778976) (lf 124804099981326) (lf 123709823778976) (lf 123709823778976)) (node (lf 3211543) (lf 7010438369321756573716) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p38159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x504619d833d17f1213e486884ea81f1d24481c90d12061c9a45ac90b1169503640a87e7921e1f9aa05c1e3116a50264858818a7fb4ff464d5407a7aa2192644c3f5191150163b08557269618c2a01c8970fbf24443ef540182f24ffe07f8084a7fb0fe462353fb87f20ff45cf53f9891e1e029fbc10101094fd60bd8782a7e7019410a93f190421f52426d2b310991f662c480650fb222da504c8b512162262411c90b1045281e5038a0901094fbe07b8084a7db05ec04253eb8b1a15ba9f4c27d07a60ec29f3c32127cb1b7418453e38e66167a9f0c1db0bdd4dd63739374a7bf1db436f87bca7831d949e041f581fe07d2456c90d115923ae36384f70d0a23ac26853dd82f609cc9edc10301094f664368868a7af21449eac8fd11c14d1e3c883f9268d4f4e22f8640a7a3248442f87b38f1e1ecc38f83aca79f4b7c48953cd8206148c0418334a797112475353c98f4e1cbc1e348819102231e48b88c69117248c445534d8c124d329e3c2a11e514f163ad86cb0f614f0e07a80d2a78304e41c953bf889218c29dec5ab0d62029496d53bb814a10c426053b9891a02129dbc4f30c921c1a9dac81b27671f6403253b1903221664858858a75f02ec7f848eb91d6245c446485d918221723e8c7d1105d4eb636287b0a7571b7438653a991de1a129d3c6d90f754e9635b84a127014e8e2db87a927431cb42cf539f827243aa9cec4491fc14e6e3b787baa73314cc01947c78f8e24529cbc4f70ded4e563e889130f2d4e4e146869aa723033c276537fa6fe22b29c7c28d08161b9c1e387350f851ede3c787b6a71b1b443db538b8db21f02990c6db264123363af87b48f9b1f34466533380ca4ccc1cf5389822a054a9c3c6c50ebe1ec2198c5790ab10cb6198807b06594e1635b83f08ae708f4186456d8ae61ccc2b653838da61e3c3af84030f654e0636d869aa6ff2434493537d8946127c019537b8f1e1e543e593798f1e1d6c36587b2a6ef182431a479f8e861e7a9bac40b0f794dce13582650c4d4dc63068611048d23a63e888e90d094dbe3ce86851226248c474536d813a0624252803288530274214811d00654dae1f186bd05914da63258632a6cf4d4c49353658c1e184401953638eba171c3d853619236221647e8884a6bf1a9427b8499014a12fa9aec915122e23da9add29f11e94d6636293578f1e1eca9aad12b20be063c7ab483b851a0c2241bc60b0d764c823e5d33d12411336304886110ca1f1c3e5883711ba23bc1728635099a1a123e7c7cf10754d4e48688dea6a309fc171534f84f60c4417152a5a54a1a129a6c4490c694d2e47088fd115d4d2607d8332a68f0cf41d653458cf21a0c37b82d709a94d0e13f833d07694d0629385568f631e3c3d8533f9242248c43f533d9246244a99dc8fd10714ce612286e304914cde02982450dc64c0a99ac39d00ca4cce42d87d991e61f6231cc41f08c50bc6029863905e2091a1c2c04304ca07f4115437b86f61cbc1c2533181fe07da997c05304ce0bb412240af807e0af4057532d8fe6244440b411381ca0782088c11302221cf2995c345078d4ca6020875102614c9e39a873b0ad54c96020817301094c8e31d8487263144fe306863d0d3544de0fe8228a267099c13282c8a25f4c8c8998475227d44b6896846f08da44ba896d13708ea44b2991c47d08f244ba990c2870d35000600780010a7a10ca98cc05326314c7e029826901094c7620886e7082904a6087817302514c6e03e807b00d24c66124803108c94c5e0bb81eca62b01542438084a62745343779140a6230af419a530785824c1a987c36f07494c36087837302514c2e1dc818ca61303e40f65307807e02ba410c91110414bfe02992fea6070994981530582ee07d2981c05303fa0922980c2ed25f94bfe124801b01094bf602982670495001600780050002019422587d310eb243c43a52fb90c2245c40652f987f602ec0e052f784220f5c3e452f58d721d4c3d352f38f1e1d7c20287b8a5e3124404252ef8e861e3c3ae85270ceb19d43ce89130fa2217c47f83ad0d021c9a33ac6750cf21c9c1d692ed920624344314883821a04ba418c78f07fe4b0c95a87b88f9316c42188747014a181c30d88d50f9220c444182a90d061302975c0790b2d4ba644386850f9a23c2973c5270af2155a972c6e909e14b8e0c0818500654b862528462a5bf248c42f52dd8f1e0cf43af83b5256a1eca28fd2bf0bd1146628c807d0a3d4b6e27a92d9893212fa96bc45900654b568fd8f3d096247f2969c4f50bdd4b461f69206a59f033c18442a98d620aa2966c78f07fa1b4c13f87b7256a0ec2956c6070e921aac95652cb868a0e0a964c5790bd14b1e3058624a58b200448587eaa5871e3c1ff83d104fa0ec2960c48b0f014afe94f88c4a57b04e40df52bb8a5a4ae6250859ea5631e3c95887d112264aa443087c7124a1ed43db87130ce61e5a954c3af0e324aa295bc5c50f1e16b495887d112261e6438987190f6a0ebc95ac9252567245c43052b18f1e217c49083af0e3e1ed2154c0a505514abe19d83aca55b084430d52ab89ea17a2954c3b10cf21e5a953c685124a4a9648b88eaa5470cf41d952a1883e12043a7843aa53f248c490529d8f9a24aa0f9c5a30a8107c60f8807903e54a6e2128468a53316ec24c844909a14a5e03c807f0669) (ReplayFast.packedGroup 6 0x517639587310f01514e04c80d2a89f1d3ca26c60b0c4e1e0c137909a965b51342e385cd1659513658e8d658b963592a24c74f0cca1e029e9c76b0db6183432f93d28f171e2ca10c0550ad95056308869704560b2a9cac49909ea13529bac3291e294bfe3ad875d1b5946367e982db232d35be6b785c10b7a35926b7cd6f0b8e368a312c74f258218928c0c76b0ade1cb43c2515d828e16448ae4bed8da61b2c5f644a38056128ca0a478b8ed615b43c5856ea2bb1dac2b6856f09061e2e21384628f131e24394878aa0b3453c3014f519ea241640c79124a2b705e40fb5151890a122c215514f8b26508288ec16f02da1e1284dc7810f0605ec1d250978b2a180284acd1b0892340a83bd0770326065c7735077a0ee063c7b650699e0e404c0ce91249f0b41bc7c284c920d1409e7e8923f099248e27a5cb011a1a076c5344f158db6144c3864e598db619b428687069c6b09f41fc934710d321a443690269c1f1e347074e19a5fe0c12490c6090d9e1d8c70c49158d4e1d0413f83fd1241231e46389149c3308dc31949218da6217e3c6911c8fa31f4442f48ef8e5a157c3c248e1924624849bc47978e821a9c31ac78d0f2d0fa6306944e803b272c3c68045286e18d4a23801d137625d44ad86a70e82262c1f4899304fa0f4c470938b13a2383c9a348e1867a511c4ad83d304fa0114a1b89bb0e821a9c3c683f31c690fa64c58045286e26ec36e806728b227441dc83e9080a16760c3894a87d30a341a2893900861d44020838100e601c403a807707d216743b4877525fe51347a58f148b3b1a6c2ce873c87d301cc038807500ee183447792ff2899007631a944713960114a1b804306a226ec4ad83d904220fa431a801d13a2019e3b39374803b18d4146944706a2007472c801d00e60d4403a8635008a50dc4dd944712b608441d2898b051a01c4021807722ce45741c3915328924bfc397865f0f050076039835100ea272c31a8045286e26eca23895b04220e944c586a70e8a01c400c8067008601dc204814b003a23843068e4b1c324bfc1c58e46803b252c00c807300ce052c4c5860700e20074021807500ee1da43b589c325fe11944d686cb0272172c84a909b25e618bc49494350c31238631a840913960d4402294371376511c4ad8211003201cc033814b00ea0e944c583d900e2010c03b88e125fe0ee48ad90970716453a419c8fd1065396639a944891c31b7432f864305da44a2430d16520a20d648f2463593961e3402294370082010c31a872b0c1a1ce44708861137625944c989c31cb225d4353874107060e044c583c9072a0fd419e82370ec61e741c8884f123139664cf85af134d238603380750c6a4dc43068071007e010c4b289c310c225d4a2c83df13160cac4ad82371cae375c14e8e4690c318d430689c312ca019c03a937100e60104021835113160e9411b8e591c0e0d64723483988923a9231ac9cb008a50dc02080670036010c03a918128a61ebc31a89bb12ca264c4ba86070da609fc1fe82451316104ca27875f067a270c11b918d22a2185431988dd11c2245c47e886110a24d1c1c883c9072a0dea31ad4530f1a0114a1b807100ce006c03a89bb12ca25d430386a70e821b4ca2c824513160f241ef944f0ebe100c195895b1272270c13d9395046e1e7448d891311fa248c41c88e112420b9431a86330f72133c32489a128b71b6c38454598082010ca2ac75125954606022943700ce006c03a8245289e514ca2a9180a8af1b6c28784eea3031ebc039835100ea0e94033801b048a0104021841312ca264c4c589c307fa08dc8c0545580e60d4403a83a500ce006c1228041008626ec4b2898b1386100c11b945523034604818835922a151564c58965138608dc033807500360914021945512b608448a95455807e010c14383b9059d1e663c68798a55f09fc957545393a251463b393a6a89f197c3b4943ca8370abc34d53d1a25208c418782e2a67b1b6c287870ca253197c36b87089e2b010401f80431e2944763cb9053a67a4f42448c8fd11213d2e020803f1e9618547aad05d1eaa063c8944f4b808200fc0229053223a063c7a553958b6a267a71ac3ad1c1f4e5442f4ddf8a76506a2aec55d0e7923be020803f095b383c6ef818f1c6912a635487490c0e1e4413f833b075a217c432892311fa234447786170d0a12b42548de4a89b01c40208043051a0d141868381038a4c5aa25c34f0e7943c63c8827f07ea0eb2813c92d26f13c5681390f1031e3c5246bc7670829212e46b88fd10950fa61f49164a8930fc41e35447807e010c190828305955116349870ca8874cec43252eda5da1c9aa20c6db0a1e1c1aa1fc32107e11ef636c87bca87b1b5c321543b8b464b22a1cc76b0b1a1e02a1bc60b286d237e46f890d111d50de3a786650c4950d647e88d6a8672b94a18c405186550be1fc8ad8a85b1b2c31847d792161f5c032481d913a078c435881ca7e301949f88212a85723544868918a85305b404254278ac6074aa12d40127fe1e12a11c8b10ffb243c3fe54218b2a02129ffc17727fd240648b89010e4d507e03287d71216210418c5409a8122002a0dd41b024a507645987f392221fcaa0dc4770b11079e40c81e6a833042409e541782de052aa0ac46509e14fee28b80849913326c5f9d3fb19122fcaa09d3fd1a45)) (q (ReplayFast.packedGroup 6 0x19242208640a993197432253738242068a322c6410c8a1a1c371937329920912a69c7cb0c6953463718640a99f080411354cd82420f6c2a2879d2997229c48e54c983fa189aa63c41f08c151b62d4947909ea51b448e54c58c6a4f3c1d754c38d5215e43a385270b4610c42a084b9110a2292147c5930cc21e02062c28f018a0c22a60c26b048952fe1028244a97b14ec83d54bb87b61e72a5cc74328f152de0ed914aa96b1ae43a987a4a967121424387808c4b19a431254b18f1e0ffc19d87b912022492a46c6b9291952be04a80d0a95b1d34a3484930f094dbe24c936ea95752943c054a9822a529e0b6814aa94b09dc33854a3844a19c2a50c2730749527e184830b05160922a4ec8430fb5526e14683c6a933046c1a780290319525e04a80d8a80b1aa4a025495844a0df2a49c6af0f395246218926283e710c42bc85270e8e07caa47c13f0ffa1f4aa46c753258d50563b5807f0b221e24a0a8784a91702549e15489812a034aa43c1150319521637394838ece1eeaa40c7611252249c9ea88ad121a155c32485770f1151fe373939aa8fb185ca3dc541114e2362a3cc5a928ef1ab43ca492389ea248aa39c27f28e551d625085b70b3d51ce1ea879d279e0ec2a38c0f701ad51be372939a83df04040f7546d8f9a17a2964c5a525914dbe3c6827f07aa4dbaa35cfad035a3e62a34c74d0f05519e13a8670a8bf00bc0a55453822a052aa23c7db10860c6a298c56d0ad614c40a5542d8a5a167aa0cc6a726f550563a78670a80b10c430b53ff8d4e1e729f4c6bd06594efe13f83b4a7531d9c9a7c6e50f754d16293888f911e22b42ab534381ea035a99ac27b11cd13a634884e8a623107c23252a5a54a237209bc163266904d609a8137261f00543e9530d88324932266c6d5099923ae24c88eaa6171b549a246758f1a19d204bc04f012d4b7618f945ea56f182ca0a515d80d64572251c01f09454abe3049404a5531e3495446258c161892951c761277d1f2635887c8a53b0f5495b529987f24b72491c6cd2531245e304929c91df1ccc47749118f224aba487c04928312436304942c921709cc9ff49098f224fa2483c16d07492416364934e8ae70a2c2b948ff87ea4d0a466c78f119923f60b9930c91f709bc98748f3811e4c2a46dc0fb26210ec63c883b08c2f181c30b41238072048a318c6090c61085601d8214842f00ec10b42138076084a21ac03d086910ce01e8432886f00f421b40ab806e02aa053c037014d02a601b80a8815b00dc056413f809204fa09ec0490279050602481408277012409d41278072049a05ec0470179030602380c0817f011c05f40c3808e030a11dc04b047508e60258238843300ec10c412580720492469c79125451136026844c88970134225444f809a113a3dac78f0f6918ce30486329013245c40448a1922e2282467c91711a5211649188449153248c46d489b924622a2439c8f310e520b6479882c904b23cc41247e391e61f8a3f6c8f30fd921ee479889a90f323cc43d4871921621c2415c90b1055200648588008feb242c3fa486d921621e2429c86d10a520d64368834902721b440948a7919e229a443c8cf110d204646788109017233c40548e791fa4ea246ac8fd11f5212648688489147243445148c3921a2352435c86b1185239643588e6917721ac45d489d90d6227243ec86b10f9230646088e49087230442148279182209a1a1c911068521be488886e802b243c00a48bd921e22f2414c90f10511c9e484872691e3241c39348ed920a1c9a422c8ff0e4d1a1647886848fbb23b43424343908a0d0a032c7dd00c91f6e3ed80648fab1f5403247d38fa601929b4c6c30c124da29c6c78f27190eb63c883ac876b1e441da43af8f220eba1d9c79107651e563c687948f3b1e343ce479b8f1a1e6a3dcc78f0f71186630386188c37181c30d52f78d624bda970c05525c14dd635b9374a2a3183c8a8541780a2505a9e1c04f278550f6306943ca7cf0a0c9f342f184ce0bc299bc265266d4ce60299338815f03ec05753738c164dca31cc0550c714dae143936aa71301449c453638da24d8a89bc265226d04a60208128a64709ac9915307811e4c1a122c0530489091e02982468493014c124424d80a60932232c05508c911a602a846888c70154231446180aa1182233c05508cd4a6e02a929a8497014c1254229808608a2059c03f016502c601f80b084131844104442b8c1e10aa097c041025d04ae020812a81ab013c06a40d9809e0362323c60d0c8d220e0208882829b01440a6414f80a2053a0a9c05102a50546028815081af013c06b40d1809e0342069c04f01a502d601f80b4825b0104096414b80a2052a098c0410261189e30586268c53182c31446458c1a1912321c60d0c8519063068640844f010c113422f808608ba115c043045508b6021822c8873011421c443d808a10f221dc045087510fe022843e8c57182c3155437809e514a9b8c6b3286d4a8635b94469e37014c9b847c5808a4a8204cc29f05363c6a00ac7c50029025e068809701321a6a8d3d1a70dde467aa32cd1f176e0c445b4442788ca183c213873ca8c71a5c14982910e7a518629785310065377e0b0803d1bbd4a76365863291271e3c36884d50f724a74449545381ee1374a29545f850603dc07e830726060b2a970c4db25c1) (q (ReplayFast.packedGroup 6 0x1ad4b2dc3e12a991c46a6987b08e1f1c44343870ea5471824951565986721d9442255f184ba57c2848c1392121595e0b68150915322a448956558a5a15aab29c21d2c01594622f87710ad5079e3eb81e6ac9f1aec166564d89321342a5ed267297a4a32b25d29f278959269ec892d26ad591e25084e6ac8b09b4195483f81ce0c5405387df107d590e081832aac834d5c33f83acac7f1b649cd563d91ce23b2b1dd4db0872107c2b546178c2e12e4b1cc88711b14b0621f848d258158de246843eac6b123421d56338cba1e1ab18c44926c6171c494889109a158be35986650c4e0dcc3c4562d872a15dc3c2562b8d8a1a8c27e86f0977b192418786f2974b1a845d28741177a1e52b14c2710ce14af620292bc976704e48494ba58d422ecc5de879b0f2a0f543a18ba4ac4f1cd41be4bb38d422ecc1e48bbd0f352ece5d98bbd8b6616d45de5601868a5802b12c1892c034b2c1be817302552ece350879b0f2a546c1ee873f0e262e445a186a10d8a0a1c99583f326ae24a446a96010c921bcc1878bb32c47089435d82c8ac0358041128bb2ac0358045d95621919e23dab0fc17903dd58762d683d50f35586e3998786ac330f545175617a6b61ec2a91c6bb2a4558562d287430f29238e490823711c6214c1c954bf8cc652fc3234117822e505ab09c66f003a021208cc5190a4603dc2784117822e0464acbc7790ee61cf20a2c02d004e0514acb56118222580ab07c14f2c1b046408b873cac17023407880b08fdf21f43f7560981e607140f656078a7658160848126aa5754ac338481d81da2074281560382e204aab00c6bb0c4d20a63fe8829027608e40d482d301a1187630e843aabff05dc07993b8abfb124429195fb8dfe1be434d55f98be21c32afbc7570c5557d643e880689df01e405844e989d213ba3edc7db10860c5aaf9c5e7251957c6025803b03f24fcc11d8829103e1f4c3298214abdf1244247808301020e943a88780abdb040c291556580fe5592af5c13b002208e2af4c33304e609d43c455e782ee07daaf2c48708cd578e0e387beabc301f40fb55df8dce103c3e052958dde4a529f9c03b0c9e192c9f955dd91f60b2aaedc115282d576607c915aabaf560c0958751022157560418332aba71a2c34c82c8aba31af43aa87acab9f096c01d804902b24ecaae6d3d511d9572e08d873cab9304240924827840208aa3fcc5f10b2d1f96132824480c3018402f80630426209c3fc87e52b8f048c00580a6ab8b158c0a755c3821e04aaae0c58d029d559eab38124ab7f188421d55bd811e02c2addc7710add56e604380bf01521fa63ef87e8ab6f048cab9813c8183021c06055b5811a03c406947b3a53e4b7c3d955b38f2256c4473886512521ecaad8c71b0e4656be9ab95ada56a0eb2ad5d4612b2e15ac0a492d6ab5309b411555a78e8616943cc53b9808a4ee2ad2c621087d568e20980cf08295686296856ea04b40d4812829d1db5567e38f83acab3b038406f9104ab3703b40718f9ea05300e401e803b2051566636d84ec9d6b3a8c733862f1d69230607a82f3012d19663ed88c10cb121ae4358806ab2f51842b754cd8e8a5332acac75b26f24d9c486531189024c42ac9c1f90425564615c8228ab1f563c1e583cd1451563e5aa83d7149d56361ed8a2885db0bb4a8652f987f609fc97c92fb0761562e3af9534ab134afc2f7558799ae13d46735585aa6a1014622558382ea04c2ac0c7cb0f3555fe2bc81212afb149c2a1557b81f202d2abcc16b02a155de07980d6aaeb048cab9c7f30ffd55c6370869aaadf03c405a556d8da61ee2ab5c12106bd55a61ee94938e86524aaa0c6a92a81559e3f187f6aacb01e4199434386861f52ab0d3b32ac1558e3698be2aac322dc2c2555f8d7a0f8c3d35403a80602aaaaec3ff1931556e35e87a6aab3082c216862aaaaf1b843b8845f0c81555610887490c31554e20288ccaaa3101c36987b6aa9f1d0c3cc554d8eaa1e9aaa5c74d0f09552633c879caa8f0a0c166554585060c22aa1c2830d355506218861aaa7f08941c15463868a518c995553d877a1cf2a9dc1db14cd54e69be869aaa6f210442c839ea92b1d5ca4a55358f2a1f2c3da553391422492a85c7bf0f821cd4a8555318ee21cf2a70c6e129c153263a794c8aa3b1d14357951caa5f2284455552d8ece1efaa95c7690c8d52ee3a294baaa531b449795527827211242ad552582d2052aa91c2250c4d54869b38920aa3f1d8c11b892127af4f5c1c8551d87b21e72664c3f719914cd636a9334aa370f6c3a28798aa33211448953b5a76a0782a8bc0bb0daa4e52a8ac91f0f390cc609c87650a4e0cc2a89c6990599544619e83aeaa1f05bc0a8550d84d2092aa85c693078d542603c8522aa0f0d141bf55058ede1f0a871d0e303563fa2a81c16b029553c62e286d1271a13d4a789394aa030894a7fc6bb0c5553f619d83b2a9f709f41d854f98dd21a6aa7bc5270a8153d61dc8414a53b0ffc94e54f3850e0f1aa78c1b10bdd53be1a2873ca9db24943e38794a9d71a9c3a08794a9d30a1c99554e7843a0b22a72c177010953263b494c8a9c7202c0d254e188be139aa6fc65d0f01537639e94db884610e2a6cc76d26ff1b7c3dd4559a6fe1562a6bc1f1225522963248780913710c435487470a4e1504452889f286a226c30b855729ab) (ReplayFast.packedGroup 6 0x25de1f2872b0e621af44be89dd137a5a6c27787852b06385439595c50e621af41f280cd12fa27744de969b09de1e142bb86490b42182c0908c070e8e25dc2c88c030a4e2ff49f9c6a9086251f24bbc60b0242301c4bb80850cde302c2918bfd1d3b13f42188e9c89df13bc010806b12ee24f40968e15024226aa277c2770efe02149928e1509de29748d3ce9f0a763ada72bce370a7638f2277ce45031e37b404784ee937b1af41f2897d13ba0334398868f0c16183439582970f065a64041824f04d209cc13796772d36148c7228e551d3e3afc30a89bd1a26344453181dd03be4fcc0fc91a71cad5a661f287310e56426a4bec3e50d7a01c44be96991c895a76194870cad33033435e83e52d323abc2ef8ebcad37182c307843aad3301c403d80fd02064adab48d3f909265a524eec9dd2d215a5e3ef80a6ad2b3adc75785e71c895a4e244843aacef0c9c13b8708ab8b1cac35e87a49c03010470049dd80e201cc0fb49b3924a26c695983ae90e7076c57a48698c161834037806d0ce1083e1fe88691221033643989dd057a0334b3b86bd07ca1cc434786970c1618341079469295a26c4338826b060a5a624d8c68f0c1a184438680fd01620234aa2824d2d25083e60282bd058226cc34786970c1a184414b95c5041e1c24337877f2d2e0924182420f8c1a34243058d07136a26c4685864b041e4fe4b46c0fd0a45083e305860d1d7e1dfca52846b2d1a39bc7188e491cea39dc1ff80ed041e05943eb9684ad1b5a5471d8e511d263aa4075968cad2b03bc7228e991caa3adcb46c3fd041e0594b40d49d062927761f2873113ba0334b3b83e50d7a5a34b4a89b72d015a564d9860b0c1a01ec95b832928ce341c6848d0b1762192c1fe8e96ad035a34b3b80cd13661a5c30686110d7a5a5cb4096952d331cc4a3480cd2cee09acb49568182f602141399680ad2f1cc430686110e5651743c282772d2b091cb49c60d1a122ec461f83fd046e3972b48c7310e5657148ad8784ad1b03341f287310c16183439586bd2d220c74b4656918d1e1a5c30582cb2d1f0e14182568d86425a0ea33909aad0309bc16549f981fa146a4eec08101060e94a5640cd87ca1cc434786950952033403b8083295a241c4fc89fb27f2139c4ee54b38cda1c1a9fcc7310e5612449fc49fb8e621caca5949f98e621cdc2c7856e93bb3af425489dd12d62ca44f9c5c7162925ae0c2896a93bb172c41cc5cd1abd12a6398868f0d2a1cdc3068051009e01544fd857509e227b441c89dc819b1ebc1f1841507ca182c30880cd095225fe137822a895312a435e869712fe0b2a4eac0fd2b7925fe01f808f12d706049b244a9819a1cac1f183e50e6209cc84d87af0c16183475994a4819b0fccb3b86bd0f5e0f8c1f283c90e621a5c305860d0c2251a43249681045619c4066803f13f227cc4bf92a105961b2c4b5870509522752b40c3e500fe298460281311c2a0484677567787c6324a066c72b0e621e14347860b0c1a19c475992b70e1a03f428d80850162164406684a29d670c842094e299d4a3acc2a78e28ab8b25f4af3552386421c227e1c27707493806087808f26c927d6305860d13d7020403f867092fb01ec07f80f9256d24ce03d81f690e7343c398868f0f7520e62e388388ff7124438281030a4118fe3a987ac8c7b1d5ca9140078092001c7cc44578d0e1a34184443790f222da02cc205069d015e35d92c6801305bcae240078c7e01347f180070f8a3f6a003c9f51f0e115c0268fe30c7a158c7f58ff10a9218fc0258fb50a7624cc003897d001210dc30983851f5e18541ac8ff30ef63f0a004c0510bba176c7d68fe702d60404042931f04ca3f0c1ac8fae800f14ec2a48009000e015c02c83510eaa049c4f587f70ff621cc45d84330b0616a42e985b91fdd27d631f87511105279620f843a88af01347f1863d0ac63fac7f885490c7e012c7da808308ae121c2418481260609247f98fe71fb63ebc01685db0c2a10dc29d8f871106580c3ab860113e910de004805700b2160c21b898390e622da31ec63f00963ed40268fe326463fcc4c18feb13ca0204041814f005a043431e824893cb260c7f5804d1fc6012c7da93231fe62794b41814e93cb18fc0268fe3005e00b408684650c7b3e1c0268fe300963ed431e87290ea21f143a796771fb63ebc29d861513c9260e0268fe300963ed49918ff30c7e05bc0a7810d0ea21f143be874f1f0e3f6c7e183851f5e0d6430a89828c7f012c7da804d1fc63804b40816f0ac612140a7802f2c1a18fc232568b84d61e22b44c4a109d95a1e2b385690e795a060258fb5009a3f8c70096810ace15a439e82052d0e09241358780ad0f01347f1804b2cf63ed2b40c04b1f6a01347f1967b2d015a1640c81e4ad03012c7da804d1fc64c8cb40968382da1e22b40c14f264600b43c4967f84d20922b3ec10d02d2053ab3dc63b0c7e1e02b3cc1fd044d3c86790838f1de159de115838504e2190ab3ac34b05220f1aa60c64729821902b39c62b04e24b1ab38c187029559be27e84f9177559b607994aeacd71c0c37e869a95832b042e685c1158d2b0656085c5178d59a634c82912732167ab33c0ff22b559962188616acc71d7c9ab566184de08bab21c3e92252597c1339642aabf1d34aaf565f8dae197c383544d8d661d3c332944cacbb)))) (q (q (ReplayFast.packedGroup 6 0xfe41d652a78c124a9c9bc4fc1835606bc7e054eda9da598abbec3492ef950760b0941caf830c84aa357bf87ca553233cc6730cf256bab4fc4cf2d3d4fb613993ecaf7b09b411342ed8ed20bb2bddc565029d0dde0b9813106ee5bd2bdcc0fd01695ede3b5814eaf6b0234ada86e901a15ece37494aeaf63152c2ed97af086e160abd7c54b098e112abd6c02d029d5eae024815b0fad5ea6041807d06561b7419a421583f20852bd3c74f0c4d5e9626581b901855e8e36d870b2f431a2c27655a5891a5692bcfc62104555e76131979b82ce1f5abccc6b70e155e5e07d80b4af2b03d4a5757938d261a642785791820207dab63c53d2d8d5e3e343869305915e362108438af171dac2ba57898202456abc3c0f701a94bc613a92f0af0b027404d869aaf07040429157818c6e137c231577f86b2085abbec34700655dee31b869a8fcb07f43f25779883e5b02bbbc0f70a355dd60c48032a7ef05ac9fb4983930610ca207c6e7081d5dce1a3834926f95dc617b80f5012d53de2d794f6aedf126425c576da6ba1bdabb5d4bb06725462bb4c72d0e661e12477c56d0ed623bc2b557678c1e183439b87310ad65d962418462aec705c40f6576181be5a12185c7e70ffa02fc005813a86070c2c34983028c7f1ae431f575f924a4acca8852bd8b9202ec7cb8fe90a9e3f82409d2bd102624b4979575b8b965d6a408c81103815d760799488aeb7554c95e8811902224aabacc7290e6a0dfababc1712b855d56015802f03192a266988a890b5e29ca698c5b50b6634c2b82c27f253135be6b78dc2a4e73fa493f84c924e55bce23a841d098e5c12ae4c1552b9121b6b7984c710d95d4e9d988b70b0d5d46b8f84e8ae9f10e4b8f842109cd5d3623096df08c9572e08e95caae9712cc0ce9749810e5d22499c07f12655d2606e80a885670acc34d5747883a5c6aba2c4c72e355d0e03f807b03d95d0601e847527655cfe2428084ae7b120c2708460ae7721d4227573982ee0e92b9bc1a903d95cd69d997339036078a168c0fd01610b1e163868d05a15cc61a88398ae5f57d4226572d82f2500a4c1c9830b055cae31d8248ae5325f4b93d40903c95c962438464ae47089c02b822aae4303e4058532d82464cb40f0571f883e120421c571d8916165ab7fc0e9096202a2436c899112e21b43ef96ff2e3711bc225571984ee0212b8bc39d2e2b2174402571384d20e92b88c1c302a15c3e04380dd017d5c3633286b30e115c2eb06814ca76307849d8839cae1312142305707822a053ab82c55308955c0e1389314ae031b943e056ff801e02a2b7ec10f2d995bee00c802101095be6100834eadef005c00f8084add35ba409556f5822204aa1bac37506ca1cf2b79c46f098e140aae3c7df2b8d5bc625b80a8addf01e403d836307495bb624781010a355bae210843aadd34ca408856e78ed61da4232436786ca08aa096c12d06ce0ddc39e56e5835e25f2b71c511229d5b8620f931108c25b7e3708642adbb0dc409440918122024c34d55bf891a56fab3cc2652cf15b6e0e894ae8157021c25880aaad3b1adcb4e5403807e03e4042450588ea038c25880872806141226ec4dd09c61a6ab6cc46d083a112c219886f10ed5b5e37287c2aba30f94ae856d5884610f2b69c6b328810bde17582f70d350aae2a7813c85470a8c33c82aaada3058429c941d824a50742c156cf84b60e241cc56cd82ea04aa975c07d25d5085e12881f9042d5b2e13b826f0c4d5b26ab98124800721e49d9800308955b1e0c996c583c64cb409252f182064bc2b61c03d08ee4ecab60c4890871033635e872b019a1e9a46ec2c9059e03ec05848cf8c32233c46e56bf812a4d92a19d433193a31241fb8b02a86750cc1fc83ff15b15af664996bb87f230fa705ce051c9639fc1ad8e0aad73037c6fd40ad896203a405656b786ae057c09156b582aa042409d40118022084ab59c35b2b255ac6078808d01a15abe021803f059d56a630586112b51578604095e09c1b05a4086812a881f103c3e14e05ad5e38341aa8e04ad5f0d5c1ac8e4ca7e307e49f856ad82e6570a6f2c0e501da3792b55c7d70faa1f84ae3c7f32b8d3776b558ddd031e3832b55c1912d555a8600f80690161395e39887370ad61a3c34a84e71c0638ec71c8e3d1cae5a847205133a2660922b55c1951b9d5aa6401813cad4f34a42188d5aad4b1c14a5256a391ce21941d956a1898e5a7e2a58d56ad3317d43d240cd819a1cac35e85b70f495a460b88130ab8b0ebc0d1880b10cd54ee09e94230b053a76087812e9d07296452e843114c538de6008c0708622ff26edc4892d3525fe305861112fd277601380b0937b185471b497d82ae04f24bbc7310e6e15ba302c0c909d913bea9d8afe819b0f9435e80cd12fa27744de96910c165a6c27789bb133e269c2188e9e89df25dc52e86bd07ca26f406695c50b4225f4395873113ba5a6c277878512ee18143378a670a46182c5318e9d14b118161f28a370c16298c3a483e3149e0cec3c8893d0c1a29942bb8605010a164452e8a5f0ec2149c422889f0a8210c452c49778d7a25f41f289dd137a5a6c277872b0e621e14ac18e1512ee3914600860b0c1a063cb4c8ddb0ce209c472a83591d05376e347860b0c2219bc386822b057a39541ac8ddaad33148c33787052b7a4adaa3ec2710595) (q (ReplayFast.packedGroup 6 0x129c16680b101fa1c3260acc17182962f62d79476b17750b4348939ab17358dc21f84890e1562de1dc9886b16b02947994c17984e13dc60b486b90d6173ac59c76f0e7962c6bce8f10b15f1ad43d24909a79e2422c56d05f249614f491a58ab86d21cf2c54c48909cd629e6a48dbb15424bdc61558a58b724aeac51c52d039e15bac50c04300820e0a1a0c2950d3505360b4814c867f033c181401586820cfc00a881f0425627eb1b843f09121c1a594d079251614ec93147278f1e1c9a4f9c6d326ad20e641c85cb13e520e641c8b28b12b1b4cc4a589d8d8a1a84a69589b82424082c4cc86331311c9e33d872712064f64c4cc9272c8119ee340867ab12f074c04a80d4b12b1b445e358939f9606cc88d53938dba4e4ac48d225242214ec82857c78dba5f1ac47c4870ad962362b7856d0a5e118ac45c26706552fde19d8bf6b113062c0c49364b08f5e14c2358878ede1efaaeac07d2ba962168a49079031e3dbac41d22b1f9606e486443bf877e1a6a32dc65b0e156206244843eaaeb04240aa9574a9835fd4a60549b8816526a320c6df0c81550e35e80cd2a8561fe245843eb0fb4ba4bb7587b8ede103a465c8d5119561e63a986b90c5561de02280430c5561d636e8418b0e708741655857867a1d0cc2b5871aefa1cf2c37c527305561b634087230759615e2939856b0d71634c34c76b2b412ef61218bbcb0cf15dc1ca8786ab831654ae058658e9e59cab0dc72d2c35618e2189230b0c310c4bb7585f8dd213b2c2ec7690c81616e39787350f0d616624c88e6a6df1ab436a936eb0af1d9433a482d80a601543234239847220b4401585584160822c29c2312f99241611b8904b0a307f4123584f8442608ac26d40d03c555d6aba813ab0971b1c379582b8c1260aa088c111025d512e01780312895612627b976eb08f572c0c6584589424e42c21c0c7020961062a088f1914e23c2c1fc6090d9a239ac1ec52d0e7960ee36688e8b0631b1cc1858398dd2128434d5837838e07b2c1ac6e909cd60cebe792e2b06313dc378582f8b623cc246ec225303e00ac46e582d87da589ac15c761120560a60998574b04f192431e57cd868e5f32c12c6df0eda190abe6c2852f991086141860b0d765404210981eb0470a2c1218208b043010c01f82c68c4f57dcc0e86268847108cc0e581faa0218f4c0ec48d08713536351869f1a9954fe3ab953e854f029435882a6b03701fc03c832a9e8b41347a2818f222d606635888e6b02f09cc1954fa9a11a06e47d458159f4642140dc9118b027066c0ce9116a1733eac84781b9228d3f267e090c71f1b06cc7c64fc1835e06ac7e44f8b9f16443484181b91f413e2e7e090b903663e2ac08d80d0336603e7fa901f03723ddac06cf0f1d8606e477554e987be53a29cbc6c7272d602e3b5856eb0135594bf55807812202c2c02c8dd011e0b3a210c4210d35600e210843cb0031974bffc7690c855f8eb3997e308715ff620497d6913b019444e8502aff716c40528f30aff31d3c32e94c92e3e18a2bfbc07d237702040f65069a37640dc29c91b89ea33d448348193032e3b72bfac05508ba00cabf9d137060a0c34bf8c26d2fbd5fbe18283030dd25222bf6d2972fd703fc0f657e984ea0cd2bf3c051009e074a9ccc73d2b96062c9cc53c3860a4f0c1865327a64e5f96a0b8574afc759cc041848d044e189abf0c6a5054d5f7e07a8334ace718acb398226afbb4f549bb53918dd24e42bedc6b70e195f6699d8850ac4f1ca4b1354e7850a539a5dec6e3060a2ef432157d7851a4caabeac0c909d10536086814cafa70c3c38757d18d4e1d0430c57cf8a6612942cf57cd843a0822b51c7912d455f2e3548607042209ec1eb88e9105e0aa23e1c7670f855f2636e828306421adc182838505914f469e883e8af8f0a0c35b869aa74718d43e59552a6431adc250932090231b4c2e680bb10221ee23d5c7ab0d164e8abcec08f01654f2635e82872791233e34f864b119e5e72a69d4d326ad4fee28a93faa7af1d8c11b93d72f394fae3b393eaaf3b192c490576186760f341d74135809204d2b09c66d2c254a9e3c792a6a9db1a84a7656c782ba5b1a4c1c47713055b160d89760acd30574b62486d81d221b2096c17302590a4e14996688007013400154bf8e6a52fa213c055084d23ae35188eaac931d7cb2456cf88fe5e72a7bc74329ed58c60ab96ce9027172c409562f8ea258ba0a2c073028954960869524ab631b44b1848e38ec6238a33dc67b2b6150560409414a56f1a2495b5379867a4de2b31c6c52cc55ede0b697b6af5f11c4bd753f780a24fdab70c4812dc10aae0ad82aa8157038c05556b384a25acab3bc6b72ced56e606e95b8abff09dcaff560782b6581aac6c3d92b190a3e3b4828eaa2f170ca8b57bb82de5eeabcfc2712f3d1876248861caf03121cbc0436784de0d9ab95c26b2e555f162458438addb17dcb76559384a2564a951c6cd2545030606e80c0aad316ccab4559184da5642acec0e32b39566e077959aaa531734a9449178eb6245a487c155121d24363ad890c91ff1e4447f48fd808223f246dc27311b55ed607897b4800f011c00349e589022792b4dc48b2d3554063ab9500a98f1204a6352e189064b8299bc1fd266d18e62408638a26f010c89b57c38dd2033c186564987f259249a3537984fa) (ReplayFast.packedGroup 6 0x60a29a3d7dd0ab54bb63c7833d25da4d1a27fc4ff0986039c37b59f38d3e16bc21899f3317967e636287b6a59313e4b0a88c725914dbe2da936eb3ef040c28e59f58caa20facf9d361309167c62dc92b8b3df16bca02942b0f3967b6325995ea65b057499659eb8ebe644acf4c6a12c29679e380869aa0a71b4c13f83fd07aa414cc6059e588b215d2cf1d8bd19a5678642d8398b3bf10343df59dd8d8e1b245e759dba6b64d5acecc08100fe675e3388788b3a31d3cce859d5a53e64bace9c6650e1d530e27a84992985674636c876727b9673e27e851eb39b06c47f759cb8dca139aa43c095290d672636285cb0eba1ec2ce3c4e7338b121423259c3812a06329eec6b30cca5c34a2486250e0e4f743c159c181fe0cd29c6c5cd27195c662489718b37f3fc40d590eab37b1284cb659bb8b625242a1dc4f50b7650eacdcc5bd336f1d749d659b5819e4e44972850b08c966ce090843120c966c694f93acb35f0a2cc1c490186721d2c48058d7819e1ba408080ff31ad0b9e133820305ce091226cc89109b14fc612893f0abd7200441595eab35b021c05e42bd857a5e5acd5c5990e7966a60a8814b0ed65832cd3c74d0f4966968ea903b0a76471abf1c02b00525f8acd1c2371a3966860528b6aaf6311c4bd854f9851a53e2ccfc7c919f16676be8942b29d5024e059956f2f72024c276599b830e1062c76c6dd05060c84c7659258dba0a0c19099250599666646a8864b1db63b41835677864e59dac60c7433181604e0c79812b32f143cacc57a581c65e920a2c06b0289196e359865ab25f1d74c9755418e8e55029bbc75b26ed62f63a198bca80b1d1ca024d4d8d4235329e4c3e3279157fe02795fe86cf08041b35995a62a021402784e8aed71d14bb55903b206658acc9d89701ea074acc8c6a932e941de83b9147203e0674787598f8b6e6636cc587a532161ca434887bab3171a1c34593e30f7524869ea89211a39108636e8420b313302468d97bf16c9661e2d79856b30b123c28d4d3f8f7e1f0439486870f4d19063b6864094e334fc2d985af14e134fe54d85b11a7d660e2d38a68b3031eec98e87beb2d30204cb4597f879e28dacbec5b7296965ee2d28cd8b2ef65dc2d985af14b165e62d385a314b165de66c85b114d161de35c9876910322042f45975886265aacb9c91b110a65aacb8c53720c965be03c851aa9c314b425092bb2ca217c4a70596d819e4b92c3ec49930f965ae27a976eb2d301e428e596783b644aacb2d3cf21e1658e19e83f7075d658636384f90de1657e36186f0b2bb240c3038d16b2b705bcb06814ab2b310b4324948cb2af302c5c88311169143c619e90f0ab6f0424adb5955a566654e13f83aca72f1a8c9cb59338ee264caca8c84f3131653e1428244aa471adc36e9522b29b0324082594b89f21bdaca4c4fd0d461bdaca3c6c50de12dd63518b74b0331b44c0c52d38b824b4ab26c4f52c99196e36b865ab28b1ab43538a74aa731b6ca9c553b82b654eac2cc6ad30b1650e3c886d304fe239a3aac7550f515566aac82a89a4f13e427e8d26b283168c2d38a76982313f4608593f80a2051c9fd57bf8d7a5efa3d5c5b70f55535e7a594d6b27b1ba4aa2593b85061b741908304a5b3029435892d8b2731b7418359378d6a4cf2a3ad47519cd64d62db8ceea5571704955593388be15d2c98c5c109f217a2c94c27d325164be36885c70f71645628785fe979b1b4c5e65913867a0fe433c863532266452c96d05120420654ade8ee8b2570a0c18359298d8a5922c93c68b0d221c22a71d4e310cd6496b058306b2475d542315921855a0aec34d4bcd8da22f32ae6c6092b9a2482c8fc5770c0161063038431308164762d985af14ed5c163699704ac9f0a1cb27445d8a5a1dc4a98845d0ad5646e05d85cd1fa10a9e13d8311054d51ce2d99472a7374e6c29686912fc316e42cf47d184fe0f440528311075a1f44bf059198e661eeac8bc3d514c1645633c94d2b227244c33f92df268d644613f9904b21f1ba4aa155318c1a54c2c86d2df1221642e9d087a486bf04841e6835eb2130cf41da53afa92e4ebac83c6b70e1164161d69903a79e1e72c80c5cb2a6963fe3508794ac4b0d14b1258fd8c0e5464a7558fb88b210aac7cc6c50da235b2322d2c72e3e191222ec34708ba4b8aa98c52d2a6163de1e89378b1eb09f4b24567784de5e3cb3b58a7b14e2e2ac79c02d0319535624c86f129aa1342c78c07b018e527ac6fc52d31bd054eb068152afbb5f744574bbd85162ef2c77c5b331c963b6b0582caaa934acc3e39549075963ae2d983d530ad63a6181826b293d639e0b6814eb1cb1b14a7658e387c24cac346965ab1c31e4413e981989326062c6fc77108be5944aed8574b1bb09ac12557218cf25312aaac08f2e41212e108955510960d824d9c6d107fe17344d987b8afa7029421886ab286a2214419940509860a9c32484f32fa556be1fe86d304fe56bac6dd7850319636606786e931af4e4434c8308b1ab4b7c468549381d65c9a474c6d5093223a2484c3d31212524ac69c0cf03a56346a048140b19f16cca8d58cd8d260b32c65c4f309a9631609098c4b1931acc96358c18b666302c63c6b70595631648c88a30a85630e35b82ccb0771824c1d53778d964ddac60c3d50f3162fe34f88e6982f0a1c9c986dd0642))) (q (ReplayFast.packedGroup 6 0x696ad3fc1db160569f64e98e00b4f71a3c344870cb3df1a9ccf751a7a34e3852d3cc22906de0b32d3bc26b048d69d603a8071065569ce43a844ab4e31834307856308c969be72386151cbd69b613186589c5b076c53549bd937a38b2617c60b0c1a30bad35c27113fa124ca954c2f985a192c6174e718d861b1c6bd4e099c1214ec7385a6984222daad33c60b0c1a699603e807b0ce1564e1cd88252b2568a6306860f3451698e305860d1a2e192c68e5a6197720c445b55a5f8dde39ead2ec60b0c220adcd2dc26d045169662f981f0b4af1e142499466ad7f0454b5f5a55892619c2d29c60b0c1a01ec289867093ff1b744ff5a5194d633e40908c0eb1431a343498708a8c71d44c509462a927524c4875a4f81ca05740c781e0b47b68f481081971dd168f60c99a3cb49b03fcc0b53ef891e4fbad25d17523b60a747b85a49a78a4d9c9bb5a3d833a3c42282d285252647648b992631ede3fbc94884cb0dde0a74282596da2924a142ef9290b23b339c6899a0719ad637e8a4928b0bce4a12c65d1d322de0a747b357a18d0e5e82c2ac6bb0cba5e9ab81c5e50bc64a02a70c48d2e9d52ee49188df254551d6336866f010950665aa80a5149d4fae394872d1a6949de9418fed099249da993cfe7099e49c296bd28724f613247f84d978ede14b469a4d79894268f26b6c4992b61356e242848f09cd353e9c8987132d9309e32f985c95530f6cb2049ff8d6e0c849f3870d016e632a4fec0432e05151e24280090ac600bc230452ba7d632642a389fd1a42061c29549fd9a4214b45548c27030e06240c589fd0b8a2bfa4fec9fd13fe36fc9b2874d0ed6353c39e4c279552061c6138b310b822c6a613c5c50b9a35b2554caa90b9a347c29694749553061c57f454799324facc998d210a8e309c55493269a6b014402a8574955317346228405155234d26a7c52900aa4b5a69ac52d031606243b5986b0b1a0144b38965500e605b422093650f0e1cf4324834b25ae5654bfa8d789553311439f84051a6a17345418a8f14ee5384c8e86ad26f62aa269ac73f080a17346a78d5b1a6a538435685b526f6365a6a7c4050b9a6474a5d8d2929c2353c39f874f2832352aa5dc73f080a1734356937b19ce538468c5327b2662bfa613cc2715fd4b5e1a592d70a51309e69085c50b9a27f44ff8d6d257606240c585a1153e4d949938c2707b6363409781210ed6637c68c8c45080a52ecc1e83c1077a4112a5dcc4506720f6c3a289ff13fa1cbcbf2874f088211646db80330d4e0a44a5d891b12324f54424937706c208c4c2a53278a5a1d443b594ee8a8f64cc9f58546a61f4c3c2e585c716354c3e59585cd1ac5151e690852b9a02172c57f45298e6a4c9a106ccd7317a33d2050c1213466247440581a70142028c0d189191146246ca1a87430d5a10c4cf79541299a151c12e847f041a14a42958165261d5f762d884312b3d213e3ad82372706100c494892727aa213cbee9376a7d754b49f5840d19314fae64c93a927d62bfab29d3650ea21cf4299965300654fae67385c30b923404685818929b214b49f59415a94e50540a559918bb64482454c8a91c1d64ce0c38c989023101c408573f8a96153c87549a7934e26ac0424091816202d435b8090ab7312cc26595b8a9c70154b9f47ad8d7a1eb2906c3d1014a538c90657d98b46664293fc5d3098a16ec27a851924fd53ee9e097d905c94bee29684a13266637a0dfd2fb037d48361e894faa09b4834826853b24410b8e36782e2b48f1b4c42f52a78d9609f435892a6b48b1abc1ee879cb4870fe4c2b5a418b664a42b25d64b122568fe2d880a501663db288bc5ad03b6445a79ec18f1e7968f637284f0b17f02947a052dda5ba146ac38c48308c94d363ae85cb0f71383e3b0934c8e471d4434a84a730e11c86293875d0e4d1c6e3ad87b88e2b181cc5f467792261e6a33ace0f0765130e39087150e361c8c33a44bb898619dc25d5a17b42e244aad6d8bd2856550242fc85f347a1c64ad65a3da6ae1c4c42f5a3b87f2598ab20c6a10c69510e3af964085c70fd4878823728860b8ad1cc2710451426614e9098a69b1b349a65a37894a10aad1ac74b02420d82d19c5b50d5a52ead18d29f26b154fe1ef83452a7e5ab4a4a5a2f811e00cad16c09503a548f63a8804300820e02905c5df2479412e825853d241560a63039828a7e3012c9f84797a79e1e5ad15c5b5199968a62438462b44f1b3c31845eb8b4e076c2f55a078d5250142d19a06af831adcbe05a1bb4365012d12c3d514d551ce1fd9472b4471c1c38481030a3568868e3861522b1687e07a82ef31155d760e2975cb2671b8422f9933039a13c2d0ec405188d68661fe9a18a99710c4c5e94cb29ed686ea1598bcb433100c6195a17a53e4e0ad0acac327062b72d09c6db09cd68460528f6eb41f101c2018a0cb41b637c5794b9b880a2e6accbc4a1332d682e0528ef8b41333342da8a5cb40f58e4cba557d8af255f2d01c5af2ad2680c48d591387a6644ad02c0fb2b79680e1ee97d2ab3f02947ac47b78f6e1ed433f959e89cb1a64272830cb40310c4c3e582988621aa42d19828b3f710b429399faaaa324a4aa859ff8d6e5e3c38659fd8e5a1ca42ba59f189420734ccb99f0b3f715e42a0582989ea61f2412c82510b55f9639687292fca15aabeec3930882) (q (ReplayFast.packedGroup 6 0x5fa5e7cc490d5610ec39c923d179e0fd42008b03193a274c0bf4bcf97721aac1f9868f0d2e18345e79303060a6a041908e6e979f10ec39c872b07021aac1f9868f0d2e2f3c0298e611cd20c225e7c43b0e721cac1c086ab07e61a3c34b830d11f3013c73447fb98921aac1f9843b0e621a3c34b87390c16184439580cd179e32741fa88f9247a274c5dc8783185e68e4182830d0702381407a87fa91f31844066860b045a23e43554bcf8c22033430586ab07e6638c11688f98e56312421d8731140e1e0c3248e4b1ca60e1c6178e468ff71cc439587830f0a05d4a3a46ab98921fec5dc8e090d5623e44e98e6f0d120c847308bcf0e621cac21d87830f0a697439c961302ea0e041f84e6f887639b6398860b0c1a1cacd2b87829cc31834308826704913826704868f0d2e39841838e5f985e397a730ce091cde39b4b528e609cdf38247368e61077223e2736c6491cbd382e34b868f0c1a4c0c7054e69808218443078095021e00ca733c3b907d539863478697060a30bc74b4e5f88761cc439587829cbb0cf470fc27d320938263fd8bb88d5723e406686ab07c2382470f84131c5e0cb47374e1f9c1223e435583e1019a0f2421d87310c16183468e8d1716d63274690876304fa0cf41d6886527aa4da41188e1f1c0a51a270fc68f0d2e382e18296a5060d382647c86ab07c2033421d87310e72182c308872b0f0652b43c2866f347230bc1c081752d9a5bec5e784131d313816d3397e89beb05e42f9933090971a2439587a48d57033430588f9079210ec3988c0f0672345c5b587490d5651a43249a51109530be3068611130f09ac12448f98ff6382447c89871d09281e6079a691a2d261e21d87390e56261c70f8a0706fe073ca924c2d902a0782503ca07181d261e503843b1cfe1ce4305860d0c221cac024838b02b2396c124824d05fa4c04981824f04d637d4736837d1d1603844c38c2d185e1934a0f4a07887618343088351140e396c124930300fe04c47054a07887639fc1a8860b0c220e2c70f8115140e01fc0b4822b1c09281e0e7814a91f323e44b880cd181e2dac1eb8a6a92e3303c69183db14d523e670487fb08761a5c39c860b0d121844395837d06fe082c5dc8d1712e21924d1c80cd1a461a9cd3e97d1059a5f04461830f1a4223e436186f292e310ec39c872b06fe1cc421d872b2dfa1e1a3fdc60d0c220b4c12687fb082625c472e47fb8c1a1844169824d13a627443fd817f0832397221dc43b140e1cc4395969b0f01393e0408083074938bed308d209c3705dc1d2807b2bcd2ac65588e389c13183468e4e0782ee4cc2558ce2f0c5e390a550ce1b1d7d282e5058a93156216945504a0b941636442d98dc2941716b42d38d9c940f282c7038e0908761cc4347860b0d12183430887070e1257bc139810334ba092472f817b140e69bc68e862f1c9e2744a714e5f8876517272ac54f2ea5393e74d86151c9d282e21d87310e561e040bd8e071c1210ec398868f0d121834308860f0e561c1c38487a72bde09cc08182492df65bdc00e803329c6282c70dce690c5e3a9a704ce0734c63482703c43b1d7d277e75f8e9f0c2a39520bfc17f03064d924b8c7fb177110ee13b843b13ea0e944b88e1b06e6277a4f8cc9d344a348a4efc72b0d121e9c74786970d12348cd3e8a6b059e0f745b5498f8e8e67ba4b8c43b10d2699c13b89f527720e941b8877f1c0d25be7048e7688771dfc21d896f12e21cc434786950e6e1834028804f00aa282c275857113be4f2c4f849718c1a184413b82491cd225c44c78e1b8c161dfc30796351c0f469c67c498f887619b413b9325064a2ee24b8c60d0ff7668c624443b8cda1fec3bf860d0c2209dc124868f0c161a24307870d267a145c21d9a29260a25c4992898f1c0e386c11b9a849c37182c307866d0ff61a3c21d82770d121c3428b860d0c2209243bf933d34524c144b89325234e3662703c60b0c1e19b43fd868f087609dc344870d0a2e183430882490efe4cf4d14930512e24c94d44498f9cce397c703853b19f125c63068051131e282c4b88977046e27c47338e1b0a9e3982982c7fb0d1e09dc344870d0a2e1a5c306861104920c14183933d260a5a960e88414a60b1024a444bcf8d1e1a5c3448325060e03dc38647fb8ff6343a4b7c60b0c1a5a923fdc96f0efe1834308827704921a3c34b860b179e0c1418680f50ff64c14b4a96a589225a923fdc68f0d2e0c3418297c30ff60714b4a4bcf92de1a5c347860d0c2209dc1248bcf34f61c1418380f735061dfc75b8e450bba3af2d41c1cb260969ee5e7877f2d2a69ec0bb81c703e92f3e3bf860d0e62182ca529a672bde5a540e39304931b32741fa8c4892df343cd4383a30efe1834308827704921924305868912de2f3cb4a8e69092252943829a83190a263c4c68c6d010a3c546309a0718a92f3e347860b0d121834d4594a5179e1c3408095e6979f182c30694a507461a24d2680ff019a274cb09496fb50e0e8c3bf896f17b225c45e7969517d66a2e03e95e697d709dc398860b0c1a1caca52942534f52f3e4b8896f0c162fac13b86490d1218349788491294a021478a8bcf340e2f0ad43c60f0c1658d43bf860d0c2209dc12483a502e639a4d439a833513469c5ec5a878efe183c3059635350b469c6365a838c1a668ad40c60b0c22) (ReplayFast.packedGroup 6 0xfa45024e018672388a6ebc7cb31fd34ee362840529d926b621885af1c8d1ede96f929f0b8a0ffc3db459d935a38042ce8dd72542378470e898b138e264c4e59a3b128b1f2c4a249ad8b3a38041f28d3a928b62f44cf459d9c021d446f08e1d12b6262c732894513961abc739899328b20d141e489390b66167420293a30b964dec4d69531138539ce3af9912928b256c7008df3132625141e88938928b38044c58df313260cf470e83f91bc239944ad98f50e421b1436889ad128a271c9e989a09ccb1d1c3a189bb1b4e272a4a2ce1d0d96369c6f08a0513b239944a24e118e6a1d4435a865f1c2251a2732c03f008a10c40528f5c9cbb1b143794e198d6a669a700cde11c3a01cc0388043008a01d403b89750e96380472e89bb1b4e4dc43a786290c5619744e589c7066a1a1c346899f138616bc6e583f31c31397671d895a9c0325d470089bb1cba267a700c043008a380272ecde10082011421889391cb704848324e5187f20f4c72e4e47aa3a50ac9564e438d624eea71fc7690cbe1e0271ec74128f138ee108807300e20104021807500ee269c49c8121205938e63af92ec9c630c2499c83029c4f0124a474e238c0e503a70fc6a10f353876a4289d09c2f16fc8484deb8d4237aa708c3630f4d38063a794fe9be70f84a2c4df18ede56826f5c5bb2591379622493409bc301cc038807500ee269a6ebc3df28b137563578e1e9ba31d1c9f94dcf88c615d2484c5af1211372e350937a9b4f1d4cc3b4d3b85061af4b5749519a76254c2e389509a77172c2e689da95630b6c18a49efa672551412249bd977225be1ff8ba291f3038cba048298ec65732226c6a92cc902be05792590992494a057c4cf0996494202dc05b01b656f2051cddb085a469a02dcded01ce113402d89771cd220a47398e1d01ce39dc2a780dd1be623e407380dd1be602bc71880db1bb610b44b78a8701465b640e284c5291120a602d844d1d3e517202dc44d00b637b407380dd01d202bc06d8e3b1c4637ec73a8e5b1cca26f4740838b1d52388c3988737105126f672d8e651d52388c398873735063a4c1c788299d5a15bc2a68c3c889b37b40748eaf01b6016c8ad8ded01ce03740578df11c624c140578e9f1cb62ac47218e39009e385c24780db1bb610b439887370c16183472085750aa6369c4f789bd27da09b4503817527dd016e6f680e701ba03a40578ddb0c1a016c22688290bee39a42f88e171be238c471c8e3f1c823a7c72d8553096e2ac469d482981d23aba226ceaf0e621cdc2fb8df1260a15d202dc7310e6e15bc6f680e701ba02bc6ed88291b96113402d8e170bea38846e78e26889b376c3068e3d1bfa39dc2fa8e9f1cb638847588eb5096e34ea02dc5d301ce0374057805b00be376c305860d1ba237c47188e391d3e396c20e854f1562113469d8da710ea10c445885829ba3376c2fa8e211b9e3aea6e5c8291bda037407480af0d1e1a5471d8dfb038a139c6e54dcf896e14dc6974dcb81b65222414c60d0c1e1aaeb92945c815f017c07280df0d5602bc6f28dcb1d3e396c6f58dd7260a378431788291ba2376c9828de1083a23e46e78de9035e154cb97890e9053039405786ab1bca3a7c6f580df1b96396c6eb93051bc218bc414804f2d7d20a66ed860b0c1a010c50286151ba902be35580ed13aa3a5c057804f1cb63a1c73288290c22182cac88e511c023844b5982972f2d20a607689d50c221aac30595911ca23a5c72d8e6503f2013c01f808d26ca041c06d881f1d36388c4148e471d2520a602d805d01b60e3c414530589c23a9a75bc7370d2a167a753c60d0c1e5d9274fc4912609376620e844a847308e409d46ab81d603b43558dd91cea39ae04682d092ff093c130826304ba25fc7354e4988de4eca4bfc6970c161a243088e4934f225fa546c0f51c8d29f65438a8d089229f2504c47b0a0628242c14dd981d603946ec4e9781da5ae26edce9f1bb65a6c398868f0d2a1cdc30589e50ad6139c7538eaf1d6e3af42638e969bb7376c74f53cb82aa56da9dcc68f0d2a13b23f1c7e3014d4da608081eca60b182c3069304a64b11c4bcd53058e0a519a91ec3d30f3915162938544a2671bb43384f1b81f205e40f64ea59d7e697c7574ea380d607da74bc54b19bd38a62fb97889c4b3a5c75684c91d4938867148e250a9615347104e259d46154c7124ea182d65c4274dc051022a397a74bc4cb099e3a823f4c7e9014d3a3e2429a709d171cc439b857180a201542b8495f871e257a742c5d9032e055c0f14e7f82e25e42737c07f2b8539a6306860f30e12e0e5c180a51a7139860e381f09cbf1844307803f345d396e13382ef1e35394e40c885902be096c1ac839e9c9b0b2c1f34e4b8d52185a723c2f32db538260bb98369c0b03cc98b4c2faf561faa5e7c1772fd5209607681e284270e6c4128212940f1ce43959a5d06fe56a24b8c2c12add02be04680ae8ff70fe45d146ab81be03ac6f9443b9cbe1aac1f98e0508762ee45e787fb18921a3c34b8739060a2c0c1fb8c9d078e50fc737443b9c0a2f3c35583f3177210ec34786970c1a4c0cad4830488771fec5e7897118921aac34b860b0d121834308843b070e30bc7268e5b2266281a617cbcf185e1fec1f5443b8ff62f3c4b88c2f08760fac73f4e0598921aac1fa840116063274617c9d313a2))))) (q (q (q (ReplayFast.packedGroup 6 0x124c13a9400824704240914e8185725e5a724c0ed1c9139de0dc81550212154c4cb96a88083176c0204e659cca2c02731ce632256452c0de8fac9ccb2b941e98ab29cc7398c92681b11fe1398e0da81b31fa5394e7298b030b8633aa729c5c50b822bca4ccc99907ba0f6c5a44e3bb42e51da711c3d532c538763a5957e9bf30054c444da7a1d23fbc0d59148984f06c40db908a95c3094ca4e8ab093b30154028852d2f15274686d84c921bd272e05d939c8f9767a43e599b8938f005414897749387005436e93030ed2197ca919679226e1d449ee49bb82ea255c4d3c76b0b2d0e063a883809343502c2c3499f802a5c624cdc15f031e394c0894999ab1a28da4cbc7ed10f202fc007844a85570424155499382be0d641cc498b8366078a4c4c03701ba1f4a069c4e101a525d620d84388c6318c446fc8df09a1259600a87330f025da413b94e492c300549788705252d256e23a847d24a9255e0ba95d692970054c44983c928b1b1c46a889109ee535249cc4990d8e134249ac0950945241e12a838b073b0e74b8a8140854b1a9413d831105490f2e1e5827d0676244c96f83b291d341440c78f488f2f1d441ef837c8c830644b5b459d802a1cd439d8d3531f600ca269cb3315c20fe4575442582da0d6e48387513351052e0e794a880ef056c09e407589fa13dc6544073802a02149f682750f0501c600a810325e24fb43c140458d661994bd3404388c25d34232863709d901060b0854d0372161ca11890e807f1094b92401d802a0144a14401b8ac60024017846480330e24b5a40178d0e1a4c1674015803200542ce8017003627444b2898b067a0fd400e839527ae53644e1401d802e16744b2801d1316251400c804100860dec1e4879721e1006e00a89d128a2271a00bc0171325006600b801d0ea21674038803f0036010c0228075003225844cc95f70c52540435982451312265c4ab832f13360c4432e8935192e029411b8f1c8033007402280192a0226ea00cc01d0086011400c95f7137500664ad894507a6007400b8751008601144dd86290d66197461389c6802f00544e8801d0ea2010402192cb07be16741ad8017081a4e2c4b2807712b5005e1ad80730032052c00e80710ea2010402192cb03da005c2ce80d100ea006c12283df007e25944ad89391316252c18889c707d2267c4e180a5046e3b1477f81ab1dd90d6e00e859d0ea2010402192cb07be69d40398071002e0b5c06881ed2752259449c894b134202ec7cf8041007e3b1c0c78f7a85af1d9ccef401d803a267a16ac745079e644200ec9cb1342007470e40778622271a00ec9a7128a13dc351807100ee00744e5851d12ea010402180450f1a1d1416a86350f2a0b5c25b916906b6418216bc041007e010c771835b1e2d0b5627b86a30daa12640388077003a272c28e89d9002e167406a801b00ea246c489889111aa1bdc378864905ae134c6fc844111d2190416a82471f610b5e27b86a30b3a006c03a82d705b623a41228e62940b1d14c7f49cb802a4ea44e849a7938e007600e8974928b25144e5401d928a272c02293711376267c4a2801d0d6e01cc038807500ee388c4d34945928a167403880750e9a136c3d386bd065e25944ad89c70622251401f804313cf46c479982a122b125164ec94d9128a27646d3807500ee28124a2c9e70b3a0f94d3a89d9128a271c4f389d907ca38ec1f083c9184f16744b2895b0622309a71dc59d003601d412298249be71e9435e83e6984f16744b289c31326262c171c27f05c5279e4ec87670e9a01d484d8da700ee279c502d4510ce1279ea6c89d9802a27424c2c27b04220f5c15449818d6a25ee2db99a692f308dc70740af815e3f5c7ec84c71fa9251635a86d90e1124be36d850f2c8d126e81b8f29031e440a00ace1d1cca387400a849b138e1674038807506661b4c3d7803f008625144ad8311125e37cc4c9898b082663d49e39154925f369c4dd859d00e201d41998043125e25d24a2ce1d002a126c2ce807100ea0ccc369803f00861af4c10936b05960f244c982792c92262a319c4b3238100564a289cb002a0f2426d4015802a387436989790c6625d24bccda7137638ec00a4955867656ba497c21122b118ce73b83e1132663d44c54015802a25144e584db8d6a12763a687a6802b251400a89ca893725144e542af8242407201ac359207500564ad83e3132601dc35a895b0e9a669c26d89551b4e0f2401f8043055e0b2cc5086491c3a0ff4369827f0f66234400d80750b3a091c61380150eb628144ec940513cd005670e83fd0da609fcad987b311a200d44f995af12521c6419d93d512f224bc4c08985093a126c30c863304660052157ce1d04fe0ff403b86b50e9a669c26d80cd1b4e0f2436982af12f61b6c34d8c27092e56ca4bdce1d04fe0ff46d386d3184e56cc74095af067625e424c897a9d031d6c4e14c27803601d42ce82471c3a309c19d95af0eb6281435489d8984f25e4354898089b71b5c32f91290ed20fa4613965f055e1e0489f85f109b6688a4aac3c91c3a1b4c1f283e112ae09fcb2489549cef1ad4aa64e758e8663ba6f0c3fd1bc139ce3ae85bd0e213996201898a9c8f1b5c6134de184fe691a42fc3d310bd25166f089451315388e4d6895a928b16744a289649c3b16744b24945928a4e0a502c04526e2) (ReplayFast.packedGroup 6 0x3f9c29d969e80eb01d465184f9193d3d0e14e8f42acdb033c22b566598b60fe46b8564799060fdc6624b4b8ed62d2a5c7c5df0bba4a025a5d88f0f012ae655c8b8f080e2b3255cc403080a2ae25a0cb4108062d2a59fcb3f2c8d2e9e5d38cc519060fd45f34ba7acca2e9c2018c34accb0ff41fc8b989acf1d7c1c84b738622350c1718c4e96db02dc44941bf8b7e04e40df48d196da2dcc9518b6e9073170c2df8d668e93185c58f8b330b762cba30bc8390b8a17042de8b12875b1d2419d86a9280a10c4468861725be1a0c1d6501588624052b29c08300fe165a470d40511c22342b24c61508f2196217dc2fb286e1a6ab23cb5307ea2d1a59fc3fd07f22cfab1cc75d2a6958b636d9688ab1313f4ac456258c92619ab09c745079e67aab00c3cd12a957be2e299f8a08b457c8ef835920893cf679e9044abd70d1c11455d7840e1a6aae6c52d316556de2878600ab5f09fc1fe83b0a59f1ba496755ab894a1c8aac8d75f3475563603c83a4aaff06447885163a09e0d648b14edda026065476e5541848a09a41358782910f221c25c547b886251ecaa0550981025422ab6d0e109623beaab5c27104ee0e02aacc6a309fa657aaa6d3711a2d54e61fa82d486ab0a6c1aa8b48aa630a0cca7551d81fa601aa04c38903ca5024964550d82b6161ca118076aa0f182422488ea8ff768643fd8b92968b2d145b680bb156953be66b8311175153b6305874f0e7908e635d97a68017094caf587eb017a002c0068238a9cb05d4b8e54e3835a0e240a054d58996030aa66c0dd309a4182a60c3fd2ad952b6136837ca93b2404492548f8ed219743a78782a8f3120c2709776a8ef1c6c67954758e9a197c894965f105a51a43c0848f02f601c2634d9f9119a31a2a39c7691c8e197c22087810aee155a38dc6cb0e3550f644f88470e9604841af962d0a854d864f296d530fe15aa962c26530a1181628986049e574b14b874dcb84ea099ca1e49cf8922148a4e4c0a5110a20ccaac84ba919717a446586f091e338743a588f0938b199438348f18a4e23c24e0c037007a4d824dcc76b0b1a51224cec7670f092646332863c92e703f428e4959811e0632498c26f07491f263e489c1133a24c449b85b3134924c649b83c9007a376c1ed83d507ba24c44d28973132225643a1834529d2062c1f981891d62061ca1f821d0ece3cac4e784191b965f1c4e2499d8f9200dc01c89a5126e1d0c2d9899d0d5a1e7448e880b034d186e353861b26c91f264e487c912b225ee35e897a8f9326943a6803b133a16dca5a87a913720f243e48936a8d71b74b8654638d6e4dd4a2c9440897b00dc01e84990d4613dc25e542b83d207ac0425367a5464d9c9b152af8d9611242e392ae8ab3172c09c85592855518633296d2a64b100c992545d8ed65952a15c5cb25e54d8627e84baa55b58e4956461ba85600ec01e87410c3513069b084c0a7df0e2caba435b82da07241ad4015802a4fba0bfc01502fd2fae00a8beaa8b30054a3a543f802a594a391c0150e4550a600a94e2a84b0054c19540f802a67429eec01527b9502e00a9994a8030054a9c53ff802a64fa9fdc0152981117600a845ca5c7005497153f7802a5fd29ccc01527314fce00a93faa7e300549fb53ed802a5dca9edc0152ef94f5e00a9774a6fb00549f6536d802a5b8a149c01505254bc600a92f092d700544b5531f802a56aa98ac01528c14ade00a92b6885300542145059802a41628a7c015229d473e00a9424a3870054a00490b802a242a798c01526f93cae00a936c91af005498f465b802a4c52019c0150065021600a808487875d5c1e146338cb618cc8e784b1238518ce25b86328cb73cc479684af1e550f0e0e388d701e603fc32d87670ed24dec20a841907860ee4a2a9303060d196e0e3865b07724e9c20a465b91ae03e407f810101e6071c9bd93d708321054be083c328aa0c1c89b865b26054f5e0e3937b0f75235ea2881c711ae10547048fd891af1d440e39317077207c40f6859511ae1e129e9c5b533394c9611b932486370564a9b831aa78f0a7491e53bbb4721e229d1c2cd05120a1c0c6539d9e920a748b2537b8db261d29b2c74127fd4d060e7986aa64b383c9b3992ea60b092ca86968a82a71cdc399872d02a5425e0f49096a5db14cc2968468a57f1b443ae85bb0f624afca1d42478dce1b7c12352cb802a123c9ed41b1a8d606dc0d89092a593056409d4e49809a3922020c47b0081270e4e187e4956303845584e518d5e394216ac33b05a93a160728e84a54301349925255868a518a294c73b0a5148f601d93f0a3831aa4c3051a78d6e63b28b4c6b732493b163a08ec4a2ab1d0ca394e1d8b4e38724e3c09b138d24e627b893891f3011c47c496f880e25ba89fc6af24792aa63a28aa8a2071694cc144e58dd213921afc74b06bd048e0aa812281a703dc0694dd988da37623cbc3450f2d006e242801aa1bf01f4d2950db8a5e63ea848c6c533b9418606e99ac9fb31d44a834fd78ea253ba1bec75106f90e0e3a8838286ff1d441bf4fd5838a59b27bdc17302ea1e22794c7472fa53c763a398409ddb1e34bb54ec58f1a63f246ec6bb11b93aee3c698589d6b1e3cc0c4eb18ea25892756c40732350d7e19d835e8eaf1d2cab546278eae189a754c7512c013a5e2d994cc9d271a8cc244e87802a)) (q (ReplayFast.packedGroup 6 0x1f9c06050a1809a012c8504f898096011c7c450d980a6099c0424bc7a20e3eec0d590ae836306c47e9912b035643525c7cb8f178d3e768978f9d21561f520afc15f02ba055484150aba1b242aab6cc04f2db13ebe02980848c2b3f6c7e58ff30c2a3ebac7dc38b073563bec77928908e649c2c77c47d08de49f2972c26d04e60dea7cfcf9f01ca03b47964f9f9e0203a48824f319e624b92763cec71f3e037478058edb1da63ecc7758fd89fa13e458258d5b1aa3e9ac7dc0e901c63b0ac77cf0b01ba3e9ac76c0e501da037c76644eb884e13aa845d08b037244f2c6acc27224162ce7f381ab21c162ae0b181571ff5567692585e52481566eace959b1f6d62a657283f916056266136827307013b1e07280df1d8d623e64b8c8d25463242c44c5e523a561deb8c87b8a9df1b14ca3971933b54006a778b589f03406480081ab1f0161d60658104b0cf53b4338495d92ce0c444ae566f8dc620b2ae4c15d2b9154de27b8ce0862b097ca9b8314953f1bb4b378a9f177d61860708fa6b0b361645ac84f716b56166376831129de13dc5d5448180aa1204042577faee64c0c1c1571582ba07827c8c0471f215bc607080e71d851fa63f4970ead33042409f40d5881e0352b45c16d2e0d564e0759592ac6343b40d58ff2abd306cc0d59006ab9305840aa908c985b02fc3f38c2ca007055c0b29002ab2703847d6540d96c20c445d853c781ee61327bcc2d905ba3de2997c1cf27114b1e3fd8bb8a4eb1aec8d4c74f258d461602480390fa645ee3fe85970a92243a8bbc90f2ae657221b6c75106da1cf2311c623087d3e7602580471f39443e887917704c2094c8c25177a21e45dc12b91a8a21f0954131825f22f543f68c382532355436612b826321f142ae87e8255221d21560fe932e817b0784a0680bc8277099c122401184b60e24b18885510ae1ff44108011027542a60aa838900325c541cc45598eba156284ec34d0a51002e16d800a9cef133c73b4eff959e30140ed8a369dfb3bfc76a8eeb1e063bf40aa838b04aa0d64ac9507f9fea41fc841977f2101241e0ac89069ff34bac8ad41cb839655da777c46f098e39da708d0ab21523bbc44b8ff891f71a1ca4148978a7a12dc0ce8a6e8cb71c0435e8334886f133c44b44238ece1d3470885d32752616420787bb274e07ac0f486870d1e1b7c3df87a50f4e5a64b0881cb039217cc3c28781260a57a447d82771f86196c1a897bf06c615b4abd873d08465a2c9ce862b0ce211ac84e843724ae3f6c7ae906521b2225c933509d9ed63fac83a90e524ea225c9464437886e42bc804909d1df642940778161278d10de0ad98610a9e5bc421b8dd8b0c347347b0916d233603bc9e358599c221d9c3a6998d0be64e9ca4194d90f0a1e04343868f02ee4c5c3d3807d2dde699439e94db11f618aaaf1d5e330b23dbc2578f5cb0b312c42599262abc749747b384b725094e7696b84cb098e3f8a708c7672bc607c24f3c25b04be456204cc9e701324e721aad1d322de47d41aa921e94930e041f348c3af7e299c39a872f09b60d8c3c1864928a2136c1e4969f008a3844c129833066e61645268a49148e2904521875b280a230cc4c585989b60f24b4f8045304a28a45318a5914ba29aca0298d526f15a7e39a87390e760dd41b497bf25ea5a7a26cc2370b92112426c5833868a60cc5275851947e0fd45175833b0661cd4c288a3f07ea103c5175851947e0fe4535584d8912148ac24c7350e5e1e0c334866b010961063ae8a44b06f0fdc5265833b04a283c1fb8a3eb04b0d145275821b46e00ca9eec74f27b960662c68600afeb1a8c46a88850972656437848ff993623fc62354758ed251d2bf4c5fd0bf25f4e0bb8101133d5486141860b0d761a6aa7dd97714b9217e13e885ea8874b7c94f833d07f2510a9e0c75131552146a90938289b302ec36a93c129f6214434184d8ade3056c2a78586802b013c00a489781ba39da000c4af08ea03a42818899112e21c43ef80012de15ebe0ff8226add7025404d8308ad5700e4b5555f58a9e5ebcafa96e4891b040c38284910a390bc60fe82f1091a188489b96eb32415f4608496e4af5705e42cb557d8a4e5ae2a99c5a7337254ccabe451f8af266e42de851eaf3715e4cdc85bd339d5e2ebb092b526995a96ac196a4aefb0ff43e857758eba172c41856b98b623742a93c5270eca549a5a0c6e92d712cfe59f8b40aee70814124576b948229ec1fc8a50ae5f0fd4526571da1d60e248fc57198ebe1d6c3ae8c72ac8f13f4b23571187ea0ff462a56fb8c12321a5a0cb4116ad5b8e18882e2a8175f54a0556d981ea0212b69c5ab03b64832b5fc05304d60212b5cc0cf293d5ade0ed92f8ad671da43c256af93ca62a421f56a9925267e276ecedd23015a96088812902621da4cec55f3840208b2956d7d908624ab2a55c27d32112f2e36486c70d862f2a229c76b08be114ca5551138336065480f50138a22142c0424f3d8d161a1c027805509e13b763b5856d16961e0422f94a497c72f8c78391130336404a5f1cf3d03223b725e3d5f3250d2a7e5f184f7178d2a0e27e84f515052a0654f8a7309ee2a02b4fc735068e68e4a34564789ee2de2827cf47209e063c88c44d389a60ffcb23569b8ed219c2907d20f209e14ec9114615854218545b1568ba0e249749389281250e) (q (ReplayFast.packedGroup 6 0x4a4a16bd4830d261a1ca96876705ae1d343d39469077205ecaee83e685af1854a9694830d261a1c9d494851cce0b345ba86330b4216e42f8900d34de0b5c7c1841085af0b5cd3a46338c2a4ea43b386ed0c66164c2ff851d00f6520c34887672742426a319c6ed0a324d2453746158c2a124cbd585f30ece520c34787792b964ea4211952d2bd61a1ca6c9431290a1de43bf975d2dda05e40e386ed03da399c9d197cf01b66994be298650c5607f4319938f2092266462994651f2638440dc91d0a71f578cc41939d133234aa319d9090c662bc230ad3a92dda6884bae842302f254b40e394830d261a1ca4281f103da399c2f9807b059a4e3c8d4822f0c2969e60ae816320853f962678fe4a89f513cc3f5a75aa5a0fcca429a2f94d228dc51782d5149d52ee52c921389ee296a904c5950b2668ba882cc97191a322c64894bb19254126909904908da4822152c07515022a7c9df886510664f5446883d105493bd67c08fa7031e3bd2796cf2d220951f6a3e8084b4e354fcb148796a33f0f441ea8b68a1c343848cf838b23e93f267e4911ab4a34f6c1c1507db42e064483e9a510dde46c277acef503563b32b18d631229969bed10818f342d62ce8069631178e1bbcc595a698332414286ec19f22352efe1c590dc96e72efc5b98ca2930f00a44c35a638f060dd484d5a61ab7a0b04a7f9a64968b298466885b119dd29be5a295e3347a29bc8818a72a6671a4c34382cb26665be2d2fcb4316d22d5416a8b48a1ff063c799400ba20e3eb4d239093001643fad2bc34b0065136620084d8b4a71d44ce558b3b1664502d28d21f032241c283ed22d032241f2c9fc07b07493c067809120b19b3d9c0c79070968b45247b79285327e41e230ad5e301322d1430a4c15833a685a4adc95b2e6a633460a5a47a222424c1c590feade3080c122569781d65bc285dc15702c642ea876d0ed215e1bbc870559b8dde493aaadd59b2d2d3f9e8e9919f23ea4384aad8fe6b46f0384005555b81c205640054fbf871e0e2c8f94fb1a1aa42941c390ba9f273e4c7df838b1f6154de3a6955aa7eb54dc6685349891610fc2cb874f27e901b607d934900da01cad17c07300da0ccad14c74d0f513c2e78581a12229689607d8072b44709bca675a219e663dcc3778f66af5b05bcbd65a17a07641f43779070b3df1d441b88782b3bf097c9da5293a50a47643779292b3bb14f42578a6eb3b7476481d853d238d6746d1091dcb39f123c29159cb8e7a1e0c1b1909ab35b1bb4306860b34aa3a92cd1d95f250902f67b390e1017a3f9ab23c271299d440607a807291a3591c468503595e213f457c500da626441a1b4c369299d3c9e2d28a5c9e033d340c790549db33c047938ed9032a40d2780d1011e02066c806599982b2653a793c18f03223c9aaf5c1cf2a1d4e3ebe797c4a35f4c0cbb983809e8306640cb8f409f070fc49c78a2f141e0fc45348a5b14be28a44cc85c9062246ba767cecf1f05486e1bf95eb06f544ee89d921b032a3d8accac3b907d966365148311145d65ee1429424aba74f6c1bf50c1aba613b2824cfc7243a484c8608e772091657ecaf8cd132f63332cc1d5a903a5657ecaf8d0d0b5e33bacafc5a30b5233dacacc06f00d6165a159c37f06f61ce4159594f8716002a467ca3f145e299452e8a6914c61d0c46746e78dce0ccc782593f831e2a02608c049182163364ad92512e6962ae245978ca0830d1c1c050398916536a79cd041031e3ce2796cf2d031e40e28e5c46f08fa472a123c1fd048d506e15f941ab027283ca89cae507aa2c02999c6870d261a3c9e082caa1eb09d4b6c50059dee063c802506d9e16067489d502b95fa192c57d4ee39dc6065c836501d879a0f6c64d4f5f831e064c7af501186f20b2a7a2c16326653c5e13397729ad340ac87a818f1e2d35060ed913a9a4f349c6b48d2709ee3502786c68b2a253c1634398cc9dcb3b947828f0d1daa068480e4ee59e8a06540c881991dc93d167a28193032e3b6a786c19f30263c32782cf0530264042b51c40d03a5057ec55815e950705bcb074a818dda2a0454184f914d950c624284669d9f063c0c98ecea3bf5c1c0e9517f84fa5a8a858c3ff286139c63628e7098a751943198c52858742c48ef838f22fd0ace16182b2b24b325c3258c94b22705749da525188f211cc928567382ba058c8205095a12a33a2ad4c16f2e0d2dd635086a516e94ec60b193b0a4df56a413682b7299e1cf292dc2b706593e7e35c96729dbf00e401e80371dbd3e467cf9912982b49bc236925a982301347c8415f82be3fd40ac900e8de7304403a8a9f06761b2413f86f333320eca608c6ed182a13e4608591b88ca672a7cfc0eb1f3d644e7cf80ef01ce3c2a76bc039007600dc76b5911835a416ac84cabd06222acac82c4e9090a64128c1c4f909fa332a87cc389071e460a845c389071e43e27d3d08b1f4d512e307944aae6703b402481572e825cca06ac0f1011a0354ada4f8980923e22c7ed8fd15f1641637284ed31a313a424f846492b703b40f1881910361f5c724895aa1430124850559b81d6566a840c38721015a5eb4b959ab1570574c55586182ae63440f0569781de6182742c1af1d091f8604a80d2817b021c0d58113017a205c18896968183021c01b87d701821f8418880a6a25f00ac23240c19312) (ReplayFast.packedGroup 6 0x22fe07b94ae80475bf4011485793ba580a40fc7d514d91bd67f2926a85c72ad456d8abf16162b9c58683d305c50356d32915a804756a406a9a05004518860d981af1f3103569d480230ece0354a41868f2a5a207c31086ed0dea3dd445f98b310ad22fe3bc95cb12b20f042cc959690af008c31086f50dda4ea47ba94d9275250c43b380d510431f5457946f580461bd440fc02301f205e431081ec8fab4e7499392d68fa31f44d3490208fa3064c86e421f843e18aa311c0e301de3eea310c0232c161f4431095df00465364b5195bd13aa4bacc8287672906174ca1887c9331e1a4cade807b13aa03eccd6824b01b601f4bce81d307e606a437681810b32188c3bf9a652b2e0cdc3ea978f2c465be23eac3c90faa43847f347d5a73a332c3518ce919ba32343a194c48c473e24cd69a17201a05743ea978f34c61df4311910f20fa256a3eada5307d51f4601186210deb56f497580fd0bfd1b9ed1e98848c67424c8a581b91f59140617d8096859f039c07491d2848f4d3c39992b8843323a488d40abb4de403203acdf307d5008e3b380ab0ea2520c34780750432008ccc094852752525ca2a820b1fae1dfc34387a715065364a1886ed0a0246a4167832d0b3218cc12388ce8c675bb4d109a172526225c60a80af2bc629b2011c0ab04321dfca4186870ea201d43d387670d1e53649d494850dda14048d486210046123c28e8f7500d23b94be7818534a2082c46740238ece520c343868f0156086428086210efe46a43769485059e0cb40d4952d275201d41d083511f224034d109a1734de05747e081050c66174c8a781e30046205c11480992b8d18ce10c877f01561bb4a4282cf065a520c343875100ea1e9c2dc86328c43071ca9645018efe122ca6d987f06ea5e9a167c76729061a3c05593a900ea521410c83a10d0e1a4c37682cd059e1b9caea99f706ea4bac07f85990bfd12ee93484b11ee50a9655a8ae729562b6a10cd3a900ea520c055875106f60dfc10086ed0ece1e0ca6c849304e219c4310869128621cec215952d1fb252142088225038e4b8c376832d12ba3b6449e42179df6063c8044075879202ac3a8835129061a3c9d494d9290a2f2ca18952d07e61d9c3d786ed00ea0c3c92d95d52aca0cb4cfb85972c1e0a5cbdf83df260210442e99209035201ec06d81eb01ea3e0c2cc873d33960cdcb77864928ce184c10b8219304a0ebc43288d529761bd435086a314f108660af82a51ad23ce412d8219103e20843f3885707363e4c2808f67250e133cb8742a59dae1f4415284bb08de48f478f818f205d1f469ce87d50fa2215c42d88211c9208648b647d584b609548a947d1a1420e6c280846f1c921f5445f88210ba208648ba4501977e466a25dd023031e3c4a152cf37031e40fa10bd1411dfa3b5c15284bb02be428410b839b0a0211bc3ea8821043241fc80590f7086e3e6a280d0fb0716422225dc25b04aa43ba152cf0308de442210bc85710b620849d9821908de43ca03ac0ab29061a4c343876729b21bb480780750b26085ccc783ec842f1d44165836f04460894338878280eb403c1e480ab0ea2520c347868729b24ea4a1894852a5a1d9c376965325d6456caf596db18224124cd397bf0b421664ce5873d27821924249877f0ce20cdc76b815f0c2657dc2168f8d25d6456c9d486ed0a323e4405583512a5a0fcca4294d900ea3cb48829001075e1a8c43288852ede12ec0528b5a80eb2f2c03a8a9f054a61641d7886526764f549a888d104a2085c3e8882116e614043ea5049aca6403c05594830d261a1ca6c86ed07da16e431982cb0926528a807c3b92a593f060e894969f1b28a45278a2f14ca5b8c51f42479db2091cc844ec7ad2e3b1a123c2473022605216bc48b29b661fcbe2874f289502aea9682d70dda4ea48249485201e57aca6c94312baa55942cb94d90f9254b43b3913501566602123c247032a0644af48ec0848f3f047c6904e8157520c34986ed290a0cb434382cf04da091c10587672a5a1a3caea910d052e559454693a91eea426ca6c83c12abe52842cc959729da02ac85590b9119d42ae7c5815f31da30448969815301a603c855819b06ae5aaa055c15f015642e45075135b31e399a886d4db30fe5f1492b94ed2eaa0edcc02500f8dda4124a9682d72bd65214aea9565226a165a781d10d22123e84841900f086e3c0a92bd5a5289d44d6a6c87c92a5a1bb4a42956529420cb4980840d27523dd454694830d1e1a4c3438767331e071c0af82970b420fcc73382cf0b320604b7c94ed2b2e61fc6a680ab345e42e64748f9d832a064477440abb1da3c447ce87df228244d40558faca09354b416b948527521bb48248f83213705e4bf55049838e3e0eaea956533ee17fc2cb4f758be214625bad07716ea42e40d7900496eb2dd40d981af03263dd25bad80d033a603a30ac5b50b662c1a16bd52d29061a3c349868729b21d9c37682d709261de4ae58f830c2a1e9c1dc83e7059609c4338821f069e66aa30acf8305ae1854a9694830d1e1a4c34393a9290a16841f986ed1cce16e416685f10b322dd4acb83c120923b64a32899934be6164c5f90009f07520c34399a70c2a1a4ca9683f3290a4ea473382cd1dca2dd4824840d1f054126a7d9a2e9c2305740ab900898a711e423992568c674ea4376851932be)))) (q (q (ReplayFast.packedGroup 6 0x60f4296807b0fde02f431593f734c918de0dd81bd1f3108168d590af207642a48df40bd86960d1c1f34059800a124c39186ed0ed61dfc3bc8637017a157c706856302921bacb4681cd039e54f42749887307a26f4bce85b9052e5efc16b8059069e40a41028ee32ab62ad4536967315c226363fd898d258d2b868c78fcd245e48dc2368ae0956b29b48db8fb722f20b8496346eb8c6e02f40a485630e4638342af8051000a1de43bf85910ed6124c37681cd039e54f4c43859b0b720614c1e87a30dd6146408c8ab52666314c8838e2f0ff644aa629c1490dda046499980510a322ad426298871d8e06a47928e2f34f21fec7e9905f1eae021c0c78c2c8dd704142748c53010a612418186632c6e1bacaeb98209e4b0524376811926660f9c8df8a8130653c2e07b99ce9da328bc51f88e314c939369e096f898a75afc10298432a8102f600287790ed6124c39186ed017a16e4bce8f830a5a166c3d182b534c25dec2ba40bd8e4618dc00287790ed6124c37680bd0b7214642968181030a166cc1e87a30aea3e0c629490781d6241c0c78f3b1e4a653c7684c5389be575c2ce40bd800a1c8cb7e86370ef216443b58493017a16e42968181030e06142cd983d13b21e8c2ba8f831c9a314c771ca6d2281314e53698cc920f410c4839032950343fc81d40bd8e465bf431b80050ef21dfc2c8876b092616e42968181030e06142cd983d13b21e8c2ba8f831c9a2a047c8914123a602f40e88c529c9b65342ce84591eb627f41038e4c9dbf177c0f14c53b10e2a0479b9286937b09c416083688c6f00143bc876b0e4612ec4de85b90056027404a809b0f461a6c804852d13b216443b584930aea18dcbc08463063e60e43109909206a474a4dec08f09751fbec1e93c1299d12eeae589bd031903063fe8815349d001639180050ed616442dc852d0e9a07dc03d99ca800f06a40f840058ed61c8c37690a30abe001480699cf00f642ac2dc40058dda163c39184bb2d1a428c2b1876b21361524ce7851901b603dc2628f0b000a06a47b194690b71001606080051e6647348e380071f7503067b9927d24d2001c7f940059dbe314c13080c1000a057477490651f0e001e6ec80870fde02fa002c0070fae00143e987eb10ea02fc6ec8fda8183001c8358f611dc63f8c0ae80c09e17157c3b5987f0e9e53b43c183632a7a0b5a771d06b031e3d8225dd0a30b2212ec0d494528977428c77085630abe1c8c3b5909b0b1e152425d85b90e9a672c436c07b2b7912eec779a1702ba00e47c880ab10da12ec78591d31dc647342ef804d03c65cd440a86512e7512ee944927d0976177c21c81e30836205443a97449e1763bc85c486db1de685c0ae803934423e44055886d2172474c77185df1e1521b6944927d0bbe21b285cc2610dde49c402693b4a1471c8c37690a321724032851c7230dda42e485144358caa10d285cc76b2172673a851d0ed214642ee0d78ee0a14743b42a487230ed6426cd0b890f0ffa2054851876b2b7a42e62dc807b0a5a42ae3a699caa147055cd1080ab022507860ab81e0a13767bcac14633a84e13a202cc059060518863108632a133549437346218c4266fa844c1af21d941fe92590e9036e3fba83ec76f32b5262e06f898a9c8716c4721465b84ea196a41cc5c51071181636d8604a0db1ad4a3a506781c653524e1c15729c5014e02989c29313011c4c4499384b6264a558c253156141260aa960490af03e442b503f88fa4942801c1552d3109460ae9002842b094410a50238b1a517230dc73312ad127e24f90da8143186c0504f298b623ca2570c04b15c101c62478070a0331d1cd0144ff8d4613fa318c6cd0c61084e12d82128ee31dc49fd445d8ea211727cdd0991de53db6acd92409ec71df48044723adfa1dac7b18f9b1eda3c6cbe7979d2d42582c16299a70a5a4aec2cf87233346399c73198fc9edb3e6c7b1852d257607c47b6859ea01713a47a084ed00aa4fb201ac3090362642401a4f5b810a4f6cab54035a2b23d6c01a91aa937b0ef4c1e496f937a25bc1fd8c9ca0131644cd44fe783a65f9c08a80329fcb0ee42094f9b8dda4aec28c4f938bb229827c6c74f0cd61e0a7c4c15523093e0ea6d971f0ae93db634598ab334e29ba7b1d42d0d165f3c0c3852d13b21daccd3872307d53d7e8df90af071246aa7add0af279640ea7a0c4e927721572775ceeb033a3fd20bfc3bd02fe1cf279ccec3033a3dda79bca6b14b61704530400ba20e3eb4070800a9e632984cbc8a5c9e5b0e241c390a29e3f097c9d84f1388e639da05ed0bb017920962f288249e17472c40e4f03ab7a1b9a77ed14b032e3dc2771d1d3098e4732770d287252a476a76bd0eb20f647e47f8924d23b646940aa8389346d185630a8b0d0b622c926b4cd69252537cea5a987e9ad3685c0ce9a20982b41ec0ce8f7097974a1483c8fef24f24764874929101c23bba257c4af25063db4258926093bb3d7c4ee4bbfa6b24d6c72e4b738c1e183434a868f338d12be5b98f5b095e3d925b9c4b3096e4962585c6870d1a0c1218fc10528f90c7618f831d01092ad637497931e6208141834a8386f65a7c1bf4a79a2763d047854a6da3064fd24eecee1032e419a4aec95d20da40624aecee3031e064c7b1495b96c2324cc948c3e91d31b14b8c88d1ac2e1bda467d21b045d) (q (ReplayFast.packedGroup 6 0x1ede44695a71236244c48e8891253e1edc3e68c8d29e2322a446c5c5193633a466c84f50bd21edc462471f89ea12642e280bb2a2e224c446871f32a92ba61e4857716021694ad3891d0f9a2bc4c5292ab15e52b8610783c91a4616943a18cdb314a33ac35684f50f3a246c44291c132d610b4aa64ac38d6a2bcc4a78ac295a7274c5694149830e0522539c7451835231e463951a91c70ee40e948e18d5a3782354ccc317ca5c146404631874202120a4c20f0b221dac2c78ae115d21ad43a6912911c226ac6478cef19e61824365852d307a3334539814919ba33c42e0849909ea1aa469383e51c56333424c83370a5a33cc3ad876b0c9219bc3188827088215d461d977302660fe48d388e31759349e19b8c8f079245fc5ae48e1841e2ba435a91290ed6255c3a68ae10b22163c4708a61136e342430486cb0a5a60f46688a7302923384c3f8d0709321aa42188d2707ca396c6024d27866e324c1e4917f16c123861078ae90d6a44a43b589570e9a2b842c8858f0a5a60f469a814930fe349c47083e514e6332c52d8ce333662ffa539c6b50db612843028a7291c31dac2968d3507ce02f41b183492b5651a40c286490b3a332c6468ce519c630e41fc88e09a4f2ba42c7820f0a5a1dac3a6983d029261fc35a912912ae2b842628d2707ca3844715c70f31421e0ccc280fd06ce0b2a708d87f0b8213143b5983d0a5a163c324866f104e0cdca25977308c6469c2ba87fb082604cc82d92331da2048471b4d27866e1dac2968d3507920f9c05e83632b564b8ca34842b0c9211046938e1110ca0ebc1d983f904fa2d32708c5c10da222449ea964d121a3352693cc8b340e3252629c3f918712ba61f587510ed614b4c1e8d35068e16e4a124ae1841e16443b5858f19f229ac68789d3193a169c4e486b50e9a44a468e852d307a052468b8a3115a733ac561c6db1e2a29cea2c8708946333e466d84310d5218243c886cd09ea681cc3e8a310c9209fca918bb882931dac022937102923e0a518ccdb0f2233e45b5803504fa60a468b49c99a1e33e453585a7193a274c3b583c907d60fb469189911a2e4d9448992df0a5a56ac62497c721e22ee2107c76b14621d34296953d041d175e1e48cf51932299c6858aff19ae65041ff84ef2da657145b3812107ca302a107c9d90ed628c43a6983d0a5a277c4ab8005079233d464c8a671a16335c2d3820f2f7e56ac1b18b67188a50b4a34979d31ee09f41fc87a30c9221949069435280a344c2eb89c8841f00146858a67193233d43a683c907ce01d460581210b3641ec2e08ce725f6643c68c820f176929be32e927494631dac00289df0a5a255c53781f114620e9c7eb852b14e6363455ac4ef229529ce0f88a671a16302c277989a94630f245184a6f8792061c518ccf51a3e326462289f58e8667aa4efc0051a4126f664c83fd17690b565748ad3160e2b0c35682d492ff16ccab4936516c51fbe95a94c08de71d6c4d940358e9e1acc01a96cb1f1917963538b6289cb00a4c794369aa7228c217ad57b1edd00d6022874f26e20da4a6e4005800a00d417a9a5d1d5e376c21687310c16183439586ed0b1e164443494672772277c69340358bca1d342c8876b0b1e00d417a80050de621a43748f4109d2402c276805508be0c7478b83e7076e1392379c0050bca1d3437986ed065a0afc3d246f3800a16443b5858f0bca1e8443487a3006a0bd437686f309d2496c196805508be11641f2807300f610e43159682842f085c84946f38dd2128417b9688806b1dac2f28957006a0014b3382f5057a37cc3f74035800a17943b5803528d209cc3d0852d339500d63b5858f0bca1e8c3d080050dda60f401a947f29b2621c92d832d28ce0edc1f2852985ae18aa01ac76b0bca1e84c1e89d90a5a1dfc00285910b1e21a44ab87a32cce0bd437686f3006a0f84bdf83492eaa0cb425d852908c61b8cbc24035857a49bc01a8e6331fa25fa01ac3b7006a0f9a379c76b0a5a001415e877f12ae599c17a81a90de64f04536897e8de706a44ec852d000a0af43bf86490b22163c2f287a10ed6255cb3382f5061e0f24937818707ce0b5c18e94ff12fe349c34f86f293375af4687497f9ece450483891f5133645ba483d665195121a602791008fdf578c18286e714e51796c5285e48c87190c6e741f582f207d22f2c2f5000a0af4b3396fd0bc91dc62eb98cc8bcb16e453798ab2859175e2ef907b031e3dc2182d96d060a45042ec9286860b175c2f2914a85eb0014376848f2bd90ba617482f50d3501c694b990f2ac9016e3b5859100e100f6350976d1c3d00d618e8416800b001439880351d4a123c84d86ed2d1a376c71483051d7e37b4722897f08f238ac0248e1500b6376c01e8e11031e4ed40d78ebc860b001401a8ea50dda123c34786951d1e046201ac0050e621a3c39b86970e72182c39586ed0a9227d44349a6709261dfc04296bf34d61dc406696fd22b602d4ab583e7077205fc18295db295e057c73d8e451c5606c448380348ee31bb4002872b092627d4d338869010a1cc439c96fd2ad6252c1f54723a80e2432375c35922b105260a48e4c80b3463416c82dd1f690016391805902f2001424986ed0ed61de4aec81f703e2070cae585b91f061e8c296983d030e06142ba86eb1c9a18ac1659a650d26081c14187708dd7) (ReplayFast.packedGroup 6 0x231c6498d0d14c20f5460dcd31245126de1fc8a3e912726dcc6f42ed918e224c1768967030e306a176c8930312062c0c388c70d6e5f3c01982ed17ca306e67d8d0f1a1a298457c85cb1a62489a5f2cd0d14c22e2e1ed8c0485db0d2cb3a943f29ce0874be682ed2c4d2ba6250997b10a12b863a1871095131b446b54893918e33ec6878a891126488457092270b8e153467090c509421b6c3028a611c1a02447724ae19a1e324c57c83ff082a4802544c8c715123432318c3a30c612b4e4cc8a6916d20f5c6064ac39586467c5aa83dd19352b0e5278a2907a629a2518d85b06f9280e98181ff06060a52500c72d0e661e024b6c08132dd231e463896c93ef0974b2449e3974658645db49df8b8216f466f49d7850a00ca4e6c5792995272613093b2937f043cc6d49b7ae0645142f09140922b24542d685a719ed24567938a68918f231c48a496da2924a2c2ee929092cf34345b083dd14c1252e1058044922b452c2f1928c918f17542ec91449127324cc8b8d0c90a31adc9c047718d161a44386462b816a41da294d07b1ee2063c8a544bba00a423a1ddcecf1f550ede6a480a517150d367bc903105b63dfa1a0cc811b7a21445f2423d8dba63a438441f584fa19d20a4d911200d02f636d84f080e70c0c36e8243047a527a02dc493091e1c3a01ac76b006a1cdc69a805a80db278c4fb843113ad016e01a807312d6033434787390c161a24308872b0b221dac002806d017a1c2402d8706817b1dfcd1c95c30702252c1f3406d9bb6182c0368d8d1b6e10c46a24073806a1a5439b97e080db07c42778e44806b16443b5858f029214b401a874d03ea1dc4a9e80350e9a07d40a4876b0d6a60f405e83e706c60d243c186fb31b61dac29685910b1e276403995ab030a0c941a04035806a05242c8858f03ea01b44db85d680db07d4a28806d0b1e16440a4803503ea0fb41e48321056e175c4b6804514022654501891513ed0ca6027805509d107d61db8035829216443b5803503ea0ca43a683e10d6a60f4a50834b069a0eec3c186fb0d36129c25289d900650ca60fa8035029216443b5858f0a5a3f5c4ec83278bae0fc20fac035074e0524002852b030e13bc0fa914a80db1dac2968fd707e100d601a9451006a05243b5858f064e51bc3a6806d20fa14b42ba94d9324501b62c8876b0b1e1d34c3d806d29b2496c15f83e5294251a42949466864f4e6c01a406db0f60cb201ac1490b221dac2c7806d0c561d3401a8893064e0ca4b7b84ba912700d40a4806d0c561dac3a686b5307a0f9c1b1834928d21becc6d403580da05242c8858f006a1dc64ec85d6806b0524036862b1c3237d43a685910ed6163c296983d13b20f9c01a987f068e0d2403995ab064a18140c298210826158ccc9462b80da05242c8858f079218ac1f683210ee12236191832501091dc615b85d7008a27344ca8967122a26fa379c5d707d918ae4e4806c8baf0c9c194808480db00143b5862b0e9a01b4c1e8d21066e175a036c00519ea05242c8876b0b1e18ac3a68869000a277c036852d307a2764af69667063a61141f380bd2b5650943d182e9284e1bcc10783f918891bce3ea8cac80db277c0a485910ed6163c315874d12ae00141e4832d137a01b415f83e50f4a1684c1e95ed066e32645338c0b02421dc4ae2462b800a33d41e480051a3e1d0c4ef8c9933d63112107d24d2256177c92041498292514410783b7800a342a107c20f316e0522157c40d310d083e0a4876b274e083c0028cf4841f1dac0a4820f0e9a51bc2c780050a5a5364157907d2eaa373a157d88728de1dac3a695cb31761e8ca6c983d2c7e14b40e78e4d0aea3e0c231862b28960d8ca3486493239083e0a4876b1b2e14b41f595ab111905261578cef076e1dac3a6852d2a7a1dac1078149076e1ad43a68ae1055e16441e4841515862bd46478a5d19ba394cb5b8bac876f0abc0a4820f0aee0edc677876b0a5a3f5c1f893210de51c7e2d6951a8de72bd467b8a5d1ca630042d681db118e17b21dbc2af19de0abc0a48cf915ea323c67b929d14b90abe2968149041e16443b5858f055e1ad43a6983d15c21c7c3798fd707c60edc01a8ac3314e1e3cc4a8cd114c233845d88c0516c2224c68346f38e3e1dac1078149055e1ad43a68ae1307a0cdc89483c914622be46848c930de63382518cd0f0e3f1dac157874d0a5a54f438f489389325f2a38fc76b0b22083c15786b50e9a052420a8ac314622b84729889312de1c7a561d1290dba1c24386866f002a63a238fc20f02920abc51884150ed61ad43a68ae11ca6224c0f883c915861c7c52d4ac383b6449a38fca4f14b21c7c51748938ed61d34c1e83370d6a44a42c883c915862bc45728afd09ea50bc3ad860909321b4438d88931252249405b98e125662accca993e7157928c63b5820f055e1ad429685910b1e28c47eb83e3006a2b4c66d8c0f16d64ab468b4ae18db65e1425d4a31841e0524157858f0b221ad43b58e190b4244a41e48ad314d634745818c9d0b86076c51892f91a2e51ac5dc488d8a5a5f82157c2af02920f246878d0d15f21d0ccaf8cd1314a1ab4670879d12261ede94f9529187d0abe570852d02921dac1e4857715d21714caf98a50f6e0abc3a195a7123a1f342f681db14b251b452d42af9fae657c60685b903e2255c7a582af14d1))) (q (ReplayFast.packedGroup 6 0x2efc5b1830f2a89331648183eb1336481a354ca0b174e481c1f683eb06de61543544a0b8ed2016c3c2875107d6481c6858ba714164ff46e14bbd8e8e1c82505c05b1c5636245de8da5198a36445058c831b76149c3b2833d1d8936263a187411b112ef6362863f0d421da4b37964115d2534c388891b0c92402446a94d1177a2f8622d92e295d31b1431f86a129a6590438890091236235472e86f1061e13ccc6c46a9974e1aa45748cc51b8236ec64186a10e820cf433a827f17cd2ba631f8ae917c21a9c7094e2b8ed21d3cb194e138e82534a6f4c9dd227136d6261936e9a8719fc33a4d39833655fa651c6dd06425f6a488d40d1a151fbe1fe87ef1221256e4ad8d0a8e47033c3914ae98d8a558a3cfc3d50d421e7a481cd0d07aa324a391c6e9063a5512384d4c1256a39ea254d3d9123e387a02dc05b00460eb6a288d0a85ef3904709818f1bd1081e8b191e080b72984103805b1ff2061c25483ad09b6386435a859b05ee1b6c72c941b0b2e606c0b782e931a50bde35a92eb330a1c242cb816f20fa0ba417b81d28e131ad4a5986dd2b5241f21d6d6fd09524baccac820700b63fe41d687092b7a3b92384c18707da0c845748fe520950eb60c385a119f6343c6868cef19260f54d218c3e866b0fac1f68347043a0e02103ca6100b63fe425492eb2ca60ccc19a83ad0d7a081ccd343ada5d65bf471542078b360ba417b998280b7298425481850302061c78199591ff215dc827874d09b6386435a805b22520f242d085990b36165c0b7908d0db65c3438687090d365abc27986490ee6565c13c8207066e6084220947903a60fcc39183ad2f7e240c2938cfa9207328c3c883b310ca218c9ea8c25121a240c3a38dba984b2e1c6da8f291a850eb61d68527184a328e65f96b9194530961d9886525be4f54a1e8c2b121a30921d6cd39196e30841d68d9e8e4736446598d8b0e460eca846c05b0b2e05bc97599850e1a1b7483ec413312d413e78196fd25d665647fc904ea0d733ec68785c719c1413e0c385b92b7a509477283ed07d61adc14298729e072984b7e92eb1ff23c0cade8528a09b3d94837818f227936366c6904e9e073c0cb7e92eb1ff256f437384a9030e16842cc92eb339e1d3467d8d0f1a1633446778c930a4e171c0558ce10ee6565cc22833717622e9c9df977d25be2d84a1e97bf18093c3e4f992b52b5d3c0e53096fd25d63fe4715c5b91e051f463e88e2b245136fe3c183a1339512a621d84a912d536368898f0f03223b9a637d3592cc61d7463746a98d52370a63fcdbf1b1a16cc63f429185220d2c104504bab52625a481c609120660ac3ad8da4a08f00c4b844fe39eae46fc0738fe29fa33f448f791bd21a24654821c0e1333140d63478e6909e1031699c80c4a0671a2c3488706a0531d441bf901b8e6a1e0a804d009196e171c6545009acca67ac2e38c6e9fe71cb439987829fc746fc86a8fd323e666648cb4fdb88ae4eaa6d0ca6d1a1531fe6e08da11b7e363463f9a4319813db67b691be9183230435a93e89f6f0944ae4901a9f6b095412f917c8e07506c38182e906553eae53695869f33387caa78b229db700e401b8eda9f23097c13091e29f1b33dc2bc8d029f0f393ca84993f0a453e0e13782268a43020403c85209ef3340c64883cf18052e3e5c78f789e775484141968e971f2e3c79d4f79971e45127b9c271119d3d9e0ff9a5a9ec71224bc644eb8db6197c2754f199ec63c64bd14f638db613b4bd1865f31a125be4b787fb16053d8627397b309d1178692085e124953d0e069802b2e79273e0818705139d3d063bd87750e793cee8a585db2281277e4ef8d050b7633aa797c38925913c9e92681ad21d51fa604387e89e4b3f4486881ab224d3c6624384e89e2f0424a9d4ecf9d9e41320fac74503e93c5630b8da5166617246b84ef78e86639263dc6610ed21154a684aeb8f121e143a79636843f1aec10f44d389a63314575840518692f8665f8be12e0a31ea771c13921d93b4636297749b7b36fc6de83410c9636e2767d04b0a6e14e48234ebf86ae4cb275bc15b1d6d0cbe136992134b644dc19781ff2f853ade0b390829d5f058c0ab90b485370a6c8b08f4323593a3e94590e90a9e49e273dc3fd277d38ae3e89149032241e26a4ce7b1a9133265179a0f1c55306e3ae875f14890a8660d82a0983f1ba4a9042a1988a332459d408b8e86307a044c08b0112239a14dc29b1e5e0a848ab429b853e0a6c78c4c2d81be30b273dce7b0bba17548924e7ba48617648914e5b82b2423260ec7430e821d1460e4e2b944210045264e118912120c21545e58d5e179251ac243060d0f661e983d9146937d634683069b9f341c677843119a10bb675b82ec8c7f1d743af8c6e85db231c176863f030e37d4530979d1dca38346e74df58e9a1eb26e7ccfb1a1e33445b08a6115f230fc05281392eb63bc40cc8ef68c7f231c176863f09b633ec6498d0f1a16341c67785270eba373c4cd93589b9f1d1c3038791124e240c19e8c3e9b6f2d8c2188b589b2f64a461e45a389fa168c28f4d6b879a2ffa6a4d127248a178c9244d45b4ca273a693c5a70b56333260dcc9907fe2bfa176c2ed118e349c0c38cfb1a1e34346858af914c2172ccdb89250f8e2aa46028c1b15f2343c67d85cb14c234344b3953f1a0e53ac0cc914a9a4f) (q (ReplayFast.packedGroup 6 0x8dc35684cc8fbb31b469b8d9507ea1d042ab47d984fe0f543ec8c611a5a35741fa99868fb30f543ec85b33486312c62e9019169d1f666928c5716ee35642da87411ca11c665d58bb926c624943e398c117591c461ea85898b8e4b322adcceb04fe0f543ae86d307fa27cc3d9892512264acc954455787aa16d46da44d789ae155c64d8d031a3e520c36094d92bbe1e4468d8ce9176e311c66c860904fe08dc35184990fba4d4c7074557818e135c2ab8c912bbe54b468083f307aa008c2ad85a10986337c6768ccf175e1d0c9b7455789ae155c2c4467bb1fe16cc6474589a9b2325caef85891919193e3a787808b1330cc5d18c8f191608dc45498bc8aaf031c26b952d07e6577c1ea855719ce33d43a185b331d6130c5ce936f18a1155ea9683f329b2577c3b380230aae156c2d083f307aa387c48d891327aa4b7c2c48449254619243c087890ea2393c1f58467039e13ea2c4c3d50b1263ac621458997a643c4633455b838e17f22abccdd31d630e226bc4d71a0a135c68184d70cf632442ab8d010eb60f542ad858918c60fe438c45898d421b2c30483d50e8616ccc6099eb1236221446a8c4d09ee67ccc708a6f1d25156e4d88d568aaf0f546c1874333d631ca26bc4d71a4619ec26b8c9d1a3a18243b08cf914160cf462444fba42e48542a690be89af135c68f867b09ae33a42e393631252224468d84491272336226bcb511932031c33d8b51192e1b2c3e48c8d0b8e11249b193673492249432486510c9e1f1c55484d71586649431e8bfa89af4d8c49287c7124e22b449488910096171c350875d0e22387c38b87430b42155c2ad97cf02b611a43ec8589242e13ec45c83ed11d2135c421829715612d4633d8b51174f311467a83f931d52d461ea875d1ce21a845a885c726c61c4449287c71c3e16849b1892927aa1d0c61d89ab170e33ccc7a94251c1e614c5ae4b5187aa33743a199eb187119ee33d8d051a062d4465d83d518ea27d46c24ba58e862e26cf58c3c96a332445c48c3c94df651c638842d14de2d425c4c3f90ebe2e9a4d8c74333d6316233dc67b1362348a537c64924e926c664e8d2119d633e42d9879f1236221466d935f09ee3a4c5b591c1085a29bc68b4945a1e2312233dc9b10cf6326a46ec6e30486191a33dc7691a3e33a42e3936312524ff433d83c9233e0f34606888519ee3364cbb84f7128a470434988dd1a2919ee33d8cd90d4612644a299430dc62eda4d8c9b11932323464793630e8616cc6eb49b1974a26c41ea83f918724d8c49287c717121d0c61d49b187aa1d744d8833d288667acc75867912261d043cd85a1174e27a46c9942504425fe25d3c3d52ebe4d624d8c3d50eba26c462f85c7256126c61ea87198d421b149ac94d3124a1c644d84225844a61525d2cba507aa2e1ccf54ba587aa30e49b189250f8e2e1c5c4d8c12c8233d25c3c7430e8a30025bfc6070e8e38e25bcc3d50d424d646f08b71924a1f1c5d24903879a1fba063ca6100b7061c0638b711206016c3a687672bbe1e044ce864919260e54a9683f3187e2ec4684833d2a3d2dc6a6c80c69207061c06389031a1a324caef8bb1187e43c49ec891f318233ba544c3fd1e1d266e39a8784818f031c530495b8cca01147c18788920b241468440c7830e031a417d2252192153491540c79926031c68743b18e8e1132063ccfb105e016c063895b17121ad43a684db1c7e0f241f3899b0dba2dfc54499bd308a128472c860508820154b8f8e690c624dc434d878904f21924aca83b1184a2192544cb7116f263d43658a8896f3313c63e8c5b09324a9a5b8cb71170e2de49b393b71ad92dfe6328b7f1c6a362a5c4cba70e9a38fc2099305176233445b08d09187e0294992823719c23c8c539c6db0125256e41780c700b603344ad97c70942264619080cd2f8e1b7435a874d1c7e548c31f877092b75efc3ae8c052c022ec2417ccfb105e2d841e8895a905f20bc063899b132129b63b486e31289264635e80cd050660e4c7c875d26ae264449487690dc6342c8358cd119c2251635189449323342c6688ce11a1229b46b6482f905e33ea42fd0f1187d20be5d88413174e016c417832d122246e467791bd0a9615348da90a72e3e59f48d9853b206d20be06397bf0eba58046024721b21a50f2354c075345118fe33692dc818f324c063863f1b46370c6c78c8107f20cf448194430e4220bc3a58747185236e4022899104162e2413e82a91a8d18fe68783d5018e016c354863f14e61d0c6c48c651b162644365885e8c7f1d4431f83d507d2197c3b482310f0e266c1ca8c3f067a65446b34ae98c1a59b4cd78be133791aa631f83d513361aa4cf58bf72e4129cecf58c3e818f343c06383f314e6330465b8cc30d8a1d749ab89250f8e2ba4c7f874319652ba62d98cb294e7343468580c707e60f5435086c50c7e534c3a18cee868368c448940c7818e343c481899b240e3a6492683ed07d629cc1a08d6f09421ba4067941b2a8929ce31f8c7f0d8a1a8463794d3124a1d0c95987c7255232ca1a0cdbd304e0d02505c78d0e86149ca8c98c090bf63d45bf46a98e8629ca063c05b0ed2240c50586a92cde1b8c66287510f021924330865d0c62031c574885f1a152ba66d18dc3198632046dc93fd067a2ef46c7485f9a1e1a8431f86c515d21d0465f96bb10be) (ReplayFast.packedGroup 6 0x68fc66987470fbb38e461b458986a2162466597dd19c51f6666e85c70f2226ac5ae8ccd19e2509413e86072a0e23ac679844111b91eb62db87228e4f16c45ae47238e9a1aa22c4cbff2f7e2d6a22ac5b708aa16243918e1917e11c8e2c485b72f9e52d421e8723175a2ea42d8929124c6171c2188bda8e472eec5e299bb1791162622a85890b6e386469045898b6e1d3470c833319ce1624680445588aa16dc84886ed0e9a52d435499a72ba21a741968e2f2f3a1c8c5e18b472ff62f62391c79104fe1afe66d8ceb19f2345c2d884f70cc7181cd0044558b6e1d343549a292ba20f240c2845517522eac5d78b43175a171cd1f4455ab5e219441984550b122d7c1538cce88ab332c1538b5a86670f241e887ad16cd0b9e13f83fd2b6500f601e8c9b06664ea41734333807a0b9c063845506650a2e1458a3488ab611428586e9019e66f402a84550bea071ca15857328491156a099845337a128428585110a1e115423297cf0be2033c37490350cc6128c05886bf039e348c22087192b863dec4f586492a4256548cf882f1b591c66c968d3904311afec698e0d17c5198e02a83ed07d6506cc95863126461e2222ad8450a1e0cfc22a44cd8ea2133222ac0cf0dd21284cde90350cc62754cde845b00aa1ba40c092e3335e090cc0086bf2f9a04bc22a82188cc70fb41f5941b32561d44b3d46618dd231ec120942a8c8f3dbc914819b20f1156e7ab924b033a417a22ac3cd18191086b9284e886670b9c063803d06662fcc6918bed25fe4d5c95a842111fe278a210d5af08410eae37084550cc26172199c6e10ed220b42ad850b075650ac19943ab867e1da433196df04d21e22199c55b0a22142c64484130a1e128437087690c1a0ccc38c84e12c165324c2e94bf0c8e1f94b78869b0d7e0b1c1e483eb0ea21cf42928d2307561d7c3ae8c768757311c19e97050e4e0eac5eb471989421b8427881d308b6383400e81852b7a3f9c19a8be2867f1b843b4882d0be24db419f94248ab712843708769105a139c22d845525c60cfca1586e12d12032425084e70ed220b422d92e3067e453c300433f8ed2198c11f96de8483090433197fe807b0b9c9d4855b193a156c17380c7007a341433d83d5067e24bcb8f99972c160324209850f0652425ca31945907da1c3c96a981731162cfc7f980a533e23c84624455b85ce031c01e850f0ab6611428783290db6518484b946319160fb404984130ff62b0c96a8681b0065aba2adc2e7018e00f4287984508260f543fd855a8cf7143c06797a10652425c78c8e591119156e2878329212e518c96844c38b6668aa01ec03d1a4200f464e803d09863412266c6310f09130e3508c490eca0cf467c8743098505b60b6960e867f13345e1432f867a54444268392807b00f464c8ba71a0100f617380c7007a32443ae867b0dd21284cde984500aa39a42418511067e0f241ed8ac31866323c6458bfb2a420a0c73a8c9530720fcca659a1b2cda1c8c19785770c920e8c518433f8ab6611427999bd00aa110436286a12c82627448d83f327aa235437b830f067e08c49bb8ae9192d19ee3fd9359124a1f1c2ad867a807b0f5401e8ba519d900f6350875d0d0266f4c228e692e3e00f4cde805509420f543a187450e821c64489879b0b4216d495c97cf284a304c699873b309e353a38cd443187500f634098450a2213cc37480cf07aa1b1435099eb2c82627461b891b07e616d446a803d328e0c3c324966d327a0cfcc0391a907da2d3489b80988d031fec5bc455b8e86323a26bd56b34a9130e1ea8a0b0d0219d2173c4d728a2135c06382e719360b9c69182e70986156c68147118dba1adc19095230e1a19242798e4a8ab74ff466c8ce9325e24a4492943525661b746238cf731ee2da419095232e1a1924a028d1489870b9c64d841305ce348c68193fd176e2f3413f8cd919d264bc2e3849912523a5499d99430d3a4f4462393251a351086a888b9e87571d1c5f442e785ce0eac64e8c910986322c2108c8c89870f241ed8ac317f61adc190952329ce45a4894866f049110862e386d10d5a1d745708c8e87570b9c2098c9d19161ab42da8c91191a323c5d185270b8e1d74d0c992f1d2a30cc4938eed264a22b45fd8c970ea251ca173c2e7075634141ea8ccf0b6a33b43a186dd187a39445af83212a465c34324898f19f90eae17383ab07aa1e3466d86ad0b6a33e43a185270f3a246c48c8ceb0842130c19e982b1a39130e9ea8c870c121b3495198e10c92548c5a944218d5a16d41ea87430f3a246429386dd0f1a197c3b4882d2a464f742108765067a6572210cb530ab632121d5c2e70eba0f543c687110d5a16d438c86d10b8e126421087430a4e1e7448d891311224a7cc9783f313fe0fb47448ebb07562112210c6d118760cf41fc992f098624a449298e10f8e55245ae9365170e108467847198b6a0f5466e9a4318711c461ea8ccd0b66690c61b42e785ce2ebc1738d0507aa23848298d2e85cf0b9c38c455b84fa4062266c8431a6d0b9e173855b07aa1c4426642e78dae1da441693dd05ce1c443ee87431086155c9b783f50c0e3102173c6d70ed220b49ee8e470cbe0fa430687d90d6e641cb2f82e70a2a59ac2528460899b13343a188430aae4dbc1fa96fa90875c44c758c54899b09fc3c68c6d1b3234dc3b283f521e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7e38f835f030e4f7c5fd8bf507e663ac60048ab83ea2ffc38fc71f1a060cfc2d6835f030e577ca288c91175e3404350953918791c7e455871f06be061c1f5901d115e514468f48af867e16ec0118f8d244522ae0c383eb0e3e0cfc1ed85bb24551c7e0fa8ce903ea0cfc38f89191146387466e435f86be300c1af8c0d06be07d419f85ad181e2ffc9b18927124a228c3e394eb180e22ac605937118022e1ccfd48ab9bd63002440c4f511024ef2454c4f51ad92286cdc892b0f9a24a446a8891110a1b442de85ab138258ac7498939272a4e5c95593bd08f2013413080e10afe5a02426ce1d2a5e4b9a3a2d3c526c633921afc187203a0cfc3a2891506bd1d166828d0319221d145c4435f83ea061c19f89df109a22846749363124e228c1af48a18eba546c489929f26c61ed46298c8c909b0cfc4268d228fbb33ac2248d1c8cb7196c69147b38fba00f20fad3a903e91c7666680a516b90d7e70e8cf683eb22a419f81f506bd19d635989c48a8740745fd83d5181907d636d84a111ba07d42a184db180625ac8368cff0eb61c7425081872f8e3244b008bae8a8707d425088dd030e25ac6818c03199e32447bc87450d5a0cec6f08675175e09f4be38b5e83eb07d426d85430e3b061c1f345438db641b425088dd12d61ad434d8e1909b61e4c2de875d052e061cbe3941b05120a1447599072e1a62e432481810b32608422092e7115e22ac9ea88a1121a3874cc441f589422374302818712d656f40fa43cda34a47e47f8904321d507d62de83eb079a2b0c7a3854316b22ff466c8c8b0d5e0cec0fa4543958650640528b6916921ab43a2833b1a8639ca1e6c5bd0eba12849d297c704f20f345fe8c8b12062ea21e6c3cd17f630345c883d511c10f362de875d203a0f3464d8903176d0f363569a330e8a244c73992df0da653f45d1435f91520cfc1af8187079a34046018b5f1922563c6cb43cd87ce174c2de89450dd266f4c22809309065424bc181311b190d7e25088a9067e22e43a6990f030e25146488c03199e34045d78ced079a16ac36283fd04fe2554090874b0f661c743ac8847113e23d41af85432c4a58aa4a2c75d0b7a23ac2d3894518165e6c5fe49458b7a1d740908e1d0e96227ca99929f193253045da48eb84ea323a45cc8a9030e0cfc1f588b917f6300c60685bd07aa48aa45cc3eb0ba6407491585bd1922340c6678d0106761d1435684fd1bc2531490f88b9175e0fcca8498d703ed23a62a58553218522a6607833f1a0a22a467c8e1d113e4b7c5b583d7030e327419d827d076522a64548187193a303c1e68d05067e128467c990f1c3a2ee444f92df12891bae37591aa91bb013c02a80bc917348ac88d85dd0bbe489490f958313aa0862454cc0f067e348c2d68d05109b546c48c88a31c3a33e2331c6631a4520b64168ba890972d342018b4286230c445d64437a16640f48f78f351f7a10dc8f3484387723d42416ccdb080630da3eec40d2e011e4601884648e33149c74b467b8eca3802331c3db181d196e5db8403188d14961ed8c02867f061c01e43338dc66172145c6e3061100feade807923bd00f6063803d08aa0a2c01f89950b6e0cfa01fc0c7007a115414583330a4a1ad401f45258b6e5e741968c8f16aa2e8c64c8c8b06225064c174333af7e1622194c4b124cd00fe01f99368517031c01e998f018e00f4145845484eb2eb44818c00807f510413a850f0652396401f90970bad0a2e14585250b6e4ae439698af1a4216dc95c872d315e1ccccd394b50f221a1c35e8f3d2582024c19f86e7137a071cc56428b8a4a0a2a01fd4410a1e19ec72c9643212e5164a05803f0c090a2e2db84a125725f3c39687330e6e62bc6cd89e91b0a50943ae833315122f5406786e9337a6114cda99af0906144414582430cb65d32292c5890a4a16dcae887190b6e4ae4cd394b52daa1e4479e833f0dda0cb433199db0fb30c445d747198b6e574495c99a7296a68a4b6a979d1e7a0f2419f87910dda0cb438c8e2f33b51e4639b97570c3617f238cc75d0e310cfebe784a1067d1c665448ba9168616c4d0846bf9d3a1986ade87188a4b33b42c497bf0b6e1284be799a72f3a3cf4292833fb08a353c19f86610bf91496376832d0a4a1afc7178d37316a2e0235fc75d15122eb22c4c5b725721eac39680748a4b0f445ae4455807a031ccc780c7007a11542928cb5194a16c42db97cf296a669c21e8185198e1af405984312b3e2d5a292c5250b1232c465085b10b6e5f3ca5a843d292232e22c4c5c70b6e669c35e868b10961d342cf92912f3a1ccc60a96111df914966538c9f0b62327c65385b72f9e52d421e94911955115601e80c7331e00f422a80c689ef16c49af44558f5a16dcae897cf08aa52d4cd38e19087a1a74bce84f70a4a2e346e38d9b2fba354a292d7cf087a33e429286c70f222dac13e86be8a4b34b45be97dd1aed13de0c29a2907925f3c21e8e19334e574427b85251b5234f46c297dd17091496345859f0a4a5f3c21e8e192ba233d43ee8d7316f634a4b5380a50b623d6227bd9a70d3a5744362858919da13dc66f466396c666ec5b744f78f22333c5af8cfd09ee16c413e86628b13669c345859f0e6614940c29a2907925f3c21e95d10fb216243eec5c7105a16c46698b590c0e1d1c13e87dc905b3ae49308db704fa) (ReplayFast.packedGroup 6 0x1c34d334b9f80de01a42914b9da25606547ab4b91822a25625c6c2b92c890086010806b02552e2607d8090970b3ddc0cd8ec29703391470a818f057a37b25bec6dd293d2dee3f29041048908f622b823c96f355cc8244b778df6679a1cecfb107120e721fdc40107f630d24dfc6930d1a26fa5b7cfb521f92d56c848afe84573c141638f0d106e08aa5a9c7a327091bbe6ee8dd31c66066c701449b89361bbc7aa4a0b9e023e0461398d5031e3b321ddc3bb14163ce25a5c029003e009c14494009687465c7df90d48bc317849234aa9894225b24eecde913ba405c0ce8f0891c323847578e5b221508b613898c9045926f68218fea92c718342509570847f043c4ac41f5800a008a0d0c1f5034203542c681eb047d035606a8e1b034108fe0e1876b0ada27142b78055169625920d0c1a103ea16340fa80d5034208fcac1803516a10d565859392834307d43b580d503421d343c08277137a56820d0c18703ea258c1aa81a08cc3416c0c7912686ab035411fc8352b7907a63b58aa883430fac5a840d5834207a406a818707ce1eaa06ac1a103ea0d5411f876b0e9a51a4323878525f61ad435c80d48b130ee41f3435583d206840fa823f126657843a2876b0e9a191c8e787850d6a1ae47148035045e0d5211fc1e9034207d43b5874d12c61e1401a979d16a107a60d08b53279219842c48661168607ac0f481a10d7a07d40e185b70f4a642cbe7872f27d667f44e2869925c61214a14823f08c52d4e0e38b438cc206842db8e9d0bfe275437349958ed61634aa5466183ea068435e86478ed61d3424e80350f090e761c7918686ab22241aa41a1830e0e740e181a0873b07d45748646834306841f58e9d0739191e0fa81a112c62b848c096670b726814772439d96a203ec33041a196aa2d4c0e1839c833f191c5a181a1033e3ba21cec18716a6150c1ce89952d22191c5a1cf49033a41424cad55516a50e762a18b5303ea0e742a485f30bea2dbcb488edb038e07148f291b121922d0c9129051243e188c12f810908f626525b7c1eb2b792d4e5aa818716a52d5e33793fe96a707d41ce8e9d0a86174c2a481a916ae446c8f291b116a241440b180eb03ca097c4ea803916a6206c300921f039a3924a13921896af07d41ce8e9d0a86174c2a481a9039e057c5a9d11b23624324a499050873b07d45a9839d03862b821cec1870a862d4c0fa8549035247948d881c3038e097c864839d240d2d4e5aa81f512c62d4a5aac18707d52d4e2dc87d094df27545a842c394de0b0c85e838b23112d4610c8f9d1e22066c8104b4fa49a491c2ed9240932b05644ca49c188ae27020c9d03b220e064c8ec4b47a19a3f3c8f59191208646e25a1d05f1eae066c903405980b246fc8be82e11f752cfe0c78f6895d316348c04ae1806a4602558c68d28891bae36d97a10e19081610286eb20752aa62cc856e94df0b0c1c48387213d28d631d9a76946343e479690b69417065c0c98ec092c71dac0a249559ff640bc1c7903c869b511c01c834d12c509461288954873b05641ce49ff903607924f4c98d058b47ec8228e36856b0ad4162869a93c700cc98a99e4938b1ca4396856e93830a0c4a282ca847f086c11f8208873b0e241ce49bd828e0e924d8c6bd2f3926561c48e269323064c0cb8ed28abb15842ae46f58dea131c2658fde92ab57247db815b1fe92516aa293370605240e7648f7d031e3e82475d78f218123860b28eb69117222c84248b98fca4cdc41d48af8b22163c04248ab8cba46a2450d12b21164204841488b9ffa063c778484b90962daa440c0cd110122267d58da0828b04c4097958302891e2e2b6878b0ade121cb0d4881850e1af47828f0d0d352136911854f218d20d603d958c8fdf05ec2cb47b992da5e423a2c0691d4518fe02282b72e190d7e9e28d1885bf5424bc842758b4209d2151c7611bc909d62de9589337107d619f874528a2174c3a2827506be07d466f89df1a0a136c39083c919fe18fcaaf8ccf16be1d6c3c786d11806126427a93bd0d62029443f8889253e222cc1d88350f72135413c82df07e602dc5d793e50dba0c3c18682a32cf208440228cfc8c7f1c8467f875b09b60f2460186b519220f9c3f78baf0dba0c84a91863f0e191d1613a835f03ea0cfc2e98d010e8a008c2118519171d1d1619f82751a0207d44ef8cdf09f2174c354c519250d09d63a282750d520cfc600857928a22ff4605802324fd1d1613a833f0d5216ec2e9835f03ea1d343b3842328a21eec28c868f171e0444011907b024233d213ac275181e1aa419f835f18021d742dd85a70af21d14605872118122ff4224934512451d1627c851e8e431b5c8364275867e1aa413a8e1d113e4a7c9b18e1d11462324a1d8cda84eb061c19f86a90b7633e4647875d1206323c19f86a90b761d7413a85d306be07d4666872111424baccc28cf50d6a136c36e83e706421c32390c5d3199a228467a84db13220f9a38fc5ab11011aa638f81f506be1d9c2078bab0e9a2ffc0c387bf0d52323466e83f30b4235ac29387208e3f07d419f8bff19d61d744ef8cdd0e963874090884d113e54cc220929f19ce391c3a2435f8e3e300c38f8c0d067e22ac2dd871f06be3024224871f03ea0cfc2e9818707d62fec1ea921728624bb423484672536488c03e80811c2207dc90e85e72231)) (q (ReplayFast.packedGroup 6 0x29261309680943f1284c2f4a0792264a7c51f9a3b149d00feb05803e93f71d04c728a3e93ef387c489929f26b2598cc2049f5b1fe1d0c52e49ed94be171c52d49e187aa32622bad1fb240a15d48af449b89363c024edd81313432bd457289f515b102863558af1159e253457a80a115f5251e5668adb128e2b740508ae2933f265449287c7133763fc3a18af4932b2bcc9b18af692cb1b14b31896526ad25de2e68d6492d7284c50f8a21141a1d0c3cf98e486230c445ae47d98fb22d7a4b2c75d15bd258e00e877506ed25465958c4516722c8cc758aee857f007415f82e884d709ac8d74935a6ba60c20dec1b5037a24d2062d60b016602d41818029018924d65c28fa291bb3c94b0586608293052480f459d8b9a172c62c434b8942062c1a5859c91b7604c50a8a13143e28743ae874331391fa62e584051879108600e95cb2eaa063404d80952f4210823cfca0f080a28fa3b0c5cd0b9629fa330c6611ea51d1e2e38af28e7300742cc953c8e6f306c3d84731b06e295a395c33b25dd1bbe397899a8dc72c04355c3db159d1a5e2028b928d2b0ffc647442192c61082347d71926ad08b650a8a1b14224d9c51040cd82ae0332113c22d044d1a265748ae085cf1b4c173401182ae00422b7c1570add191e4ca86468c8716cc3cf461781ba1fa2249c15909250cc62df83308c2317dcb0f42418dc60902156c2ad1ecd183e1a2943e8c1b271476e460b82ca2682050c5b5014100460d680108aeb00ec4fb456f835a502226bc761268d12b63968964894703ac78f449384aa63ea000c19d000110ee2e49526885f0ffcbc543d38e8e51ea17bc103091e4df20f3c3d31ba9041e0ae81e6806b163401a40d58046299a00ec01d1bb6182c74140a3b33a298a046d0b1141d007600e808d1c52023400e80a32cce1a24046801d01461a3c30686110c1e1c3408380d50efe59fc75295e122b603cc68c93b908c62a8206ac0d5003a1cc439c860b0c1a1cac2568782820f023405181a103e1035604680a301aa39fc344801d01460234b3387310d1e1cac38682f70f06699c8ad40d581aa0234714801c81ab023400e80a32cce1cc434787390c161a24306872b0e1a041c06a82f709ae1e0a17bc68f011a1a2400e80a32cce1c3401a860d0c1e6714308877f2cfe3a942b74107820e023604696fd003906ae01a8596819b06ac0f2408d885e02344ea86ee811b00740518035085e123c347808d05ee124ca4184a30876033434787390c161834308860f0c2e24d4cac96530fde4f5c1148a48894765644b54493811a0bdc217868f290610ec00e80a3006a1a54249805b12d616f42e0804f206a276a249c68f290610ec306860f003a028c01a99c5091e1cc434a87390e56185c278804f117e03dc6fc83eb0c621e0c1c08e9f1c150236306801d014600d4217848f0d1e0b444fc808d094510be00e96fd085e007405187310d1e1cdc39c860d0c22183c395849301aa15d401a8d350b1e1bbc1bf86311d3659fc078900b0c8515d62ba82f7003a2dcc051849300b61a3ca4189de8aeb028c249860d0c1e0074ce280d5085e1cc434787390d12184439587070f060e84b3f8aa11a3266b446d8e81070515be5508d188927007405187310e6e18343078493006a163c3778e9b0aea118cb0593b889270074051868f290615bc21d442f975200743bf80a30d1e1ce430586890c1a10bc00e868f290610ec05184930dde0bdc01a8b730c2d124e00e868f290610ec24980a30e621cdc395856f1a6a1644d12808f175d15be5b986171d7912b61be827134a910be06a956b07026954503870c803b1cc439587852d5a007218fc0fd2d42267a00ec0a3003a041c3a2896a820f028c0f8401d8d2a1cdc00e859e80db16f42e089da803b01b408382f70dde1cc4347872b29061e043c293f904ee0c7c21789772ece437c00e442f819a182c30694a50876028c34a842f00b617044b585bd11ba276a217c60b0c1a529421d80a30d1e1a54308860f0c2e24d486f88dd27ae18c41f3431f814616e2036c1070146376c347860b2d2a01b46fc896b2906134c20a84ac820f028c39887370c1a183c18f8e9b2d2a15bc02d86ab0e6e1cc474d856f2d2a376c216868f0d2a182c72b84e71c4256d46cf89ed1b02357c2178e5f1c4a041c6fd8dff1bee37bcafa8dfc87df14ec093431f8b720334bdc40a381465bf418f80a30e62182c306872b0f021e149fc827702e6529401093f2863f278430040a38d2a1cdc2cf85b71776028c2f982f70e621a3c3dd843b0b1a17c45b986890dde174c19f89511bf20c7c383930f17023a9218fc5930b2a1dfc18f86f31cd90c7e2f885f30d1e1a5c39c860b0d121834afc9a670ce25224ab5831f07dd028e05185f513c31cac39887850f022784745902313f62faa4f0c72b0e621e143c085d3067e05dc3478689174a4c5a051c60117761bbc398860b0d12183439587810f0a4fe474f8277294a4cf428b97671d4e007471085b70e621cac3c0878504ee2efc31880a313c12efe95b83f0977b0dbc1654bbb8d2a1cdc2cf8bbb0b1a1cc434787bb087617c45b985d32b7a6814bce807b2d3a66b419f930f1d792eee39b87311d3615bc2e9872b177a03e45dd8784977b27543004bbb867e4c5a5d7c68f0d121c34d3380b097531cc439596fd174f5ab43c24ba5afd6) (q (ReplayFast.packedGroup 6 0xda2048c08b0c02143c28a851709e616843a884cd0c6238fc3c484670c921c1437f86f90cca5164c4f809109be15cc4b982850d3212942538187137e0fb41658379043a05f40a18032937f3c345618a3f14ba297cd218a4e850b1ccc632842b030e4b8c14281ff305925ce5498a85154e29ec3a184310932392a3caca9d15262934c2b8a568ae7137c300808b0a2e145431887890df2199437f989f0c92143c3a88e3f045b16842b98a330ec208b22b9ca9d152629345428a2108762ab226fc6010116145c28a86310f12516437c86650dfe627c3a88e3f0a1e119c26687330ba60cfc1b4c59b18ca10ac9c489c7137e05f211cc1870f3d022e11c89730c0216844fa90232e3e120c3b5852d170a13cc1b4851d011620d437787890f0a53b4324873f0f2a246c46a994714ee2a3cd0d8aa281172e1453d8aaf15262a1404599f30d8e246c55388d50e9e1bc4324943886d327d4c358e0d204614b4b28845909c2137c4cd81cf25c6051c0c390130ae62b343fd8a4d147a0da452b49f5a046120c3b5986b0a5a1d445d7896517b21e1439e810301fa052c1ba9833058e267e561920692e708e4300902330d6120c706899f12e527b64b28b50933f61ac3009023090614b42889651175e06844cdc115282925cecb4897316a225940d0945292cb1dac3a8878506c6304a392cb35161e10c459346ab98ce514c31042398b4208e4355872514ce25ac0c38a0692c31b1460d89ed0f611c9611c8a6a8d5708e45c285a114d606a460d879f0d562a64547874332011aae35589250f8e27d2355cb09339229121a0c341133508e62e9833f163e25842d08239133e2b5a11cc5d3067e2c7c4b0860109e6142c28884a10b422b5c35086c51336246c48988d5253e1bc44b286490f1218c435f86ab01420fc493a8239183e10b4105872515712cbe59794f516a12c7e2e9833f0c022c7ccb48c6c963f25842e9833f0c02142c28884f313aa4e246388c6f163d31c674e86bf29ea2cba637c6a1099a18c43ac87690f121924ca394ef11ea1fa4cd849618ba60cfc581860112c265a42e9833f18d927ae68285c919d525862e9833f160618042e9833f0a1614444b089f1082a222e4ea93892eaa10e44f58095031a043c63783eb17c6222c6c64c6f8c621e240be8f5a93d72a847e483eb099a18c4a8087350ed21e2433889eb2b8655aa4b0c6010ba60cfc28585110942168463789d5271218847a184e3295e309c34e879b123a202c63889611d3a2cbe2948b2f042d31c61dc82fd18e21afa4b0c28d099a18c4a7487690f122584bf7826b023e069c639d9a119b531c63188eb10f1209c430f952a98df198c1ee84cd0c622dac3b49a710f1131b663381510c41319e07b9488965f06ec9aa46439b0e36c45978c79197a190c9e78e2286ab14a4b5691f8803b00741aa4b4b803a2d2a632c01d2bf52dde00e8b76937f00744df43bf803a0efa2aec01d0ab90ad600e82b482db00740b64c63803a36fa460c01d11811c0e00e870298c300747a0436d803a0db262fc01d335d317600e93a490a300744284c59803a636a174c01d05d1315e00e953c98ab00747264c51803a5c2a280c01d0a01313e00e941a989b0074c234c4b803a583a61ac01d27810bee00e82fa98670074ae64c2f803a5a92178c01d05e130a600e951c86b700741ad4425803a1092613c01d29f1309600e99208c37007430d49bb803a26ea4abc01d12ad024600e8090982f0074bb84c13803a60f2606c01d3351301e00e99aa97ef0074a004111803a04425f9c01d182d2fc600e939297db0074bc24beb803a4e625f4c01d30712f8600e97c697b700749904377803a0dda5ecc01d1fad137600e84dc97af0074ae54bd5803a5bd21bac01d06e904b600e812c97a70074b744bcd803a59aa5e4c01d2d0d2f1600e960c822f007408b4bc3803a57f25dfc01d2b2d025e00e80968d37007434d473d803a1cf25ddc6a1328d2ebe3b584cc975310046244ba598c234b465786ad07aa640a5c4d8ff155d10ee21d934b254528161fb98ea811763fc502808a952f4f143ae8a969437285450d8a0d264a28425c2c6a10d5a29da389c7b10e2663fa5c0c68d0d261c1a59ed7df03612ce6c4c97de8e4b3e6448c891310924a7cd0a9a350e4a3a5a56bcb1f16711c665878b3d165e2c9c56b86ad0e312b8666e8bad1d5a33e21a6cae1178e58c423f82610699222e0dd888a837b06f45f14b23825e04c40178b2296e708dc8524b2b894260d2591c08108712c7e1068c4496131014b3144d78e4a135a519d371328a29743a1879f1466562c5224a338f3e289e3a19638944b0f3c4c74a23948e28cc4d68a248f6b1e7c3da43d987b2289c1e78a22960f11fc617470b8d661c2a577c5cd19bd2ba62e58d8c95cf2acc1ee8b0095a31adc141832120225f0255fcd0319ee311c84a8d1b19d2149ca4095288e572c3c55f8ad115ce2c1c58483fd0e552ade48d897f910a390a260c6ad164e2adc59a8b1f12fe029421884990981261e00e960b171202cc3878987060d2b1656f840315892b8e2e9833e940f281c4fa4ae195c23ea40d981af1f292b868719142841b2bfc1068913253e4b7caa98e230a552b6ec7f874319d92b3682f9235248e14ec52e41bd837a3632550c3ed15863f2253fd60b2b7a0c0c03d89ee818b02d4bcb807b0189) (ReplayFast.packedGroup 6 0x1e0c7e48a0d0e9e251a0e9c6650ef21dcc0e94227811616542c9808f111a006ca28999a811f006c04594510b2a164c2c685f10e1e1dc4ce987790efe1dcca2c8c4b17a6023c11386db28c629ccd0994e10c0a61d499184270e720d14af98999058a0b0c664884b105a30ec62092f717e9089e2f8870f0ee616343bc99d30ee250c40e9d6370b32062c39c842b2cea4f5a047c08b0be21c3c00d83c10a6100fe1aa89ea8037022ca2885950b2616342f88793007e5184a31962d07da2b0c250892f2b46119400d802f00625d54c6996cd049a2b8c3029459010a1c3c9728273058629645118a42807f022c2c6943128a216542c985f10dda1e4c2d08557007e1bcc44692fd0bae2b0cbcb808f03a61ca439a87772dfa56a41bf815f33264284baa934312de1394be298ed044e15d20e9d7970f262b0c1878bd303a61df40b6886933262a84baa896f05c65f1496a41d3af2e1e4c56185a120521e0c16b873f0e9e1794ad4879d3326244c9a1896f25be2a8496a82a4811f1e4c56194510c92199433787790efe1dcc87a8c4b17a62a840e9921b12de0b5201fc08b0be2164c2ca94510aae1e4c2c694310e1e2ac4ce987790efe1dcca2c963718962f4c0478ae3007e68b45eb85993086301cc108335068e0804c6183d913d1023ece9870f0efe19bc558879328a216841e597db011e0faccff88270a61023ebaa877f0692630c04795d286935d543b983490a6316645df43498e760d249ed808f26650f2eb1b86490f260fb456185e51ee6486c5c3879d12360f2c9ea8531311e0b14858942e8aaf105420986dd194622343878ab128b2261cc2142d585aa1cac2ab898f15d9155e60e872b131e286458b8557159114c668b898f19b50f2e6008c8f07962d72292c40515e913ee5788e3b1579137e377837e894f4914919853b20b511766518be1286e4f9a1e2cb81078d0da63a7865d0d7619121a6c53109065d94a2f988c863f68ec56c408b8b6e022a134d7bf034108f6a6c8a6483070cec09095c48287309c20c40a18a4e19ea045c5d30c02022ca6c80a12bbe060c11e963f0a1e00f45178a690f1a28fc52d8a4f14ca29640a18a5e847b022c050952d2682180404580a12bbe08f451794830d8253640c193a914d228fc52d8a4f14ca297452c8a5f0f1a2e143b1833d093209fc30485270e8658f211ec601011602840c185d3007a1dbcc519886845b0254bc34183abbe103415797012716060cbc3996923bd050e30486cd04fe1ab424c92a512f1028605081470115028605086010116019c45f81432c7e4e243108a0e82870284507860101164ea4cb486aa81430284300808b13aa16640a18146829313ec474884c828f1d9ccc04143a8a21d9ca96996917b2399c5e98b5081434ea404540918272311a045c091011629a2048c0910342174c19f8601014211740d087510ed650e48ae8bd50f0a0c7c4f640a1812206842e9833f0c02142c2888bae8123022c53481470c02408cc3584830122145c0a180a0828f18040458147045a2c04d0e897704d208f474e89d5271219840a48414847b1d441d1823c84d32754ae1866129ea363211ec9770f0a1da455f422d81162c0430085110a1e142c0458147045a3a744ea9389165d08b626686310e6a1da43c489d5271208b420a888b07922b0c1be94952c5108b6d38822d0b96340a116ccd91a06311c5b48139341505264bb89d51b1a0ee446e8149080a31ac0908bf8828f022c6914091812265a4a294091a5f6266a045c60101160244116834d0a2a145c4dc876b175e62040a2986b27fe2d5c0a3878904d252841f49341030e0734527823d30a22b321a6c22d0122180404585150a2e2ebc0d0422d8c02022c048822d0a1e29ac4dc84f30b42296451f8a0f14ba296c5319529267e4702116c22d0122180404585150a2e0282116c6010116024428a851730d6050e5d794a90f121bfc37c814281432ebc1a64091845a0284048808b0c02143c28a851706d2061c1f58a6b14b61b4452c86ad025227540c083c5310230742538acd14ba1fecbe483d93121129e60d83f308265f041ec94d2878b51249b897b7087200c44ad97c120f90da63c486490cca061c52c8a3714ba298c5128a4e845b0284300808b0a1e13cc11687892cae29ac60d879f078a105452c8a5b0932283c3b08b6d06d10f16535879f0b42166c63383c5328a188450a8a131422171c51343c58f3e5124359876917e210645178a1b06d31d84792422d8142022c300850f0dfe199437c989f0cbe192411643558b962bba0a1c59b077e1afa050c5d3067e0244300808b0a1e145428b81430f12595c1b480a1069b0fac35f40a1869a1e2409489d50142129c1e48ae90a490d363c4812904a20e543769371008a1accb8f978d0872014c01890a113aa319cbaa8f8317e20a5c1438419179a3b1c1a68af306aa171c57b436982861e2409496570cc60da41e284a707d652247e44301a8e20c0417d44a784a21bb44ea859b18ce3f2473383f116a60efc14b95230dae1bf498284671d8e42841a643c58e4a1c621b4c789025209443769371008a1acc216971f2f1a10e40298719006242844ea8c672eaa3e0c7e48bf1052e0adc7338ec70699050e37f86f928b2197c23381430eea1dec62683690b3631921b4c3c5050b166463041438df2199437f989f2ed2)))) (q (q (ReplayFast.packedGroup 6 0x3eec85791db0c86176440b8a610fe617f409183cfadfa40ea1ccc3cf149d064e00881d523b2064c08a91db0bb22984ae085fc832700447af8a3e8023476434781d5032606640cb91b11e665b7408780112a4a23cc7af8ad8802307540c980111c1a42ba008c1d5032647640cc91b12dba46ac0d0837913ce45641a881971e66582c7dd80df026600441dc91db0bb21a2401e4011826646ac0b1868f1ebe46fc1cc801110b20a5c40c97b931120792347c68f215e06bc8ed468f8352476c0d981b51f7646fca92867b022a529c04a903b235606341dc8fd923620d5c51b467baa4a582c540467982ae05748579525207519de040865985a25ee4b4689f90caf1adc5a546458a9a2822321c5d91315184e2ec91da8bf727447cb45e59ee23c442ee8f6a8aeb068451b45718dba4fcc446870c88c7145cb4e434d869a163423194390ae2070c4e2434d8b1a118c3c4857102ee15d42c684630f1215c40bb876b0a2a143c28b88d707d20d322bad7eb0e1d15c62c6876b08c650e4396857107b115ce20c937b060d15666aa8d51161a34ac5e0875b1021155e1c2992a88c719b42ab865f0b1a408cc358559022a15cc23197cf2a06022a2b9d86b0aae143cc0c999702d603cca2c45598aae19b4337865f0b1a50acadb860122ba4fca2abc58d069114c60578f850a7649ca292d97f14d113ee07d8b8c89cf0ff4b9744d5b15210141fb8c9c898314e42c144b9a60607f499c985c8937266c31044378d22520a213cbc5282d10862c6802287b3022c2fe43cb8716462a1e2d11d18a10da65bc890e86ab1dac1bb918086930144a104057a9da1d3c314805730b60dd4d1143418e6a6602193c42d2e3e12e424b82e389e24f1c27342d789aa2244aa842d58ed6304a161c08b0bf50a9633c94430ced0a2614489d68543038c2648996844f056c084890f0a725b2210bc07b295d0836558830683a75a2427486e1338903562a98b12811b42ec806401b811a061c00d808b0b1a0354011808d0b2a17c40e98cf903a6543c0118c491a0a2c0c29387430aee168409c820d14f62e2431089192c16228cab68540841b570c10b862083a7543c01185770b42074c113875f0a4a4d6449287c70682083456d422794860a8456e41d38aee16843a198ff12264a7c1528d3b141e2bdc57884fb132a149ca65828d09422fa437481d315f65e84b7e8599159e20dcb058bd9068a2ce43b98226854b16843a198ff12264a7c01182a533922b62152d50f148a2b7c150c6212c165bf45974241977e02aa10bd60b042d08363628d3b0e2e15620e9c743318a68ca06ac08d0036022c0c383a70a5616342bb950f01aa4ea4a6c94851a0233d462281d315962c6c59b897926960a8a0e9d39f188903566908c450f26074c06a820d1531074e56b8a1c81ab31141d3852b273d023600d808b0b2a16342d080d529b202345718a6705aa1da43c982d713e22b0c4fd836914c5023600d808b01aa53642ca85930b1a1e4c2d0950f011a074c150896f079609041aa83c516060c74bef8aa085431e4c2c694d92a1e168404684150be20a8458182a50c850a863c989db049b493489581af21a9074e3c9858d29b2543c2d0808d082a1da415089e112a20b8cb7e88dd03a60da49ec824d05865452152d6fd11ba17241a486e12d12582c9aa40d58036022c2ca858d0b420a9457180d514ce0c9c16ac3f323be29ac52e87fb0e86033c16a98fe864f299c3c982d713e22974b8c93590e86375a152c1470036022c2c6950f0f261684152808d864e0a84046873112d50c9e20a924d225643540d7896b11b62cea152c01b01161634a8785950b2617c43c982a5064e25bc1e58355078a2c0c18e8aa10b365d5407a948b338a3d821e5c9f12162604a1e2c96f082a1634a8785f10f260d5458196fd09ca0f1453f89c1044e02543bc877317ae06321e2c3ed154255bc10c4355a1622682193c01b0116163415284152a1e16542c985f10f26168417183271606190c1aa831d2dfa5d54bca88dd338a13a42e48348864f5c6419383410362582c5ce43558036022c20a858d054a17c49268b030c861724b7e85a12eaa67141a48b2b09d25ac424d87790ee610821a4cd5d0e862e92193c6a10d8a560434742e387da267a152c4152a1e17c43c985a1054227844a896fd0b365d5446e99c5054a074c27384e927b25ed448f8be307da0facc0f82c3049a1e7216bc9f70f290b56489929f12c10b0e35686a71a950a969878d7d12a217246d8424d8e861d046c94227adfa02aa0e9cc4512a2658c295401b80360fa4723865f0ed2022c2f8858d0b261654b2f870f0d6e372c4469a1f048a5e84823408fa9b653b200dc01b011616542c9808f111a074cccb81872f29074e113808b0b1a50c42ca8593011e175c44692fd003651442f887c90b42061ca8793432dfa166c2cc81d3049a1cd43bb83c52a1e057c44692fd286242849a185d72f2e63b4376879307920c9c1a882a50c260b5466491970586095c32c847d08e648da16ad0a1058a057cc7696311f16282c23e9a6c858b2bcc55e8ad915fa2bdc9928b02854b543c0af9431214263b4c3f82a5145e33248cb82c3207e095c21b93b300ca216c472839b046e195a161d63120ba47c49f790d2854b14a49aa81b1054a130458742a58e8e2b12126c79317b20fc4a5089990586) (q (ReplayFast.packedGroup 6 0x42bc13b96fd2076058c03f80830352003c06385df23a627547998a810556044a004c30b022a0022239d0af02b20e548df8f5f2e2e3cba1f7c3ef23a50f3e2a991da8617140c8e6807b2b7a3ccc1e79107061611c4236847323aa471c8ee866b30fd0f3e79991db01ca00dc8578277049e06a42a9850903a23eec267970f0fd6200495097d1079e4752284c277215e05641ca824f035246fc7af89c330c220140d0885d2e61140e8e6827700f606a425581cd220e3eec8ed8163099e56f47998087185a12d67068a80861709dc25590af02b20e5412781a9038a071c7dd8f5f23b603744c484cf06150fbe2ef91da84ef21b48d583ef04ee0b06799910715020654b6e91b084ef46ac13b91dd058211e423991c7239a107c0418438858306a412791ab00f6020c03f88d722fa012c137915900760fbc8838f3301ca4ed4883815702ba0b0485743ef801e24ca0b0d03b08d6123c244848323aa471ccd291cd02c21074267854b089621dc3f9812507de12c61a881a08957070c2194435858e3c147868f3a8867003c0f8401f8aca157c096400f803e003c35542c19c1a40ea007c00f002642ba150c68f03c5007e00790af0ba6007c8ea85f30be2383488391d320761a3c076815d086a10cc2558fbb0582158c8e6846f054227fa255c1cd0cf510ce21a801f23aa17cc883800f215e383481d815d0be2474c076868f23b6174c0f1881510ea10cc2c58563239a131cba3974512ea471a21ac5490867007c8ea82c1801e089ead490ae803f003c85780510aee022c009c1150386540a007c5d30266004c88386ab0d1e003c8e985f123b647542a682270116013c00f834905a2254c799803d032a238c8d8422780261aac00791d30be247548ed854d01160d244a140ada8524732007c00f002613ccb7e8600801f004c88380ed0d5616840ab868f0ba639f473c903b0212089c7998a8103c659a440a881710361f9c3fe87df0fe621bc43d897d2d6a048c2938765067224043a5884511da23dc44f82c11f76013c04585770a8211d425897332dfe02b440e8509001e1a9421a984a85835d24830970f010e12ac25a9335014d089e81d822723aa582c00991db086615542a88109220e03b40ab868f0ba639f473c8fbb09960b040f19669102a205c3f388bd06161fcc8338123120224949c185d08583004c35591db0866154c8e680550a92441c279868f0266174c0c891b1096e238c00d979d05820f7c9b58ad502422c9225bc03d2eaa074cb8444338026441c07681570d1e174cb93890e859f3bbc0694227802613ccc8f40d3ac163eea05fc4332399004e0698013017e40ecb7e85f8817f034c8ec801323a602fc7dd82cf02aa042425b8226817f004c7ea975d165602fc219d71f238d0b3e05f91c700265d5c81d80d323b214e48ea848b059e3f54bae86e92e9d0b3ebab903b23b6004c8e98fbb0c463bbc8e680bf238e5d5c81d80d323b214e48ea8013083e0b3c2a497512e110b3ebab903b23b63eec0dc801323a6132c2e9886b121d034ebab903b017e471c00991d30be6476c8ea847b01a63eec3118e772e3e4732069c0f3038a3f54bae86e923765d3a05fc42d2eae02fccd285f333b502febab903b02aa004c8e980d30ba614dc05f960b1e660b3c00091d90be6476c32291d4817f004c8e9853701a611d42e98fbb0c46140c44c889510e21f9c219800f017e06e48ed4537898a5d747dd84cb23b512de0ce95672e95034e25882268027174c08085f70bea476c8ea91d902b6153406991c70a6e11dc2f1903b0d1254ec0098983096e089eaaa8f3281a7476c2fb91d50a9a17d48ec85d30de6107cbab903b0bc611fcaaa91dd1e661874bc0819d17da089c0d481b901a63eea379d1db0bee47542fa91d90ba6473423885e30d7f5d5c81d468983525d8a2f1c54d0a7204242f1941d0372067434446ab8326441a309c41f2e79178e29c8f16855745ec40a4193a3b2184c00886ab0326190c0ea868f0022064c37985e30dfe17fc8ed86f9055642bc08a95c085571afc15546f982ba178c24781930de6004434786f92d1642bc9e581230aa61fcc8e6881700aa078c06d86308df31d442a486f88dff28ec06387510a925ab481d86f9a79642bc0a5855f0aca46fcc19873c8bc7064c00891d90d1e47542f190af23b615341138643ad5a40ea2f1d1d923aa178c379819300221a3c0ea814b0c8646fc2a486f90ea260cc5e491cd08e21bfc2fe8a168dff47648ea85e300221a3c0e68fbb01be182a37cc5fd14751bce1a8819323b21bcc15590af022a1be48ed85d931ce1df401a858d23621ea45f246f9832604a481d91d903aa47542f185390bfa33ba321d6570bfa031a155d1bf032604a481d801123b21a3c0848643121e5ad42a4838f106a393c8be88d702f6475415585e31bbe47348e387c52cf64c42321d03b02ba00448ec868f0ffa205441291d323b6190c7428fbb1cd63cca379c35123b61afe0c9814b215e04a481d80110d1e1afc48785490a9a154c8ea91cd02f61dfc3be87772e2624c4b7099db0c52674454546bf8326052c857903b02ba00448ec87fd102a190c74286899f76582c7994193a3b2064c8ed91ab00221764344835103aa29842fe958320760d5c8d883b907d61d3403a46ab8d1e283a344c1932356058c00891d90d1e075450781d1039e) (ReplayFast.packedGroup 6 0x1a7ccf64355a51a5cfc93d4341a3160e2c8f2420d8dba0832185c54f1fd10bfe7d984c923390b8e4d58579135d0b8635699732c290b66363994a85af1d9caa542cf8a5a1daca76411b8236695c0c642c18dea49da155d89324550a567dc84c923a100ae1968e2f00090096012802b005e00c414a808285434c441714277b2ca1e6212bc75127b61cf2113c3d532ca5872102c7672aae008c3c341e5a492468c16c91d683275fdc23241918e9661ba0bfc5430283050453441618da64d320a0c543073205020a7c5cd0da202ec16b41418a8628da078d4312bca1e02069c33d0ebe1c2205fc4a1332e1b6c60b933c815b00d44b240a98e9a621c61983c10681029e1df8c58810f0bcc46040838d6a2fda02ec4270aca543a023c6b51a15007e21b95428033043400f814e80231bf4381400f806a4baa004d033342500160029107001210ca002c0190022475400486790d1e003cb7e903b150206444ea960b2362476c8e98fbb0996177c58a86eb09d22cc400281f52a1e12dc59990af0772287c8df8ac72d8a100c40096b480331a3c0048a0e80231a3c004800f23b6177457c4009801e00447dd805d23a651e400491d5008e42bc8ed854d0106441c2ee80191e6603940d4800f239a15b4238805b0c15017600491d508f6020c88385e700323ccc0728047215e06a400791db0a9a182c160814102c246aa00cc01101a50026041910700ba0fbc0419107008e42bc0088fbb001206a400a817502f640ec8d58109010e46fc7af8019100a1ffc3fe885d0fe620544c98641349e45648d889711e65021e00881d11f75017602390af00223eec00481a9001e021c8e9801502ea05ec81d805d28f2243c1e791cc80bb011c857903b021246ac0088fbb01ee020c88387ff0fe619048d880a700ba0394799804700223eec0d481d1260e0812053c047215e04240088fbb0106441c2b781d1237d021e0419107008e42bc0ab80111f7600240d480ed2dfa40ec08491db03a246fc2b791ab02f6021c48787fd102a078c54080f1059e02b2043c047215e5bf481d81090106441c07680111f7607448df856f235605ec8ed81570352003c2a4855300b6473415084850555011e00881cd1f75004604191070352003c06f8011008e5bf481d91db010e42bc0e7971514c220542ef87e723a62754799970f098a16ec79b988714bd021e8ed80a70106441c02381932dfa40ec0ae801101be00240d4800f0212021c0bd80a905561df43bf877703c647742ef91d31e264734bbc91c708f23e2412e825722b245f40fe97230b320dd2054c46b090a39dc8e640a7808e00d4023822723b604cc00780c7008e020c88396fd2076004405b81a90bbe238c8e989d51e66029c26284cf0b7617048e68a9d29b250c2053d70f0c2e1fac14b87f507ce0d440914087a3620044041910701be06a475f91aa808f476c041910723aa0594008800f0bba262c40c88b5010e11ec02340878106441c00891d502ca17744c58819116a205c3ef88150fce064c2d080df0352003c73e8e7923a6275479980870152029ca66970f0d6209ec36a987d08ee011e2c38549018d00460419107001e004485781cf237e476c02391d50bba016c2a480bf23a6275425a40bf8bba059423d8587116a5b12023c011215e476c0e791bf00a206843a88083220e02dc0078e0d20762a040c889d52362474c2ef84cb00b615942af98870c6605fc483401183421d4404191070022037c007804723560b044ea91d3017e4754b7e903b032246c41b191db1dde177c60391cd0ac2016a05fc083220e011c8d582c113aa474c0ab81a9001e179c23d805b0a92161c45887fd121e190a023c083220e055c0d0835101be011c0078161017e5bf48ea814123a62754799819523620de48ac89e733c2573cb618471238e5de48e6414182ae06a42f3847b00b615240a094230b0d02fe0b083950106441c0ab81a920762a0401c96b513aa200c8e987ed017e07945b740bf9c9223e405f41e58106441c54089d523a6068400481a916f60b4c83391da82c30e5409981a10106441c008800907163d7c8be816120762a045bd819105fe46c4bce859b056905868ed8083220e003cb7e91d50bba0d5402d40838106476a08ac487146a18ec3c840838d7e07147dd811523a6132c311808323aa05e425590af001206a4007815502123bbc8e68055090a50a4b968f332e1e1fac400813d0a924baa08ac1c7237e07147dd808323aa05e425590af001204042478faf010a45f418182e112bd020e25590af0352003c2a681c51f76020c0b8903b121e010440191d30fda045433b8f32822b06a4007970f098a25b2089c1fd2e55020ebab81c7237e07147dd84ab215e15342bb80092076042402091d3020205840428faf069245f418182e112d10026007807b00fe07dc8ed8009220e09dc737903b007247540b3830b049e01ec0d4800f0bba26d404181cd1f76037c0f2881910361f5cb6796c308f647748e391d3083e58d4333984c810700248ea91070bba020c13b8395001e3d7c61f40839cde40ec13b800923aa059c0d481c7039e074488390af23b63eec2a685dd01be0104be891d30ffa275440a8a8103c5002603f807b001e07dc13b91072dfa40ec00490af0212093c0d4847303a23eec06f8083006a46c41ab81912659020e88391db0012))) (q (ReplayFast.packedGroup 6 0x16842544061b31a299a02bc06114d6015c52e80eb020e296c36392130d461bb414085af33e6072cc5e93630c92246c46a86f704c2297c442976f085a1dac29680890b1a0b9a044c499110a12fc04f976f085a1e3c28c85b91d5612bc0c388e701121704529829904fe20fa02bca5d01d6041c52d92130dda24a4492892b110a4f5495987c70f9a62f4069876b0a5a015c2d09103285a061c53086990d22140c52a902330d6504473d81cd0386073c51798190612120ccfb40578a5a1dac35191c12ede2a9421683132caa015c22086490cba243455543138aee1634c988a6081a724943e3892911aa224452e80eb020e296c24c86c724261a8c37898bd0c922a6c2e38d6d09a22aac220876929a228bc0c38a4b01a62952075c10714b6484c507837509ae17341898a91127e25040758b09148503ae2a484990d8e24a494f889101d61344677844120450c4e0838a6914b6283c26b84d906ea16342e68499242616bc18944d9820e16e4376851914b6283c26b85cd24262984881928289af01845354375941e296c030844d020e12649098a6b029e28bc26b83751535135e9098a5b00c229ac24c86c70b5224a4492889111aa1f1c2688bbb317a1104324833314f911362e685c915390ea65ec841486ef1c34943437589324d8c6b6814f12522aac5368a2e86271b1c189891b12521c4a189c76b0d8e224426884412ca90b9e02b8a62851f136409c85c90892135a0e5c6a3126a62f2030c10714d2041c14785b900c25214a9681cb145e520c34385f508421d9c9098a5b0b422974a6c84990e8629942268a630e9e18943c087850cd60d6c3078df1141e03c452f80bb08923f7216cd96926d10a3e0838a6914b61b1c90986a3051e29742d798bd1236221446a8e930de210b4324876708421e241bb8b28851f484c376851914ba16bc942428194d2041e3a681070f4a0a042db8a60850316840838a5b09321b1c90986ed0ba614641408a6305b229ac79b97f5051d0b662e9874d05b10a0637685d30a32041c3a6828105b3108c3d381f5171d0a062e985a1020e296c24c86c7242629ac79b8313149e0dd413e827f05020b9c16c83a92d510dd63c785a10d4619e452e42e794d612643518a4f05ce09f4140828f05b31264351888511aa12fcb1599f505b10c4e3c7860709321b1c351828f110a235438a8313097e0b641f1829914510c4e1898a2909321b1c44888d5061e4c2c51743138d460c4c51f875f270e0dd44948299110a4b6a083c8fb020e3cdc90986ed0d510c4e75a828f92524e1c51f41078b6e23ec53586b90d7a1d3452d87a9020e17e42ff803530fe55ec52f85c7095d041e35c8a630dda296c35e8a2911f6297421898810e9a1ea42e98a6b127624dc14799f70a3a036c08085fd006a297cbe785c72dfa118492991c52262418c2218313020d0a3e248828f2872299452f864b0b8e499238cc9b7149d1c3628c8f750dfd0d662119a2903ea224a030c4210115000e07684c700050036024825b06b25aac09180610fee00343f14349810a022c1a4470b8a6a00ca384c18b0a1116a6362873681d716a427e86a30d8a231447a89130bd217bc37b86f1297211fc0b280eb04c25582381ca5b0892299237fc5f501151bf61f284da8df30c8414198c68deb33accc78ce08de723ecb2d46d58bfe275483b43118dda0cb418880048d7f08445ae46aba0f6066c7b846a5ab065a44045469f8cca1c2a347c5ab27c1144e289860a810f1ad404385010e191a260a88e168d0b2dc4ce44473831611ca33dc5c5296d19e63038431110e1a12226c64b08990c3e46a88850d4612fc37b809f061e551a33bc8ad0545100e31184028a0303dc280401f8dba136c033801f07cd199e05684da8c8b062c29984728c871a4c34680f7012d046e2f9801a8043008408d42578042095a320c02127b9020e0108082858700841614571804215c21ecc02107b10a26010828881170084045401b8042006a17bc02105ed18ce0108bae899b0084266463180425f4a311c021115d185e01089e28c1f0084a15460b804218c2176c02105d9179e010888c8baf00842eb431d80420c722f1c0212fd1174601090128adf0084a3144ad804212b22aac021138d154601092ca8a970084b96454180423a1a29bc02128b11426010860e8a070084ad544f180425092264c021281d12de01092e2896b00845f544ab80424fca243c02127b511ce01093d688ab00849be44378042500a219c02126d90a4e010829288530084978442780424952201c021263d0fbe01084288693008482c40858042453a037c021238501ae010890a80670084019405580420212028c051248a179c91f40518bba482a027c75118650086028804f00aa008427489a280d3567489540518042015402787d4804300845cf80510ba6008449e806900de061c01e83490a5a17c495c851c80a3253c213806b00d25cda010c02100d601a40f683ef0ba6008449e8055009e014419f856d28ae38a43ea89a287df1d1401042e392ae0dfa010c02100aa013c036c6db094213c2010c0550042408c01085d3084e24f419f894e80435a842138403127a00844ec839932b201b417183ee80db24f40368398884f013c0288620880751444e943efa2862cfc83943cf881a11521ccc05b15f10dd636288d086bf16f4cdc835e86af) (q (ReplayFast.packedGroup 6 0x48440f4922c81db019490f911b01da000c864801920a204240aa810d043248ac0f083990a925ca2086c065243e446c53085df2455019608685b9022e04b403241378352000c864975d1faa138c91582fb0376481a096d2bb2dd9045e03285490006432400c905102120554072813d0ffa205488d89d5349e3d22086c0650a92123c00190c90032414408481553452136c4ea8f752f063c2c7a484c501ca3f2c795813c81cb446c00190c9018306bc915406580320194bc48a6e80cb5e2408689d51e9248ac00190c9223603040d792192ef248444ea8f492236039424782e70fde479408b922d00ca128c4e78004822f479400c905100064324024847904c604da060d11b000643240d7801920a204242a980c12dc90436915922907aa3e4c88d4019aeae006206fc5db2455006688d922b0032174c2ef85dd243e489424789ba80335bf400c4065800643243bf9323068100661ec8003105e4894864911b245606bc0ab8af9018e15b400c921f09065de432c92111e9211dc07283748033000c864922b035e4894417815701da11ec1ba40038026000c06f801900ca05340868a610032004c1ec410d87b2016a032c01901be000c009810d14de180403282ab0731043600c801307b2298406fc013223648ac2ee92250bbe487c24780030ba614ba00cd5a90007006400192190ad2159c06f81173122220c0868751025a1e1208bd22b0026446c00c92250bba0d6c67740df80065c7c90c40038026446c00c922502ca48ac2ee854904b611c42c388b110ea37642259211083613642a4825b0032489423880132236059491585dd0b0e22c443a844f0896106c6ec9211116e21ec07680030a0e1944c0e922c80cb0734a92960b16a100662b192190abe15941ad85490026446c915836d02ba037c2ef85d9243e48a4aed84d7003211b41789210803306a4026816f0026446c00c922d0efe10a48f2800504be677c2588f44803306a4247804d02de004c88d806523ca006417b905114de0014130991280cb19240d4839500ca1e0c3a881a080cb098c026825b0026446c03299df10fa46c4227810321b218bc8c540dfabb6045c90f8013223607347e580df02c5045e1ad858f0aca157c1b68563243205bc2a4825b0026446c91580ed0a36093c1778af9312606d4b6c9207000a045c0a58f9085df0d6c12d85490ac648642b2855f06da004c88d80ed0a36093c31184f303525f541778c5b0342034c0e78bd91ae2481c1fc8ca886db00e401d905122ca0db4441451b88de0134032887d0a350d6e009835b30310bbe12d8013223648ac177881510ea146eba3971b2422106cbe2435b80260f64009911b09ae174caed8163802605bc0b1854902ba0d6a0b1d5c314dd05760b780132236058c0ae91e5003241421adc1a904b6004c88d922b03c6205445e85ce84b7146c1ad825a8a37004c1ec851a84b7096c28e84c52456158c90c84cf18ce3f2a28ec51b00260f64a87851b0026131491581cd1f96132c267921f2432120c23083d90be25f3a12dc0130a361314915921f0c02131c12d451b8a361474063851b0026446c91585df0bba487c912848f0a5f05bc2cb451da712146e2628013223648ac28d851d244a177457c9893036a17349038fc128fe343a28ec4c52456158c90c84c7099e487c7e5848f2eed146e009911b2456146c2ee835b2449146e7068cef06b61dac26298910a36279431c87c529bd146e91592190ad6131c29784d9ad82487a1adc35b039a3f2a26bc0e501be08ec7a443cb89c2486205ed8911ec61224c26851b2e3e02f21add22b098a133c12dc547243101ee1ad807b262d08568f2825b042a459218bc25b23c90bc6c3f92f50b71095682885d30bea48a40cf96d08477582c7e541e18bbe275490f4137a23647940b180390fae206403c816f219207840d68fc9240e5b6c17e83cb026d08568f2825504be098c8c591b105e248b2025c1f90076094c02580e1062e57c442087db104620ac10a864d04750c5e12e80e105b657c418b44bf890a5eac2b190c90a9205e44d3922b086e50a47a4810101e6487c7e5988309965c3c3f58801121e255c82844a988e211dc90c841f2421126e23e847b245a1504912440183fe0ac4d1c426d84da01ba1eac48f0bee5eaa1bac3750b0d0ece26d85b88407107cbc0861d2e5618ec10192e10d350dd645a968485df03b476f42e7891e1fe2133c26700dd07a6bcf80312b7d075e57c952503e2075c0ecc1d903d206bc0d98ef32c163e3a0f4cf252c163d4a0ecd127210e3c1c0dc960b1f49075e0f8952515f229840f496fd225600dc0ec81d7032a06bc9018f25248a5b748f7837505ce097c12a91bd232a0bbcbca437588f611c491f87e124710b9e02482e7026d07a68438a61032e433cb7e8195217a2be404f810f21a206cc7c78095031a0dd4a5794890dd21f0c0f483ad99f6172c687437580f203d409890a706f20f7c7cd8b608627055401c804908e23952173c1392ea50a06140840508022f9a140cb99080e320a069d46f01a5041e5c58d0c81a7536404480d305a6525ca288af903e2126a069d485176102261d6987b176202240c38c92811329840d0808901a60f44bdf8b6081a7068442f8865267630fc1fa97bf29b224145b040899a1a09fc53081a107aa1d443b7852d1866140c19b942d0766) (ReplayFast.packedGroup 6 0x536ae887510f4a1ad449999c12bc20b7c09f868d0d0e1d541f08157006a053431941578ea21e9434593e32ba21d443d286b512666704af082df027e1a34343875507c25eac266814d81e60c244c685e0827f1d443d286870f8104f60e281f081af58dcc40870e812f035c36d8096826f14cc215412d95f20a040eb41278e5e406a066c177019904963ec8d00824716bc170411787f25642089c8431dc904361ef850882131ecc1e740ed84ca12e2074c1a10dc5022604480c681cb0734a4340e38be21bfa06fc6b717e5037615a82b2819b05e4cec40c1ae3a493205ec39d168502664aa809920620e2c7ff409987120e1c7fb4039946200e203dc541085217e203bd1f320be491c91a923b2482059c29d841d2f624932032c5cb06a9018e7ab819b20bd017e334878880ab138c17d864309b900e68c98a31219e0e2c8f640198ed600d43c2400d839201ea001c83503d90006006800109ae446a000c00d00723f2c07091b101ba3d24071921f00be036c00092250006432400c905102120554915882f310601dc40388bb00aa48a4bdc85f50572381c05e886106d101562ea84c08073582c0e2800d1e92017c074921f0002489400c800321924144084882f04aa07c2006c001244a003401c80df243d00e601c800d0ba60004912800321920064828810902aa48ac41798830bba01dc88d87ff100e040405e87f31176018c2c24039801a174c00092252456176c90f803908d611c41e5977680730004912800d2456176c90f80f70bba446c001882f0ba6432400c905102aa00e4024806531221224b6080552eee5c7c20d87d3098a69cc90c406580024894006922b0bb6487c032943701ee177488d8003105e174c864801920a204240aa803900925d7426284e109c648642b68099089e112c6ec862d0836484402a82a12d261f4c35987fd026e01da04cc001000620bc91290c9003241440aa887511621612032c001244a003491585db243e03dc2ee911b000620bc864801920a204240aa8039009206a403b87ff10061fcc03193b300aa4844c4896070962049202ac48900a9018e00092250006432400c9051021205542c0806302490156127821502ee0152006c001000620bc032800d00c6000491280032192006482881092a1a000c04c80c11f91026600190c92456620c0dd80f31c12481a032c00d00c60004912800321920064828815500720124ba991e50002489400190c9003241440aa8215242262442c188b111661ff43f99003072e581a031c001244a000c864801920a204240aa806308f611dc23f84710952487c908922d243229bc31891e500ca04fc402885d2b7e21841cd4065800643241c58203231500360008065001a000c2b68a5e80cb000400c800d00ca5c7cc4840658002489400190c9003241440848155283a04948bb847b08ee11fc23884a90fe206a490f9211245a486430e87fd2f02400c101918b071e0e2c90391e50a0218c47e4400d8002000c41740018006432400c9051021205547488e8d000e174c000911b09ae003403280992cd2078c40a88170ffa1fcc48796b50246149c3a58339072e59648f288470efe0d7412e922c8133033404c9218819b000400c922b14de487c10c911b09ae000c86490511dde08ea04cc01900020864032848501323a0407d8455062e459204cc065000a094c1308259231648b4089916480cb001c000911b09ae174c00190c9003241440aa8039009201947e580e514de487c04c87d710320332072c00d000e000488d84d70ba6000c864801920a204240aa80390092078cb9a881501321ff490f890f0be248ac91485532d8e4864b8f921080cb003400380012236135c2e9800321920064828810902aa019404c921f0be229bc915922903c65b1c40a92110ffa243c2a485530c26486204cc46f08ea4864908841f2f89019600680070002446c26b85d30006432400c905102aa00e402480c12e6900360728001800e174c00190c9003241440aa8039009205e42fb85f3243e48ac9148065310606ec07992071faa582cbae8a8d05fa3d240cf84c5000a462c07484b30002094c44e921108de11f490c922d2bfe27f48f2916501320032032c007245617dc90f80032192006482880650fe21ff44878553243212140768a0f2456183c12787f10fce1fdc00190c9003241440aa8039009207140e38fcb240e038cbd293b305ba126c8d840ed8006432400c905100ca1fc43fe890f0a92001c2e9833f01d9019600190c9003241440848155021a0194003810d03d617cc914922b0bee487c0bc801920a214f4908848b00aa045c2d9819f03420714abd875525ca3f2c11188eb099633a208bc007021a17cc914922b0bee487c0e28fcb2b7255547a4410d941e03b600385f302f20064984819e81830064b05821880cb04942588126800f000c8648065000e030488d4007800e019603280032192006482880ed0916121490c810d121e154c915410da422487c00190c9100621e4b79922a81db019490f800321920064828810902aa00e402480ed2f56152409e88051006217408b91e5021a124c8c58267000a03bc12f93b308de486449984be822f000c864801920a2055401c804900d61dfc002922d01de11f44e4410d86a2000c864801920a2055401c804923ca2184136800501de097c9d9974108fa))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc0d48b8128a2393c1a887511c7e08342408469006209240b9825b131a129c52e420d8bf6409c7c2957507f2293a0b0c17703da04d452d415b87b251440bb806503da29ac09ac34d15c501961ec812901fe07ac0798065069a0f642fa870f0cbe5794410406580ca0f6407f80f3025217d4152820d0e1e1dec0f5834d0eea0f1432f87c92bca036ca288017026a00fc60886490ba649cc2fd8f8502b605841198235052a0c4c12982fe846b4724936919904a611ecba942338d9a11249518fe126a606dc493934c82c334144e58bb8826b51441a6803f07b203fc09485f50e1e1dec0f5834d0eea0f1432f95e506aa337a05cc75b080e058449493d5122e689c1198235088a111c15082db017204d485642a186163e5a032c3d901fe03cc09485f5054a0834387877b03d60d343ba83c50cbe5794a2882a1055635ec0328d6085570aac5f792bd1b5d0aae20c85cd204e3ab45cd42a587b204a42fa80ff0e1e197c07981771f864c141e18fda85431f5458c426d9a0a33ac6248d1d087633e2094c1290a2e17e20b9c06b349a5ea4186412987b205dc29b8a0104da167a00bc0170586145c28a860b0251005e0b9834d10ae04a44b1932902565b741d0962f06e638fc01784ab002e10f4387903300d66934bf58495336a11a200bc25b2cee005c255825484bb0974d04825d0b42386467b42898a2a12342f385950f1100262c985950bae0d342ff807b00110a0629c997084db17e428a85fd0bc601acc934267960216bc57842638f1e1d7ca4e92f284bb168470c997684ab1c3c38386b7349908ee022826f26e25c3433a81030a2a3d8c5e6860b184a5eba06ad7c5087212242fc40398b2a00e411d97eb01a908ee01c80d50b2a07b407980d12f9e17dc387865f069a5c9432497c526e2543cb7e94511c3215dc49781e59796185426189770475035606897cf069a543cb7e8e190bfe143c63389d52e122dd44ee83bb0c2a133c06a84ba8073034412a96fd0daa16542b7825b292e0d34a8785930bae1adc894846728a2034470c81d50bee5554be7870f1562631cbe2877f258a12bc6668559083216cc01c81e505822e5212ac25d04aa165406897eb2dfa1b5212ec0d10b2a1dcc5e9825d2fd61b5212ec5950a6e145c3b9834d0ef21994b1b865f04ba51440688e190b261dc42cf85ff0e760754aaa80f309d612bc6669a410ab1097606885930b2a179c12a85370cde15c428b8e190bfe03cccca845684ab03442ca834d0e1e570c12a425b8dba548c231853684ab145c1ea862a81a316dc11140098e1e40cc00485e72b3203d4d0f80d107d244ba111c2230be6093e00d8a6884470d3457185f300360954111824f19b1095600d9451069a0954681423b8476355212acd230b962c02127c34d0be6006ca2885f10b2616542bb856f0bae1adcce9870f2252192411d8d0319ee149cb5c8dc5255e35d211dcd9d1b6655f46e442238be6006c53485950be2570c2f9801b0b265e74a288d8d0b32665433082230e1e179c32d42238ef21dcc62b83ec8433006c2ff421587f20cf43af82a48407112446f897883d31dac26d803528921d3435a86db313e128424f869b077e2f5c14483e683c7448c843854f223d0786c3581c3303107263b3864e835f3334034c0690d7a669a034d79d00d207540d786e682bb01fc040815c835f011c74e4163a5ee33ba0aed69b1ef505364c8900480d301a40a680a53162011cb4880a50b6255eca5a80470342067cbfb843f2e8616ac2c495e30ab63ba47ae861127e23dac60a8efb08ee15340dd8f16829b1c9c034d149029a01a20abc1010c2212b20a6c04703420294a5a97f7087e0532034c2f52291011e0348157008e174c3a887a50d6a1a2c3aa83e12ba252d466b8d1316ce3264cc5942d1a4200f46808aff25865dd467a88650cfa25fa034c157008e174c3a887a50d161d541f095d1331650b401e806916b2322c6678cdb1da22bc2034c157296a5f3c21e95d100d205365b199bb16b901a63aa83e1008e174c0ab87510f4a1a2ca16803d296a5f3c21e998b079210540348cf91a2e31242d8843109aa48c2034c6c500d216c40b1814d192a0574572416395ee33f40aed0b130c5053613e85272eea2bec5bf8ad880d3323c676977515e9011e03487510f4a1ad4ae88157008e0534023815d02ae1d443d286b503e213bc8a485ab19ad011e0ae8751008e1e920aec0690eaa0f840ae8163018e05960a3841482c702b43aa415d82ae01a43a887a50d6a1d541f095d102ba10540a6c1c7060a5424bdc814c82bb055cae887550ea2108c0fa8359133a5ee41b886e682af1d443d2868729061d443d286b514ce1d541f083c92ba229ac5148a3f3252293a09fc32d00c20012034d5d10ea21e9435a813f252e01a49988755057a0536ae186e6827f01a409f87510f4a1ad43aa83e12ba200140a6898d1222492c2d59000829b01a43a887a50d1a1a2c343875507c257440628309029a055c0f895e101e6031c8ad863282af1b9cb75810f031a50b4063414d8ea21e9435a814d118e3c2c18240698ea21e9435a868d0d0e5744530814d118e01a40028061060a3c2c1844069aba21d541f087510f4a1a1c34686b5027e29840a688c702ae52d419693cd057a5fcc034976b3066578cb6a94e50e7a1ddc1c041578eaa29840a68035118d) (ReplayFast.packedGroup 6 0x8ac55e8c270dd23162115c52d109e2b6210fcaf502422bc457d84310ed64d8483241e595fe02a43b58af109fa2bd450785b116061b142968ad917b21d7c26a8ae526b24a6408b970512521a0c13e83c9157a2acc0adc6bd061d04c61ee8a0e822b2bcc57a94511606386426d874d0e4216dc57e8af915e21d6c2e080db15ee199c16a83bd2931036e2938923089215e444740d78b6e01a450740b981722c042a4866526e25184060842d298e2bc457985771c8e2bd457e94f72a5e0a8a060c0170f1102e65818b0115fe375ccdb40b78792544c7ec80e8815f65dc05b8cf681331bb429040778ea21e1c3b491ae807306840f697f72e8610dc1068039084604c403b9a5903ca54b203bc99d0f121d3ca2894d934c900e60988039034207b4bfb9743086e0834bf580770f12000404c874d25ea136c3c2876934c9026656980430a8501de106803903425facbfb81f12e8607b421b80f3020201dc04c80af0e5202e4009841901822baca5e40c1818230ea05cc3f101e6399c4e040af8f1219241f583f1050e036c60680190f0a1da43e480af34ca1aec16580b91cce251205cc41901822e4c61e8ad9189202e462140af8f121924ce986eb1946035caf28419058a2b8413684a70a62101c2028b9481331d343c287890ed216dc3a698af296a699203bc20d007201dc009918080ef06840f8815b0b6e083401c878903da040407997f72e8610dcbf5815100ee2c0c01f8cf9181e31242748a1f02420454733809880ef0fac1d383f10342075403b8b2d26ea0aac29540778f12040407981a100ee13a450f81151cce016405e821f0b962e5a03bc3eb07e20a1c0d0878901e601dc1658e67138222e4057821f80b202f455d40af8fd22d0c2ce407787d60fc414383a70c920f2408080f303425fdc35b86bb0a5610fcd328e67051601dc08a8059017a2e5c3428aba80ef01dc3f480ae82b700e40d081ed020217e40f84039834207b408080f32fee5d0c21b820d2fd66964098815b00720796733819e80730684d2c819f02b606840f8858d2a1e6964bfb83eb07e200e411583a70aee5f3c21c81d308e614ac2308d690c921de410f81e484576964bfb97cf087212bc0608c3682b70684d2c8df30e46557c0ad408f811e10fa10dc6871be908360d0800283fb685cd10819b000107060bb893082a7555402140eb80b228ba021c0eb030e576c075818700866964b7e859911020a1cc6183a702a6283c0028621041a0f045df824f04663c2c77090892625054e075818700866964b7e8b5080870b1cb278f051e1a220407581890316061c2cf97cf0e5a1cccb6a81530c36191429683c5021a16542c981fd04360ad4042819f0382184407995e309da010c40f41c18bfe005431040ed91124a1a075c2a101d6028c143964f058e0d9c1e38e0901e6071c0f88255106a17e478282c706ce1d4410e8419325659fcb3d828501d903ae16380a305420b0c5c788fd16a22982051c789054203ac05182c3058e082c440964f0c922e3c6868a611a0e4f4c66840eb858e59d4a7494f3045609c4c2d40b7b2ee6822051ce6107e607541508255050e0b3434e82c70416630c4408f0d1e0a593c1d387890dde5da42fc864904e216840e397f70ce21da45ec873d15d61cfc07584ed25f602dc15282b501460704407880d286a1f1c30c82ab33c633c2051c0a305662fd4c728c0e81470aac00083db01450ad650780e900010ace6118c310b962b52155cc471a462c0468186c510250a9668f999d1a2503ae16385f92d22082c07585a119d2667467140eb8bf20a94a5e852b000203ac2e680e9141d03ae33180eb14f50a966668001054a0ddc1948f70854b14ac0758cf90b9a03a2150c2a50f120b1cb278287054204041b38e09078d0a861528789058e593c14398c304aa0a841b383c7029617f428c860d05d90a8644082a0854b095414398c311023c34782964f058e09c42488671054a0aac28c811908be0a52155cf0d050e630c1ec82a589225e0c31880e32ed2167a150c08b0b710a562dc82ec85032e3c53042558ece095212dd4af292e22fc03e991a84ab3c143dd425380ae29620a9c20b0312062c0c385b92f9e167c019872d0e660874088815303e23b920a9c52d02a62a1c54d8a952b5a333a0a9ca61030e283c2df852d0b725f3c21e8a0f02a6094c09c90e71df2401c44b90d684a7291c5258a432b5a290211fca71150d08d602891233322449a119c1f10a56452c29484ef14c1085eb738784841b53a4b3a8435042e08aa0cec79f14d50586087823f2745056e0348ccd008e5a4409a817902c104d60ad813482e7578c51c8a7514560844b4897432fd608bcc65916b22e667748164161aaf6578c02394b503425d0cbf5822f000a2ff40908ee9205a0a745ac415b85022ca209ad28b20ea0674abd8f6a8053005c3c4866d0cde183c332865f0dde5fac37d870102e209ac1c0837f08020adcc0d9a5b078600a2057c15b015e333c09a8b0482b72c8458881358b8e0d52057c0af0faa2c5a057c431131e02bc58e406595f62c0457a898f15e100a601480648253135456c406598be4f0a00bc3d9069a005c287806501fe03cc78c40658db6143c0bb853703da40cc9c88254802f0f64094806502ee14dc0ad85f50e1e01ac0b081ed026a0d3400b818714be171cbae8ea1038e)) (q (ReplayFast.packedGroup 6 0x540c381ef07660bb200ac345030e03a41bf838302f60bdc13780150efe6284029932b26f60c1ca41841881d30d140ba80e902161542074c957068a1ddc1be80530ed61dcc3b380e902ea061c24798a126f610641838c670a1e165a074c34529d24cacbeb89570eee1dcc1be80e93141042e13994ac81d70f645c780c681d3040cb2240b9814208e453540b787da0002050c71914d5024e18180ea80cb2bd457880d7160200240328afd0126028457b93a9160652e42de964a8143024c00485d301ae6292049c02928a2019457e800901ae2c045788af51606394cb2594b880cb00a400480d716022bc457a8e472e3e4dc457d843100ca048c57940658052391cb8f937115f6197c0048af501ae2c045789557139a2bda014c00901ae2c045788af515fe67a448d8885005215e457b806501262becbec9a0c8127019457a8009005215e457b876b0aee1d3ca6f406595ea0024014857915ee1dac2bb80d716022bfccf4891b11aa2bc457e95590c92193c815402995ea035c580800915fe67a448e87cd12264a7c2e98af109fa099c2f480651606394ccdc802880cb2bd406b8b0100122bfccf4891d0f9a174c578891b110a01940498af302465f64a1d842d15f62bdc455852d0d165f82049caf501ae2c040048aff33d2099c2e98af109fa01949ef86df12362214356832701262beca6592fb15ed024e1f986df15e2035c57a8b010e9e1974c0092750c520814b3c8ab306de0d943f2949b12122b92032c76715ea035c580800915fe67a448d88d5110a174c57884fd0d5a1d0c1338afd2ab21b0c324902b3292019457986e52dae0c9c1f9927515666424205814480cb00245788af501ae2c04cf4891b11aa2bf436199492ab240ac32488850d5a1e34133812309324b6cc1f842d053249d45594029b14a2bda004caf115ea024c57d843115f2035c580874304ce02841a68af70a4e00243248dd100ca50142bb88d9002e229c2a28a0f023e02da004c0d716022be4050802915e6143c060870f02360022014caf901420d3457b80b916061d740498afb15ea035c1338af10b8e00a436b87690cbe226c2bb80c080532be4050834d0172131401482c481735144050caf115ea024c57d80d716022bfc05099f315e502860148abd15fe1b245788af501262bec21880d716021d0c133894d12924ea458198bd1c76686cad6891b1232244c32486530caa40ac44288d511464a7caab84ff15ee149c3ae94cb0a8a3b149ac857b03f6042c1a983fd068500a65788af501262bec21880d716021d0c3c6826700522b3c4d68ab301d22bfc05c8af3317a686c48c86492056555c56c80a115ed03a614186dd0d6e1c4424b869a80532bc457a809315f610c406b8b010e86099c0148af3093202e43888ab3141e2adcd2240b995e22bd40498afb01ae2c04cf98afe80531d440498afb15ea035c5808af101720d140148aff343656b4815820b0ed2608c25a402995f2143c6518ab301d20c8c192808500520b0a074c09301ae2c0438786490262019205ccaf927522c0c3748ae5017203a4190850f2fb503a658180d716022bc457a8aff317a244c94f831e81732b9457a80d716021d0c133812881272be457a80d716021d0c13380e901262b9405c811515e64ea42508b03183e04a65598e5115b1045608a8aff01ae2c045788af5025218f432481ca8253045457f86c715e22b9406b8b0115ea1d0c1338ab31cca09f489f891b12263aec96f986d07e654b409441158d661b74332946104765c34144870681732be4074809315ca2bd406b8b010e86099c55e8115156602e489f84c9069a51844898b0312de2bdccea8af2822b2bd406b8b010e861e3411295010c7a2bf4b8f864920462b6457b833d0a4e20a205ccaff157a024c5728af501ae2c043a1826715e22acc732913f123620cc1538a0e812703a43a88af92a7e0d145078af501ae099c58087431566691448d883315ce2bc416a80b9157a024c56c40b984f60a9c154894b15fd024e0338af70eca2bd42938a0f01ae099c58087431566691448e880b12262bc40528ae70f1a2c0c05c85c715e61ba4a30809315fe63949c481a7034a047c0ea801b029a379c1c6884481d32be406b8acf022a2c0c50780e915b20ce456c8af101ae2c04d1989191092246c9ea8af502421d0c3c682670eae0d84105804515fe5fe4c72838715fa4ddc0c8844120462bda08ac0d71602520c36c8aff0ece1d3c21081c90f0a178c00d8115141d051657281e7067a2b6208ac1770419035e08a8af901ae2bc208acaf5028a2bdc2bc8af1141e16c408a8aff2f362c0c011927f27522bca08ac21f15ea051457b85790ba6283c08a93a7160616f436d86b515ea2bdc2938af10c82396457d989f08625ae492f86490fde51a210fcaf5028a2bdc2938af1141e16c41158aff0d6a045410f84a10db62b94baa8c590d36043c13c84db0e424ea472c83c929ea2bf45818ad9087218242de84d51c7248cc29f905a84572bc457a979b0ece2c0a10fc6b5022a128436d83bf09b505163b58145022a14b435a86db17da07a40f2cbd92eaa095a0a2caf115ea283c57f84fd03ca2b3c090821f0ede05142e9907128de146210fcaf5141e0794567812115e22bfc27e85d316063a7410f86b90ea608ac729851920dd08ae97d84a115fa1dac1678bd7066e) (q (ReplayFast.packedGroup 6 0x4840598ed5005b2c8c097802d1f3d01a6022801f00d2136c1e480872abe05cc68b8b6b0422667c66d4173808a05cc043806909b60f2439086b503d20114043955f169a30ec61b92f7188107a61a881a100ca17143c7955f067210143af81f30c121c6c49381e9109207fc35f8cf083ff1d5c47883950c8e2d7c1088cfc83e72d946798d1125ee33520f4c929124e22144198849346a33346788b5d277a261466e8bad0942309a0b9c13519de04d468380872abe2d8402292f719a1021e03484db07921c8409a8351008a0684032801f010e343c6848c930eb61b2c19d89b3085e33840f48cfa810f007c1a88045034201a426d83e702e60f2470c85a10e4201940ed8087193a325c2e2871b124a20249b98c8e810f0d440d0806503b6007c0b985a106760ebc0c188671016069404f81f3082e1b7437c8321010e155a0f9c13500ca076c0f891270b8a33e20b9c3f308ba25ba0b1c33b06a2068403281db0b420ffc1d7818327b224b4a3b4069826a0d4402281a103e2019400f81631a42342c27785c502e60f2403485a103e6557caae8c99030633d20f9c045026a0d440d081f102c6342c2778d1300ca007c69085c502e601a43d18b67042243dcb30822f0c8e01fc62286891a0105cea9b8b6707ae44620b1c135008a05cca9b81f31a0e2d840b18cd083e705cca9b813506a201140d081f10e9a30bc0f9812116ba0f5c00041f386a2068403281e783b640820b9c13506a201140d081f100ca1d3400f8c2f02e61dac0f38d0f1c5a345c67c81212582405466d41e786a204d402281a103e2019433d8351003e01143a68c2f02e6079c09a8cef02421d343b581352582373c83141e78e9a006401a876b026a068403281e70b8a173467084532ca9079e3a68019006a1dac0d081351a1e59542298e5282e704d41a880450342019400f8173035f0eb42df85c51a0905ce09a8351008a06840f88065003e05cc6878d1719b633e468281f309fa15e445188c90bd505ce1a881a100ca1b140b981db204204840d78ced04ea33320b9c13506a206840328d0719a233bc67d860725ee090c5b0955f1925011609a874d14b2007c5358a6114ba3cc40228f3714b6094c24c84f514ce136c3908a650eb6036c52f876b006a1e04a2486490762298a022c1351e62297452c801f14d61e3c5308351094205cc52f85270eba168c2bc8a670d6a136c36d869b008a298c78e83d306760844527955f14510116022970d0c7e07fcbde4173826a297452c8a6125f63a743b581e914ca299c27e817314c61ae431292f50c8e00d4b1d8f87046505ce32594052c420d5a00fc35102e604d43a684230ece4d3c08881ad0342019405483c5003e222428c8bd712b25214a4b8ef4803f4e2c00f8410835b1d9c9a7813514c2296c52c825314ba299cb1f84c914be530c53141738e9a1d9ca4186870f4a1ce424e4135b31e04d2034c06919ad04d64c0813480f717fc2fc8771206605e403d413584ce09844bd85b7008e04d40b981e70b6e5e743734173826a65f44bd85b7008e283c52e8a6714b2094c95d84a10f5617f4c8585892a1e1a1c3408a6314be10c42e590d7226206b4919413592f665f42db97f7008e5a4421f813514ba55ec10281790bee05ca102ca0f2fda65f4023874d334e68a410286870b1205dcb04883b145e0184203906882ef05dc1364135808e06bc01c8179026909b6b5980cc84cf16dc535806919b509860c387ad0b6e011a12dc6ed065a663400242558cca0344060424f8d8e1b14675424da6b2061c202806484871d74293874b2961015e02b8114845761ac11581c30b1a0f62115c22b30d502de56180b68477019411cc24d04723c9c8a54239837606d4849405780ae61aa119d07124ba14ec94041e1af9e4aec29695bb0ada5d942fc4057845614b40f0942d2576061c3458691039e54141198057148229ec528876b334e045c281852484670784a16809d2f9e06843a8848705a9078607181e08457004caed83d8844b3d4c7a685db1e9d088e82b90550bb6416a10fd655041b1164296818504ad082e90181c722310816023872283f752145d141ef865a01845e341e7ab061a94b4885fc83971a4c3438bbd0599069e89e8f65209a06540d341c98ea20d8c39e41a7adba4872025c2db009505361218032829716645ec4145880e2ea2094c6971771048ebce81fc81cf51bc37284a12eaa096cb4498711af100de130803701ce2c1c830411580460f6200ac015022a0d1438781230ee61dfc171412382460d143a882d482470054b2e82c328a20a5208ac1150246597400a87512dfa1804b56899d0529048e1a287510ed61cf430d8ba6822b51441a28383002a045499586930cea0ab208ac015022a0b0c1a2837f02962a345c78123022a00545c782c3068a0e0cbfe8a6109f62d4208ac115068a0dfc3a8852d02610456b2e80150252045411185fe82631ddc39e4115868a2a341c18015022a0c14b2e85b882530d141bf801505862e3c0638b8f0586052c54681238c422be208ad62d030e3c545308e811b1902460488d02812f50dc07b8bf1012d042e045942c81d306c40324015802a1d44074808100f20e8c4ce8633002a03a41d18fd902e2136c085850f0529042e07483a31fb200540b883d912d903a600a80e9074219bc3c440e9868a1d4416a94510956) (ReplayFast.packedGroup 6 0x28dc3a88a83026a002c507801103e2136c1d0877700ba5efc01b813f167a009201bc00b2752011c2cc83a8804b004400f8a37150605ec26d83a10eee5efc24e8687006e04d400581f1018a2c2cc3a977f0756009201bc01f008e28dc3a8800b00ba283c09a81f127523c2c173852d25f60ea4a4f81ee8023011c00593a90b42007c00884db006e28dc54183a1084a61a409a8a6109e6297c5358a5d0a3e299a017c02f1b1900de0088135001607c4537402f80164ea400f813500ca30142e28c0e802300442968135001607c49d4874d0ed60b54c058bd72caa5c7c1a580e512b2105450f896f046a2f8c5304011826a002c0f893a9003e0044b0580371b1a00bc57c80511856172c6104051826a011c00581f12c1602542cc8d8d09b6079439a838306fe5efc97a97f104de1dd4114812309ca0e9c2954037826a002c0f88280805f04d400581f1171d004650f84db026a002c0f893a908320144008807d005e25bc664818b016200da017c02f0135014600593a9026a106426d874d03e212841968071181a0144041809b846a2982041da0517c5014600593a9026a10640f8801f12de59d4a74813b1dfe2ae4a508b8f1142320a008c00b2752106426d801f002225bc66480372f3a53a455c8c0e806f04d400581f111023b640de8b54802304d400581f100220094017d5bd17c5009600f8a370c162a0a008c74d026a002c0f88079020a303404f813503e208d40ec8af880174ea400f84a1026a15d40c3800b09b6004401280c7006e01f4064808327225f54276898d08261b84028823508ca070c07c80ff005e0894782960301ce088c0cd820b1f8a42f48ff804123f9020e01b80c900f201f400f85750022009400584db030e1d449d4813505be57b48ef8413337a127410d967b263500de09a801f0aea004401280c70016136c0c393a9006e0b7c2918483337a012e4c68413016900de09a801f0aea004401280c70016061c9d484a127222634209823503ee05c409a82352bce2a0a012c76b043d004600584db003e15d42508135093a1a1c6ad8011339e542408c92eb134e0832008c4a1001612743438d5b003e15d4bd080c90c1600443b9895715050046b7e90288017061c00f80470aea4ea42508135015a1e8c1f280c7004a060400587732ca6003c8ad97bb006e1b6ca2d87070022634c1954037826a456cce79391131a104c107400b804a06040c2801f0aea0f94bce87690e6a04d405680c7030e06a49d484a1013603ac041807901ee040cb83812b23be094420982d3337a5c7c98d800b07ca1dd41b78251000a179402580370bba52f4d258529145900de7d69093006e4532025d17123423fac947829d0095020e0238135003e15d405684a12752061c1f280250e6a1da4bce8185013603ac06387a301064f343828e590c161e22041c1a90942020c0e88413265e66f45f48d4f08a20be430588e10017001400583cd0bba47dc87289bd2341020e05a898d019e020c5a040b5a48e49342ee912a813704d40638933038607140e397570136579c3c48381235e02d44e78a03178502d60d49391131a0cac7f1409b81fe1814c6b898d00560014070924c804b011c00f85750ea200943c28599039100960238135003e15d405680c707ca061c3a881a927521284262800f22b6255c05a809b0b32061412b873d18c607248a8815f0b2e00941699845337a033ca8489cf26463b1c37688c3000a2dbc18c8841107a21643f3839f0186240a012c13522b600944c68413339e083a04dc16f1895020e03f91de808f091c95d801f026a020c0c380d703e206bc0238eff146e301460085a7228d020e041801f008e15d2041c4a10b3e14d495d801f026a01940d7811112de105c9248959031a07c42728f530242026c89395d10106065c19680612379044637484a1321e167c29a8135031a044404a86b52f424f3420a96ea824328dc74e8f508223167c29a8c5881cf297c03091b9214e15348de40e18b7a0492043d34f0eda039a034c3f5067a09fc3e7885305ca4d441c8839301c2097c18d405f8b5a1e6a022c13519c233742d18cde805b0fe49bc92b51199007e00f8351026a01140d0806500d21ae497a94b5079200b402f8d0f192664d43c7833b07fe0ebc43188490eae0e54a4786471a12064467d405f80d252d41a892f5026a00b41f385a107921ae402281a103e2019400f81db00be327467c8183024225bc1418be91d3a394c80f405f80d252d401692f507920d4402281a100ca171402f8695191e5d840b193d90e4224b4634405f808a0d440d0806503b601a4a5a802d0b424bd41e4801f0242017c1ff818280bf04d40f8902125ea04d40f880650e9a220c08896dd2b0604bc3b5876900be10540178c9108ca42c40f1402d8e9a0114034955f0d7204d41a881a103e25f8c059802d19de21cc38e8f10805b0d443a680692abe00b40228135034207c4032812102e6021c0f38b6082e7048409a8351034201940f38cd0810f011409083510e9a01a4aaf802d0d725f8c05980870342019400f80a502e607a4b8f8ee7026a01943a681af213a0b520f4cdcd0e9a0d4409a9371291a61e468596470d8a0b540d78cfb0a4e098c61f4173aabe1d3435c97e3016604d40d081f103b63c42043c6b9026a0d440d081f100ca007c6878e2d16d6336c67c97e3014a)))) (q (q (ReplayFast.packedGroup 6 0x2da026c00b03420fac0a08000808f002c48a404594be29ac5308a5b14ca22a452c402fadfa2e3a016c1f11cc5007e03c807d07e6263436e85e731e100460168a3e801f0154180400b809a002c1298045001e333c023804d001601140078cdf09f200443d789df0d8a16ac351849919da30f49c38929110a5fd4cba8cfc801f003c0d0802f003e002c09a88890ea2004402686c5008e0b541a384f10b4201442e08ccb191a30e408b9a3b2e0a4a641e483d112522eac341815b16b5014609a800b003e1464076404d803e011c008800b026a339c2e085192b0e4a1a022c04d008a007c023801119ea4afc66b404d808a007c0058ce6808b1524008800b008a011c27c806d002216f43ae93ad12561f3449488d511222214362878f0016094c03884990b5601449de85a3127212f49cb962b2fea077c0ee804d08862924985871519e101c60178c8a80db004402385bd0eba4eb449292b312522214005806d04a663dc03893bd186d01c600880470b7a1d749d68925256601b4005825331ee30e2036c5490022002c0368045808a332a036c01f001604d444482530022011c2de875d275a24ac3e6892911aa2214693851f326217bc66689a5135215fc2be81df0d464e5cb1592db14920654544401f808e00443d7800f0016007c39085750cce277c0368ccb199a333c66a93630af219dc493406d801600443d78047003e003c70c85750cce277c26d83e507921684390806d00e2026c5ad407189ea126403892bf2b6233ca04dcce50d9630e46299379256a61da038c4990da21e3c52f8cff16be4b64304827d0d624ba2036c00b003e00bc6468bfb008e00443338c8f19164afc64840518b564b4a023c135005e324c09a804716c204d4007826914c1011e023800f026a031c53086670341011e09a8a6107a2004400598f931ea04d461f4011801e04d40088089026a343c008c011035a29aa017c187001d004600781a10022514409a800b0a32222400795df08465364a418b8f0d0e1b0424e81f5015a335c6738c451a022ed468c84990b76080a008c13519b6002c67584f50932003c0d0875119f2004428c8d21049e1a8c01782d5030e0cdc64e97bf16d631ccbce83d11bc645fa017c6a3049e16ac67584f513be3414a6185791a2e00bc5b5863d0c92232a017c5790e3d004667c800b19d6336c00781a10cce277c682857904d21c7c5b5400f801604d4032806d00e2394c00888890a32003c0f88e2d2279003e008807100ca002c028813503e200bc00580110a3222240368065001e4484023852d0ed60ea2017c00b026a0044444806d00e2394c032801f001e2ff460595ef12561f343478252802301b400580711ca6019400f879309b61c841e4809b052e0f941f1998917fe2ff40088c0117f61d6c4d980db066e00bc601409b80e201b4032800f013629ac0088cdb16d65974b698c9c81371c84036800b00e2394c00f800f01362ff451b8c090e364a7c5ff887f277a2d2204dc06d001601c4729800f249a01b4b2e841480e301b409a8065003e002c6028d0f19c217343688a6100e21c84b2e86fd1a12324c5b0875b106101c6005800f026a01940368d0f19de01c42d08ce10da2334424c801f180a2224685809b16c21af41f2938d029e24a41878bb0813704d4005800f00ca01b46878cef00e229842d08ce119a24b643db887e80e304d467085cd19a2007c6028e192ba2342c5b099f91252221427b8a6080db02a421187af026a019400f800b00da301437a8cfb2f7e1724530945111121464685802305ae5e740d3406da8a20194007806d2f7e01c45338cd716ce1bccb698c9880e304d400585190152108c0118b8e80db002c054801f17fe2ff46058c011806008c2bc927e80a3076c12984ee808f44f401bc8391e2900be3a682d4804f0514094400f804e50cc00783f31a7d009e00783f32a16003c09a81f107e6638c9e48e9d2f3a2d440ce40258fba3412007c3f32a5a50cc1f983e12a5a01940078011803e303a007c405003e2fd2005c4a1003e011c00887a300160f8461383e3077e1b6c19699570009002e9d4800b001e50cc012400f8016011cbaa80110f46128409a8035001e009c3b48773338a3d84ce786db00da305ca2d4027802200d4005804709ca5d542cc87a10f46128409a873d17ae008462a80a7069e025431386db0dc2318c6a281d2804b128402393a9001600443d187a10b32009409a81f1003e02d4013980b29520062013c13515f207c4013938903b1009e09a8a6115f207c4013802f1dfe30ac2e59126805f027c09a8a6115f207c41f283b703ae172c3304027826a30841f28b82804b050c20a401180223a7426d80111c1a002c2508135004a61a4ae1810f010201e4a848f61004e5d540c68465012a1b84b444027808e002c00880252d5a136c09a84a12b8601c403c95bd005e54247b08081021e052c75496e70062009a017c6bd01460582013d2f527750096b7e8011804e0044017805109b6009409a8047001607c49d485992a6e00dc20a8be312de1ba40f280952dd64f3450f40518e6a1ddc1bf403782961ddc7ec402f804a04d400581f1005e009e3a6800b0022017409a960b004e062c0c482d1016602c44d89a0509d20a1c97582c90aba15841008616804f002cb05874d2eaa25640138bd705a21dac0e94025803e) (q (ReplayFast.packedGroup 6 0x242e985c303ba339a008c009035213bc05b80090af216fc2d285ed119222b41988c44801301bc6808011001202141d3852b1a4202dc3a1875d14ce16ccac28011074e14ac69080b70ce61abc35387b116ce344c492953f0f8e633c6054085988a01bc0228c9900de002405b8a051a010046685806f001206a405b8011153216cca6c8dab010a0e9c03393a90a5631145ee8d63046e02ec043801b2e8655dc1258fb2810f525c7f6408580de004405b8a99001232eca428bdd22aa1ab46674011a90a02140088009035202dc6228a051746021ca6c8cad032e325a042c00927521d9c033937f035901d61ef94e902a6166c75880a3301101be1158d0a8013299c00481c91a1501ae0f8862080c3044409c8116809b1634085404990aa691a021c5c9019d00f6546804280775d640f24037817a3b5c5d085bd172d00d601b8748801b49347f881b721d5001e13882908007001c2f98179001a000c01a803b007a0124ba184371e1a50b4bab819f008901260038035007a00342f9817903d6013446b97cd09e100f62e9858b01165fda01dc035000e174c07f8455179e162c045403580060034003803502a5000e01d80070b26000c0f5860f0be605e446b826f052213c2001c00d00760f7c0bc80028077001c2c697570efa00f42f985d300ea01141d08061009200eca19855a8093174c024860e80c3174c78d854b0093162c19f403d807a0034024827304de5e3ca414049800e08ac00681790092054c022803903221d4407c82c71e0a0d943dd87330261012600380ff010900f60038035000e54b4115803d0092011420697428093001c115800d02f201141ef83a4807b001ca96822b001a174c0bc803902121d441b193090262072cc8c400d800e17dc3bf859300d600341378179086e5d5c2f981c106de1c3c000819f000a28a414f9a2114cd00ae0ad80c2801b00341158006801b001c2fb877f0b2601ac387877700565d5c2f985d302f2003401d803d14be067409f83a117b2102421b90392bc6065201ec0390772515201dc045007a0592015c007005600d607f8273010900ae00385f70056077c387402b80560b4c00397570bee018401a916720be001412c803b248203bc3be87770efe05b47b6924f21aa11f40248155283d018600397570be617dc2e98179067e00e4bfb97431c0a014421b83a7068a1ddc3bf8d69011e14ac60a85048057001ca9697570be617dc2e98179349a018419f80392fee5d0c21b877f00de35a462280050ab600ac2028b5480c3693400385f3006a0014925825d00c100d6a9680b8800f05e47308ff90eee00d42c780071c3601acc4383a10c16109c21b80f300a22704163898d0fca0dcc0318092814b174c35991370d1a0cfcba180a507060dec39a873b068e38141d48e310489029635985d3067e5fdc21f91372af600e40b581791d9e038c38780a526460522052cccf16be0a6c81280a50a763cfa0f4cc191642361c6ab85cd040d079e12e929083c70adc1c041df8efe005a0eec0b5257507660f89115243a01940da81b323fa2a347e340cd8e9e1d441ec80cd2e865fdc1d299d68393174c115833e815f04945ec806c815301b4000408b867e011652f8011949e022c0088a2f09ce29ac3ae810514ba27cc49287c7317a2962008c08b14d615240548a610b7a02bc008828318ba01143b48068802329ac527809b002228a2057c08b14d604140548a6114ce072402899b90dd21284a90892514b2298c3e38e3c8153022c535875d020a293c0548a6703921ba42508a5d0a4e0764a9080af14c63b1419e8a3e83b3041452e874314d6026c050989c8393094c53340a9811629ac527806914b21da40508a650c121b2c0548a5b0e06171c24c992f12522244c7084d1145213cc65140a9b32e24bc28780a92b46582cb8f809b024a4b52045c1470ece1efc5278a3f067a0fcc2a4808b14ce008c3b3840f145e01343a8899d0f020e54324951f0479020604080790b2218ca054c50f1945022e3b3806980a2514435b8297149e022c517827f0dda139c0828a3f14d61d7c9c186d32c2624a4496933b00d24f4411b8a6481171b7402886b719462f840cd8c292f8202a461a821d07dd01be00b877f0742164c714806f0e1d015602a9577011506f68a499cd249506be2fc8e8f0a2a119a0d6cc45176a34640cb8ce6834f061c032419d80da050c000419b8dba1adc6518c290df1065e11b86cf051d05860b080a9000106563878a0f14ee3b8c520419183da2b8c0fb418383521984a928f2483031e14318878082ff1434289417b8e16095a0b9c1c70f85024606b8121024625e4064400b801602420b7c00b047d058e00582aa820f002c0834161801605fa0afc00b3439056e0058976829f002c19a41458016259a0a1c00b15a505060058d4c8277002c47f41358016399a097c00b29ad04a60058f4a824b002c1f641238016311a090c00b176d04660058bde822f002c525411180162a6a082c00b14d1040e0058c8081db002c68d40e78016330a070c00b1b45036e0058c9a81af002c67440cf801636ca064c00b1a0503160058d228187002c6bf40b78016347a05ac00b0b7102be00580ae8153002c1f540a792625c4c10440a385760ba204fc761089a2a1204dc00b158501c6c04805680db002c1f84055a8e255dc30140518016) (ReplayFast.packedGroup 6 0x1e0058007004e164c00d80e30a224ae43058ff28037128400e804d004e1654b83802100ca001c00d808d21d900860c3820a80370074250804d004e1654b83800b2dfa164c9d4801b030e0d140199899143e032c1a4401bae0e01141059433082a00cc041831d0249002e013803101a2007400d80210b2a12840268161030e054403280070b264ea401e90ed0016018201ec161030e52840938033051a287c18e82f300da0f1a019c06508325e540d84031803a17fc010c161030e06240c58007004e165407197cf25720a4c7f98021014e00ca003c0270b2616540188161007a038c00397cf08e500f6250801d009a009c3bc87730b2a00c40b0818718a201942ff8599177e0f0411c40318942009c3bc877317ae5bf400e804d006217fc2cc8bd90402670cbaa81d28063009c071843325721cecab54027803a0f62003c5110ba25afc003401d80620074071850b0a2212b495c401d803a0584115804503925d5427284a1004e03cc04a8f6102f65fdcb734027803a08ac02281c92eaa5a2427486e1032500760c3822b00625d0cbfb802702aa017406080c3263200740ce4027804e4ea40ea8162806316342f98030804f009c2c6811b00635f3c0ab4027ae8600c4b9c86ef00ea00c49d487892ed2192495c85a101c600f47ea84192d121a4c37083c7019a0f2462b87590d4201945c380270f3a4c34c4e891b00aa2484624403d84565fdcba180310316062425086e9184e014c595814d012600f4a798c4f161501d6018805d012500c6bab822b068a5d0cbfb803102ae11cc03a801702b501d6239822b02ae5d5cbfb9743068a12840ad808b07464da409984e92dce052a018c3450ea25fdcba1975700ca07549d484a1006214ccbe7873d0b42038c08d87590ed2092400e80750d42022c02996890832096c1888693078e1d0c1e4879d123a202c0d28027313a31ca045c3450ea23f54b048e05184e022c1c0861f0f11007625080bf022204fc06080b9003a3f520adc75107021e143c4821704421da489981548267000c2fc400b83920194099986b0015055e1ea81792c12074a02ec0a3017d014e50f80e302ae4ae2007c06529ea08e402e938929522f24477400981460a0c0cd8071033e06dc00780530011010e554869a805700ac0ad804283bb04941bf41198232176c5a34119a196463c7e691b7208647a204bc3b907be028c14380972c160834348811902de525a08cc07103b204640ee8384820f041c530403d8772582c01e420d850e05b4086949684172b8c02241b38ede50b4296850302c1053698c845b0299063e0d98f7f031e3b2a104ceeb097500e60bc8038840f0fdc61f4205940a33ba034c0450ed601a2101c22b00ca00ac04f85b31aae172c6ae4201839207fe1158044801364e400440558dda0152011c6ed004501d63768074819b1bb406640a5814a00220f3c1e7001105fe0bf80088337066c00441af835e0022034c069001107f6c8a800883e7516c004401f803e0022045c6ed011501ee03d800883df095400441ed84ba00220f5c5730011005e00b8008802b005400440c18182002204bc097001107965be800881a30344004415d8dda05720efcb810011077634f800883b31be400440bf817e00220e5c6ed06bd07061a68008836f117400441ad95a200220cfcca30011007600e8008832f195c004419596ee00220c8ceb30011060637682de82ef630c004416f98ba00220b6c851001101ce039800882d751340044165afb600220aac92f0011054ea39800880a7014c004413f8786002209bc537001104c67238008823364ec00440df81be002208bcbf100110446ccb8008821b2f84004410b97b60022084d451001103febcc800881f34dc400440f18f7a0022077c3e90011034e9f38008819f4e2c00440c38cbe002205dc705001102e63808008816f1bec00440b38dba0022054c6d70011028e35b8008811f19bc00440878cda0022038c3210011019e387800880af1d9c9d3802280ab015402b822b03ba2b0202ac05500af008c5dc4055801201942e5811917a21d0c66785cb172e34ec2da816e8047019c0118055030e01c40044055a752008cab281890ece0cb40c5810d030e602402a8a2f2f2a575400495ed153e403c0ec8065020e514c0ed8fa6804701543b380092a5a103420583b9078228bc9d48087031208ac02b802329b2054cba197f72c0655ec16c85f903fa1664c334087aa5a4ea41dc840b081a01540048519153e021c0f88a2f222a04a405a8065222e2ec2043d52d2752102c02a8009153e146420681f1145e0ee43b38065016a06240c58a790166021c0838d271a8101ae6938b4480ab01ac9d482d32a5a103400484210456019402a8cdf187204e402b94d92af24c145b98ce480ab54b4206806b27520b4c004842100aa08ac3b394d907b203340c080f10fa901ae169952d011e103403293a90ece1efc9c48fc100d5024e4cc80a8811f0abca3782d30ece621c0c483c11f8207c40698c1300ca5f9431085632ce214845c7408b82f205da043c3df0e11021607180b480df129409b40298ed6100a008c76b0f15002667a801100520e9c05b80090b4a01bc6908a6713c20854622406f94ce002405b80292bbe2ed41d385a50e86278413b8c44805364cc008c029002206a400485d303e22ad2008c0111a02))) (q (ReplayFast.packedGroup 6 0x1c000400f8606016401b400180020f2400780190f5e007403281f129ea008401185a11c3e244c94f8b090cf630fa011c0650dce582c0de85ad1a61007600780010342007406380b500463fe43738305091e5ee407e83df0c1600960a784f08047008c05a801d118e031a011c0b5001e070c09e818100d641e494590e925223fbc0209284803b068405680008033006400e8023016a06ca00ec0c5003a07c468785ad34fe02d48a4401d8002006405681a080330074062801d00020f24011876702c204943a88bd7004a01940f8938933860634094809d004e038408180e700321d9409c832f210e08c4208931d057e64aa013c0250252019401180010792036c09180c907ee06fccb140258ece008c0b08751000207d49d480892bbe035c090813b10ca4f5446a80910f0203b4324865d0282658200ec01d004a00040fa952d07e61d9c01186a10792017c48992df123623549d4802718725444646402782c21d4435088a532c1009600e86a100020f2402f891325be31246828027004a061c9c4806503e269fc5d940258d420f2402f891318924b7c48d88d51122049464e82272a22234c5dc943304f219fc341802509421ba462792ce804b33ac4ef84f932c21344324844106660092013c3c907e60ee4a888c9c803b343c0118c3f0732324c1028cfa8033343c01183fb040e07ea007c00100320ee4706800f29d20684b48823a801f000400c80230772007400785ad018a061c010c06502be04ba007c0012dba5bf400c80232ed202bc3b5819d0ea20ef4007401d80025b74b7e801900465da405787690ed606743a883bd023e0f2400e800f80b607c4007401d8046007470f80c50192072c49288090346061c094401d923a202c0d181db034d0066b7e80012dba05841a8875106f2049414b8019003a3f944c68e0d0f0a1e2492391f322ce1da40b398dd017a465c0fc8212803b0064000816106d61d44b7e87670e7a008404493a90b325d5c00e4021821e0194a9281f1338610440d84019800205841b58751021e00643b3873d0b32577c032952503e2670c0358da680330004b6e81610ea25bf400c80212eae031c463808501d500860f8802a803b224c04c95c2800b016c0964001803a5ab40008021013600140d0801d021e1d44b7e812b0f0a1bbca4a815c8043061c002c01d004e3834000802100ca00ac0169093222200140189a47071244ac20c82fd0c4100c6032867b189100160a28107052e53a43cb8351083230fc1699111212605640249a47000a0bf4ac98314805b019409481db033205140838d0f187e54fc6c48d3a80570194a19841532ce075a013c01d004605843a8876712ae2672010d757003b00740f881a1003a00840bc83a309bd00860008187003a026c49995e1038e071499884371e0a27040b9898d00c5007605a87d0803704647e84017a0ee06d40dd8208801b0414006800714c1003600d802700ca171400e83c90042011400b800d0216296c06f93af145d00360138021003601942e28a5f0eba1ed449287c7001a28a200ec02700ca008400d800714c2171400e802b12264a7c016402b800e2984015800d8d5e003200ec021000e009c00d806514c2171401586af002e00743da8927124a22b43e396150c6a1cfc38b8153150d00b654b87b48057001c01380650042011400b8a2900020ee404b802c804f00840c380448043006c1158a61002e01a40c380650b8a14b43b58bd914ba1d0c0238a3f0ebe1e7ca9a86a702d6298a00ec01b0ebe28fa00dc017021229aa00bc105000e005c52f8a6100361f2c52e401b802e01140118a6a802f041400b8a6b0d4208ac530801b124a1f1c006401b803628fc3af824c8037005c1158a6114d6297402380a11dee28fa00bc6a104562984a3f8023310e28bc0b08a4f07e6013c13f8337076a4f6448f800dac2a2972005c001002a050a003c01b000e007400585f303820304043808f0c1e0194bae8ea1002e04fc0064017803a006c00585f30182021c0e080070186119c00b808f0c1e5d742cd81ef2c6e01bc084816108e615540ca81611d42555403285f300420ee4006402182c23a84bab80652cea05dc20c81eb0286233c08b814903d2029404f920e8017002cbe7801d0212006c00380652e865fdcbae9757004204042fb89d527e24c5c06a81e108c203e40f680c1026212b40d7907f091a167c09f8699026a05dc46781431d9e07a2010c021000e006c032801d021201ec2fc942d0072027c0f34021800e006cbae8065003a08ac75081ed027e41fa00ec00b0036008400e822b1d42001cbae8065082a0032010c01d0016051a00ec01b001608ac75080072eba019402b801d2aaa5d5c00683b9000200fc355401d800e094a006c00d0c6e3f4c0dc90d4803708ac00d81150211006e005801b003a001c63382c301a217fa00dc00704a60074005800718ce0b0c00d95b500ca5bf410c802b1b19006e0058007003a319c1618095291656d400d84e5008a5d54ce1816102f6043c3b980aa8037001c129800b077a001c00e8c670586522cada801b0b325bf4120401b800e007463382c3291201f4ada806500365f3c23096fd13ba41dc089895d098e06ec0da8203211d007600580650c42006e00d95a90585006e9c480e309e25eb42fe400b8392061c0ff4007800e009c00e80d103f9) (q (ReplayFast.packedGroup 5 0x68408480088007000c0c380050012000c3b38005000200541dc80f0800b001c001818703e1000e001810f000a04aa001c001000602cc009800b2b7a03ec0b2979c8017003c00380110006002c00b800502c2000400c8ee5027e04f4998807309e1004e001800f000e00440b0800102fe27543dc8a6f00170584000812506de0762001c00f000e004400b800502c21d44000898d0826000c0bf822d13aa1ee48ef8f5117c61dac1b18c068007003c003801702c21d44001800b05a9000e00780070022104c4c681610742005c00280012e0e016c5a780030efe477c03381df01ea0cac0b799928023004400986ef02c200740ee40138002004401180ef002e004c00d805b000a0084012801f026e1e2200fc00101ee007c11a4025802e0044009801b004200148ef402180460744010402382c20004011808f04ca616c1c0402382c200048d780c300ed00860008413016664ac028401b82c21d443b587848027004400b800502c20004009813f027a24cc99881f70202006c8c080c6803706a40b0800100420dfcc2d80c304d6007c00d4021800204940a780d313de263400d4011802e0044002814f004212dc2cd859922a206aa010c017004a004200bc1f1001100460b0837f00170d1c05a84f0800b01440038001001e002c038898d032205841d18011016e00140bc81750ee6007439d850301ba313c5f140058002002c0088161010202ec007807103220e8c377801d02e200bc0024011801e002c0b083a3002e616c00e817102d2004200ec381056e0dfa00bc16100160e8c0ba812703c640a2005c0010146003c03f8007001603bc06180a92a62010c07f400f80020422005c0b50016003c0b0807f074605d48d797cd09e20022007c00b0012000403f800f00b600440e681cf03ca012a008c009001e016c0b083a300f205f40048161030a00444c68413016a3522008c001016206b2007c08102c1002e0b083a300f201fc0008013027e05e40b8813d03e246bcbe6800b0022065c014400b82c20e8c0d48001019e003c02d400980121054004800b021e670ca9280e88017002420a800b001205843a8975509ca0194003800103620254b05848702f6005c2cd801d0042134c16a87750cc22f8c01a81250046028c0f9402180ca076c010912a80470004a45979505d605b40924021801250ca00ec00900ca002c0d8960b002e166cce1811d02c25d5404a8487000200ec1c08125021a0ac40b780d88017002403280e51722002ca198183031e44aa005c4150013000400e8009000200741dc800a803b019400c8e630472582c84c4019800e02d2004c0090831005e00b8f508003) (ReplayFast.packedGroup 0 0x3400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38159 : (runProg 6 (evenMask 217) (s38159,get4 s38159 0) p38159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,Z7047,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4668,Z7737,(R u65 Z845 65)⟩,⟨Z1570,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1570,Z1570⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3672,Z7189,(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4852 u78 78),(R (R Z7836 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),(R Z5492 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6510,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3835,Z7424,(R u68 Z378 68)⟩,⟨Z1175,(R (R Z4989 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2047,(R (R Z5621 u32 32) u96 96),Z2047,Z2047⟩,⟨Z2898,Z6781,Z2898,Z2898⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4290,Z7579,(R u109 (R u77 Z638 77) 109)⟩,⟨Z1338,(R Z5156 u106 106),Z1338,Z1338⟩,⟨Z2253,(R Z5754 u106 106),Z2253,Z2253⟩,⟨(R (R u124 Z3099 124) u128 128),Z6895,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z7081 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z899,(R Z4750 u78 78),Z7759,Z899⟩,⟨(R u65 Z1692 65),Z5383,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6206,Z2602,Z2602⟩⟩,⟨⟨Z237,Z3708,Z7220,Z237⟩,⟨Z1093,(R Z4888 u78 78),Z1093,Z1093⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5523 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z459,Z3880,Z7455,Z459⟩,⟨Z1212,(R Z5012 u106 106),Z1212,Z1212⟩,⟨Z2081,(R (R Z5649 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2926 57),Z6808,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z672,(R (R Z4426 u32 32) u96 96),(R (R Z7626 u64 64) u128 128),Z672⟩,⟨(R u124 Z1435 124),(R Z5221 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2348,Z5798,Z2348,Z2348⟩,⟨Z3203,Z6935,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7122,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R (R (R Z4801 u78 78) u91 91) u102 102),(R (R Z7786 u64 64) u128 128),Z950⟩,⟨Z1765,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨Z2660,(R Z6338 u111 111),Z2660,Z2660⟩⟩,⟨⟨Z304,Z3756,Z7251,Z304⟩,⟨Z1119,Z4926,Z1119,Z1119⟩,⟨Z1949,Z5568,Z1949,Z1949⟩,⟨Z2806,Z6713,Z2806,Z2806⟩⟩,⟨⟨Z518,(R (R Z4011 u78 78) u106 106),(R (R Z7478 u64 64) u128 128),Z518⟩,⟨(R u57 Z1254 57),Z5059,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,(R Z5687 u102 102),Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z6842,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z729 u13 13),(R (R Z4449 u32 32) u96 96),Z7661,(R Z729 u13 13)⟩,⟨(R u77 Z1485 77),(R Z5256 u102 102),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2409,Z5849,Z2409,Z2409⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6989 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,Z7146,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z7812 u111 111),(R u4 Z989 4)⟩,⟨Z1813,(R Z5463 u91 91),Z1813,Z1813⟩,⟨(R u124 Z2700 124),Z6422,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R (R Z7282 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1146,(R Z4959 u91 91),Z1146,Z1146⟩,⟨Z2010,(R (R Z5601 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z6741,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,Z7526,(R u4 Z561 4)⟩,⟨Z1313,(R (R Z5120 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2223,Z5720,Z2223,Z2223⟩,⟨(R u57 Z3013 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4556 u106 106),(R Z7694 u111 111),(R Z779 u32 32)⟩,⟨Z1533,Z5292,Z1533,Z1533⟩,⟨Z2465,Z6002,Z2465,Z2465⟩,⟨Z3375,(R Z7019 u111 111),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R (R Z7052 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z859,Z4692,Z7742,Z859⟩,⟨Z1593,(R (R Z5347 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3679,Z7195,(R u1 Z181 1)⟩,⟨(R u117 Z1059 117),(R (R Z4861 u78 78) u106 106),(R (R Z7842 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5508 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6557 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,Z7437,(R u1 Z389 1)⟩,⟨Z1179,(R Z4993 u102 102),Z1179,Z1179⟩,⟨Z2056,(R (R Z5633 u32 32) u96 96),Z2056,Z2056⟩,⟨(R Z2907 u128 128),Z6786,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4314 u91 91),Z7588,(R u109 (R u77 Z644 77) 109)⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R Z2268 u60 60),(R Z5768 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6904,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7087,(R u65 Z29 65)⟩,⟨Z913,(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z7765 u64 64) u128 128),Z913⟩,⟨(R u65 Z1703 65),Z5401,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R Z6222 u111 111),Z2610,Z2610⟩⟩,⟨⟨Z250,Z3716,Z7230,Z250⟩,⟨Z1101,(R Z4894 u78 78),Z1101,Z1101⟩,⟨Z1925,Z5535,Z1925,Z1925⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3884,Z7459,(R Z487 u78 78)⟩,⟨Z1224,Z5022,Z1224,Z1224⟩,⟨(R u57 Z2091 57),(R Z5659 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2930 121),Z6820,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,(R (R (R Z4431 u32 32) u96 96) u106 106),Z7641,Z705⟩,⟨Z1449,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1449,Z1449⟩,⟨Z2362,Z5803,Z2362,Z2362⟩,⟨(R (R Z3207 u125 125) u128 128),Z6941,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,Z7131,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4808 u78 78) u91 91),(R Z7791 u111 111),(R Z967 u91 91)⟩,⟨Z1782,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1782,Z1782⟩,⟨Z2666,Z6354,Z2666,Z2666⟩⟩,⟨⟨Z316,Z3760,(R (R Z7256 u64 64) u128 128),Z316⟩,⟨Z1124,Z4931,Z1124,Z1124⟩,⟨Z1984,Z5583,Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6720,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z532,(R (R Z4069 u32 32) u96 96),(R (R Z7485 u64 64) u128 128),Z532⟩,⟨(R u121 Z1271 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5692 u102 102),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z737,(R (R Z4461 u32 32) u96 96),(R Z7670 u111 111),Z737⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨Z2419,Z5862,Z2419,Z2419⟩,⟨Z3333,(R Z6998 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,(R Z7155 u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z7817 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1817,(R (R Z5469 u91 91) u106 106),Z1817,Z1817⟩,⟨(R u124 Z2706 124),(R (R Z6446 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3801,(R (R Z7289 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1157,(R Z4969 u106 106),Z1157,Z1157⟩,⟨(R Z2025 u111 111),(R (R Z5606 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2848 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4220,Z7540,(R u68 Z574 68)⟩,⟨Z1319,(R (R Z5125 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2235,Z5732,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6875 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z791,(R Z4576 u106 106),Z7699,Z791⟩,⟨(R Z1548 u96 96),Z5301,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2475 u64 64),(R Z6018 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3384,(R Z7028 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7072,(R u1 Z15 1)⟩,⟨Z882,(R Z4740 u78 78),(R (R Z7747 u64 64) u128 128),Z882⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5352 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6146,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R Z7199 u111 111),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R (R Z4866 u78 78) u106 106),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R (R Z7443 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1186,(R Z5002 u106 106),Z1186,Z1186⟩,⟨Z2065,(R (R Z5638 u32 32) u96 96),Z2065,Z2065⟩,⟨(R Z2911 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z664,(R (R Z4369 u32 32) u96 96),Z7600,Z664⟩,⟨Z1363,(R (R Z5195 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u124 Z2278 124),(R Z5773 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6910,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,Z7098,(R u65 Z33 65)⟩,⟨Z917,(R Z4783 u78 78),Z7772,Z917⟩,⟨Z1729,Z5417,Z1729,Z1729⟩,⟨Z2634,Z6302,Z2634,Z2634⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3725,Z7238,(R (R Z276 u78 78) u102 102)⟩,⟨Z1107,(R Z4903 u78 78),Z1107,Z1107⟩,⟨Z1937,(R Z5542 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6674,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z3922 u32 32) u96 96),(R Z7465 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1232 u96 96),Z5038,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2125 121),(R (R Z5665 u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z6825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z713,(R (R Z4441 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),Z713⟩,⟨(R Z1471 u13 13),(R (R Z5240 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2366,Z5813,Z2366,Z2366⟩,⟨(R Z3232 u64 64),Z6965,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3577,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4814 u78 78) u102 102),Z7797,(R u4 Z973 4)⟩,⟨Z1792,(R (R Z5450 u91 91) u102 102),Z1792,Z1792⟩,⟨Z2673,Z6378,Z2673,Z2673⟩⟩,⟨⟨Z328,Z3775,(R Z7262 u111 111),Z328⟩,⟨Z1128,(R Z4940 u102 102),Z1128,Z1128⟩,⟨Z1998,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1998,Z1998⟩,⟨(R u53 Z2820 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z544 u91 91),Z4080,Z7492,(R Z544 u91 91)⟩,⟨Z1288,(R Z5093 u91 91),Z1288,Z1288⟩,⟨Z2202,(R Z5700 u102 102),Z2202,Z2202⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6852,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4466 u32 32) u96 96),(R Z7675 u111 111),(R u77 Z745 77)⟩,⟨Z1508,(R Z5268 u106 106),Z1508,Z1508⟩,⟨(R Z2425 u45 45),Z5962,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3341,(R Z7006 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3635,(R (R Z7162 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4840 u78 78) u102 102),(R (R Z7822 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R Z5475 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6462,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3808,Z7402,(R u68 Z361 68)⟩,⟨Z1162,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1162,Z1162⟩,⟨(R Z2029 u111 111),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),Z6754,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4252,(R (R Z7560 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1326,(R Z5131 u102 102),Z1326,Z1326⟩,⟨Z2239,Z5737,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4620,Z7703,(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5309,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2491,Z6042,Z2491,Z2491⟩,⟨Z3412,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7076,(R u65 Z21 65)⟩,⟨Z890,(R Z4745 u78 78),(R (R Z7753 u64 64) u128 128),Z890⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5373 u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2582,Z6178,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3691,Z7206,(R u65 Z214 65)⟩,⟨Z1079,(R Z4872 u78 78),Z1079,Z1079⟩,⟨(R u53 Z1874 53),(R (R Z5517 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R Z7450 u111 111),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),Z5007,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2077 u102 102),(R (R Z5643 u32 32) u96 96),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2918 57),Z6801,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z668,Z4398,(R Z7615 u111 111),Z668⟩,⟨(R Z1415 u32 32),(R Z5215 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u109 (R u77 Z2328 77) 109),(R Z5782 u106 106),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R Z3181 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,Z7112,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R (R Z4787 u78 78) u102 102),(R Z7779 u111 111),Z938⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2646,Z6322,Z2646,Z2646⟩⟩,⟨⟨Z295,Z3730,(R Z7245 u111 111),Z295⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨Z1945,Z5553,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z6689 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z512,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7470,Z512⟩,⟨(R u57 Z1239 57),Z5052,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,(R Z5673 u102 102),Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z6833,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z723,(R (R Z4445 u32 32) u96 96),Z7655,Z723⟩,⟨(R u77 Z1476 77),(R (R Z5246 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z5841,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3237,(R Z6979 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3583,Z7141,(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R Z7805 u111 111),(R u4 Z982 4)⟩,⟨Z1802,(R Z5455 u91 91),Z1802,Z1802⟩,⟨(R Z2692 u60 60),Z6406,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z333,Z3782,(R (R Z7271 u64 64) u128 128),Z333⟩,⟨Z1134,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨Z2003,(R (R (R Z5596 u32 32) u96 96) u102 102),Z2003,Z2003⟩,⟨(R u117 Z2834 117),Z6736,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4137 u32 32) u96 96),(R (R Z7511 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1302,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1302,Z1302⟩,⟨Z2212,(R Z5711 u106 106),Z2212,Z2212⟩,⟨Z2999,Z6859,Z2999,Z2999⟩⟩,⟨⟨Z760,(R Z4494 u102 102),(R (R Z7684 u64 64) u128 128),Z760⟩,⟨Z1518,(R Z5276 u106 106),Z1518,Z1518⟩,⟨Z2458,Z5982,Z2458,Z2458⟩,⟨Z3355,(R Z7013 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,(R (R Z7169 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4847 u78 78) u102 102),(R (R Z7829 u64 64) u128 128),Z1023⟩,⟨(R u4 Z1834 4),(R Z5480 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3828,Z7412,(R u68 Z371 68)⟩,⟨Z1166,(R (R Z4984 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2038,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2038,Z2038⟩,⟨Z2891,(R Z6761 u111 111),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),(R Z4266 u102 102),Z7572,(R u68 Z590 68)⟩,⟨Z1331,Z5141,Z1331,Z1331⟩,⟨Z2243,Z5743,Z2243,Z2243⟩,⟨(R u124 Z3092 124),Z6888,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4654,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z814 1)⟩,⟨Z1566,(R Z5325 u91 91),Z1566,Z1566⟩,⟨(R (R Z2501 u111 111) u128 128),Z6077,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3418,Z7041,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7048,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4672,(R Z7738 u111 111),(R u65 Z849 65)⟩,⟨Z1571,(R (R Z5343 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2506 u128 128),Z6110,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3674,Z7191,(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R Z4855 u78 78),(R Z7837 u111 111),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R Z5493 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,Z7425,(R u68 Z379 68)⟩,⟨Z1176,(R (R Z4990 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2052,(R (R Z5623 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2901,Z6782,Z2901,Z2901⟩⟩,⟨⟨(R u77 Z639 77),Z4291,Z7584,(R u77 Z639 77)⟩,⟨Z1339,Z5158,Z1339,Z1339⟩,⟨Z2264,(R Z5756 u106 106),Z2264,Z2264⟩,⟨(R (R u124 Z3100 124) u128 128),Z6897,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,Z7084,(R u65 Z26 65)⟩,⟨Z901,(R Z4752 u78 78),(R Z7760 u111 111),Z901⟩,⟨(R u65 Z1694 65),Z5388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z6210,Z2606,Z2606⟩⟩,⟨⟨Z243,Z3710,Z7223,Z243⟩,⟨Z1097,(R Z4890 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1913 117),(R Z5525 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z461,Z3881,Z7456,Z461⟩,⟨Z1215,(R Z5017 u106 106),Z1215,Z1215⟩,⟨(R Z2082 u102 102),(R (R Z5652 u32 32) u96 96),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2927 57),Z6809,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z675 u13 13),(R (R Z4428 u32 32) u96 96),(R Z7627 u111 111),(R Z675 u13 13)⟩,⟨(R u124 Z1436 124),(R (R Z5222 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2359,Z5800,Z2359,Z2359⟩,⟨Z3204,Z6936,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R (R (R Z4803 u78 78) u91 91) u106 106),Z7787,Z956⟩,⟨Z1770,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1770,Z1770⟩,⟨Z2661,Z6342,Z2661,Z2661⟩⟩,⟨⟨Z306,Z3757,Z7252,Z306⟩,⟨Z1121,(R Z4927 u106 106),Z1121,Z1121⟩,⟨Z1950,Z5570,Z1950,Z1950⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z520,(R Z4016 u78 78),(R Z7480 u111 111),Z520⟩,⟨Z1256,(R (R Z5060 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2159,(R Z5688 u102 102),Z2159,Z2159⟩,⟨(R u57 Z2952 57),Z6843,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4450 u32 32) u96 96),Z7663,(R u77 Z732 77)⟩,⟨(R u77 Z1487 77),(R Z5257 u102 102),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2410,Z5852,Z2410,Z2410⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z6991 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,(R Z7149 u111 111),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R Z7814 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1814,(R (R Z5464 u91 91) u106 106),Z1814,Z1814⟩,⟨(R u124 Z2701 124),Z6425,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3792,(R Z7284 u111 111),(R u4 Z341 4)⟩,⟨Z1151,(R Z4960 u91 91),Z1151,Z1151⟩,⟨Z2013,(R (R Z5602 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u117 Z2845 117),Z6742,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4201 u32 32) u96 96),(R Z7528 u111 111),(R u4 Z563 4)⟩,⟨Z1315,(R (R Z5121 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2224,Z5721,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6870,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z780,(R Z4564 u106 106),Z7695,Z780⟩,⟨Z1535,Z5294,Z1535,Z1535⟩,⟨Z2467,Z6005,Z2467,Z2467⟩,⟨Z3376,(R (R Z7021 u64 64) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7068,(R u1 Z12 1)⟩,⟨Z864,Z4708,Z7743,Z864⟩,⟨Z1594,(R (R Z5348 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3680,Z7196,(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),(R (R Z4862 u78 78) u106 106),(R (R Z7845 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3854,Z7439,(R u1 Z395 1)⟩,⟨Z1180,(R Z4997 u102 102),Z1180,Z1180⟩,⟨Z2061,(R (R Z5634 u32 32) u96 96),Z2061,Z2061⟩,⟨Z2908,Z6787,Z2908,Z2908⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7596 u64 64) u128 128),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨Z2273,(R Z5769 u106 106),Z2273,Z2273⟩,⟨(R (R u124 Z3104 124) u128 128),Z6906,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z7089,(R u65 Z30 65)⟩,⟨Z914,(R (R Z4756 u78 78) u102 102),(R (R (R Z7767 u64 64) u111 111) u128 128),Z914⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨Z2611,(R (R Z6230 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨Z251,Z3718,Z7234,Z251⟩,⟨Z1102,(R Z4896 u78 78),Z1102,Z1102⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6657,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3885,(R (R Z7460 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1229 u96 96),Z5025,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2093 57),(R Z5661 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),Z6821,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7642 u64 64) u128 128),Z710⟩,⟨Z1458,(R (R Z5236 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2363,Z5807,Z2363,Z2363⟩,⟨(R (R Z3208 u125 125) u128 128),Z6942,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,Z7132,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4811 u78 78) u91 91),(R (R Z7793 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1787,(R (R Z5443 u91 91) u102 102),Z1787,Z1787⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨Z317,Z3761,Z7259,Z317⟩,⟨Z1125,Z4933,Z1125,Z1125⟩,⟨Z1986,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z6722,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4070 u32 32) u96 96),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R Z5088 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5694 u102 102),Z2194,Z2194⟩,⟨(R u57 Z2956 57),Z6848,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z739,(R (R Z4462 u32 32) u96 96),Z7671,Z739⟩,⟨Z1505,Z5263,Z1505,Z1505⟩,⟨Z2420,Z5954,Z2420,Z2420⟩,⟨Z3335,(R (R Z7000 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,(R (R Z7157 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4837 u32 32) u78 78) u96 96),Z7819,(R u68 Z1006 68)⟩,⟨Z1818,(R (R Z5471 u91 91) u106 106),Z1818,Z1818⟩,⟨(R u124 Z2707 124),Z6450,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3803,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u4 Z351 4)⟩,⟨Z1158,Z4972,Z1158,Z1158⟩,⟨Z2026,(R (R Z5607 u32 32) u96 96),Z2026,Z2026⟩,⟨Z2857,Z6749,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z577 68),Z4226,(R (R Z7545 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1320,(R (R Z5126 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2236 u111 111),Z5733,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6877 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z793,(R Z4583 u106 106),Z7700,Z793⟩,⟨(R (R Z1549 u78 78) u96 96),Z5302,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2476,Z6022,Z2476,Z2476⟩,⟨Z3385,(R (R Z7030 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,Z7073,(R u1 Z16 1)⟩,⟨Z885,(R (R Z4741 u78 78) u106 106),Z7748,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5353 u102 102) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2560,(R Z6158 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R (R Z7201 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z4867 u78 78) u106 106),(R (R Z7851 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z6578,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,Z7444,(R u65 Z422 65)⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨Z2066,(R (R Z5639 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u57 Z2914 57),Z6795,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z665,(R (R Z4370 u32 32) u96 96),Z7601,Z665⟩,⟨Z1367,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨(R u124 Z2285 124),(R Z5775 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3158,Z6911,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R (R Z7106 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z924,(R (R Z4784 u78 78) u91 91),(R Z7773 u111 111),Z924⟩,⟨Z1734,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2635,Z6310,Z2635,Z2635⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3726,Z7239,(R (R Z279 u78 78) u102 102)⟩,⟨Z1108,(R (R Z4908 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1939,(R Z5544 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2780 117),(R Z6678 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R Z3935 u106 106),Z7466,Z493⟩,⟨(R Z1233 u96 96),Z5041,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5666 u102 102) u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2937 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,(R (R Z4442 u32 32) u96 96),Z7652,Z714⟩,⟨(R Z1472 u13 13),(R (R Z5241 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2367,Z5816,Z2367,Z2367⟩,⟨(R Z3233 u64 64),(R Z6968 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,Z7137,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z4819 u78 78),(R Z7800 u111 111),(R u4 Z976 4)⟩,⟨Z1796,(R (R Z5452 u91 91) u102 102),Z1796,Z1796⟩,⟨Z2678,Z6394,Z2678,Z2678⟩⟩,⟨⟨Z329,Z3776,Z7263,Z329⟩,⟨Z1129,(R Z4942 u106 106),Z1129,Z1129⟩,⟨Z2000,(R (R (R Z5592 u32 32) u96 96) u102 102),Z2000,Z2000⟩,⟨(R u53 Z2821 53),Z6731,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4088,(R (R Z7500 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1296,(R Z5101 u91 91),Z1296,Z1296⟩,⟨Z2207,(R Z5704 u102 102),Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z6853 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4468 u32 32) u96 96),(R (R Z7677 u64 64) u128 128),(R Z756 u111 111)⟩,⟨Z1509,(R Z5272 u106 106),Z1509,Z1509⟩,⟨Z2454,Z5970,Z2454,Z2454⟩,⟨Z3351,(R (R Z7008 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3637,(R Z7164 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4842 u78 78) u102 102),(R Z7824 u111 111),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R Z5476 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6466,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7404,(R u68 Z365 68)⟩,⟨Z1163,(R (R Z4980 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2030,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z6755,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4261 u32 32) u96 96),(R (R Z7563 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1328,(R Z5133 u102 102),Z1328,Z1328⟩,⟨(R Z2240 u111 111),Z5739,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3086 124),(R (R Z6883 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4650,(R (R Z7704 u64 64) u128 128),(R (R Z808 u78 78) u96 96)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2493,Z6054,Z2493,Z2493⟩,⟨Z3413,(R (R Z7036 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7077,(R u65 Z22 65)⟩,⟨Z891,(R Z4746 u78 78),Z7755,Z891⟩,⟨Z1659,(R Z5375 u106 106),Z1659,Z1659⟩,⟨Z2585,Z6182,Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3692,Z7208,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,(R Z4874 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1877 53),(R (R Z5519 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6602,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3877,(R (R Z7452 u64 64) u128 128),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1208 u32 32),Z5008,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2078 u102 102),(R (R Z5645 u32 32) u96 96),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2920 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z669,Z4406,(R (R Z7617 u64 64) u128 128),Z669⟩,⟨(R Z1418 u60 60),(R Z5217 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z5785 u106 106),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R Z3182 u64 64),Z6932,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4792 u78 78),(R (R Z7781 u64 64) u128 128),Z940⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z6326,Z2649,Z2649⟩⟩,⟨⟨Z301,Z3732,(R (R Z7247 u64 64) u128 128),Z301⟩,⟨Z1115,(R Z4922 u91 91),Z1115,Z1115⟩,⟨Z1946,Z5555,Z1946,Z1946⟩,⟨(R u117 Z2786 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z514,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7475,Z514⟩,⟨(R u57 Z1242 57),Z5053,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5675 u102 102),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,(R (R Z4446 u32 32) u96 96),Z7656,Z724⟩,⟨Z1478,(R Z5247 u102 102),Z1478,Z1478⟩,⟨Z2406,Z5842,Z2406,Z2406⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z6981 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R Z7142 u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4827 u32 32) u78 78) u96 96),Z7806,(R u4 Z984 4)⟩,⟨Z1803,(R Z5457 u91 91),Z1803,Z1803⟩,⟨Z2693,Z6410,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3784,(R Z7275 u111 111),Z334⟩,⟨Z1135,(R (R Z4954 u91 91) u102 102),Z1135,Z1135⟩,⟨Z2004,(R (R (R Z5597 u32 32) u96 96) u102 102),Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z6738,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4138 u32 32) u96 96),Z7512,(R u4 Z555 4)⟩,⟨Z1305,(R (R Z5116 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2215,(R Z5713 u106 106),Z2215,Z2215⟩,⟨(R u57 Z3010 57),(R Z6860 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z762,Z4520,(R (R (R Z7686 u64 64) u111 111) u128 128),Z762⟩,⟨Z1519,Z5279,Z1519,Z1519⟩,⟨Z2459,Z5986,Z2459,Z2459⟩,⟨Z3357,(R (R Z7015 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z4848 u78 78) u102 102),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R Z5488 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3829,Z7416,(R u68 Z372 68)⟩,⟨Z1169,(R (R Z4985 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2040,(R (R Z5618 u32 32) u96 96),Z2040,Z2040⟩,⟨Z2892,(R (R Z6763 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z592 68),Z4270,Z7576,(R u68 Z592 68)⟩,⟨Z1335,Z5144,Z1335,Z1335⟩,⟨Z2246,Z5746,Z2246,Z2246⟩,⟨(R u124 Z3093 124),Z6889,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u1 Z819 1),Z4656,Z7733,(R u1 Z819 1)⟩,⟨Z1567,(R (R Z5327 u32 32) u96 96),Z1567,Z1567⟩,⟨(R Z2502 u111 111),Z6078,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3420,Z7042,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z7049,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z4674,Z7739,(R u65 Z851 65)⟩,⟨Z1572,(R (R Z5345 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2507,Z6114,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z174 68),Z3675,Z7192,(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R Z4858 u78 78),(R (R Z7839 u64 64) u128 128),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R Z5498 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6534,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,Z3839,Z7428,Z384⟩,⟨Z1177,(R Z4991 u102 102),Z1177,Z1177⟩,⟨Z2053,(R (R Z5624 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2904,Z6783,Z2904,Z2904⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4294,Z7586,(R u109 (R u77 Z640 77) 109)⟩,⟨Z1340,Z5161,Z1340,Z1340⟩,⟨(R Z2266 u60 60),(R Z5757 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6898 u111 111),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,Z7085,(R u65 Z27 65)⟩,⟨Z908,(R (R Z4753 u78 78) u91 91),(R (R Z7762 u64 64) u128 128),Z908⟩,⟨(R u65 Z1698 65),Z5398,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6214,Z2607,Z2607⟩⟩,⟨⟨Z248,Z3712,(R (R Z7226 u64 64) u128 128),Z248⟩,⟨Z1098,(R Z4892 u78 78),Z1098,Z1098⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5531 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2757 53),(R Z6642 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z462,Z3882,Z7457,Z462⟩,⟨Z1218,(R Z5019 u106 106),Z1218,Z1218⟩,⟨Z2083,(R (R Z5653 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z676 u13 13),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R (R Z7631 u64 64) u111 111) u128 128),(R Z676 u13 13)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5225 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2360,Z5801,Z2360,Z2360⟩,⟨(R (R Z3205 u125 125) u128 128),Z6937,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3555,Z7128,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4804 u78 78) u91 91),(R Z7788 u111 111),(R Z964 u91 91)⟩,⟨Z1773,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1773,Z1773⟩,⟨Z2663,(R (R Z6346 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z310,Z3758,Z7253,Z310⟩,⟨Z1122,Z4928,Z1122,Z1122⟩,⟨Z1977,Z5571,Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z6718,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z523,(R Z4030 u78 78),(R (R Z7482 u64 64) u128 128),Z523⟩,⟨(R u121 Z1268 121),(R Z5061 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2161,(R Z5689 u102 102),Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z6844,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4453 u32 32) u96 96),(R Z7664 u111 111),(R u77 Z733 77)⟩,⟨(R u77 Z1490 77),(R Z5258 u106 106),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2411,Z5855,Z2411,Z2411⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,(R (R Z7151 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z7815 u111 111),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5466 u91 91) u106 106),Z1815,Z1815⟩,⟨(R u124 Z2703 124),Z6426,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R (R Z7286 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1155,(R (R Z4966 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2016,(R (R Z5603 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z6744,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4202 u32 32) u96 96),(R (R Z7530 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1316,(R (R Z5122 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R Z6871 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4567 u106 106),(R (R Z7696 u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1544,Z5296,Z1544,Z1544⟩,⟨Z2469,Z6006,Z2469,Z2469⟩,⟨Z3378,Z7023,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,Z7070,(R u1 Z13 1)⟩,⟨Z873,(R (R Z4736 u78 78) u91 91),Z7744,Z873⟩,⟨Z1595,(R (R Z5350 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3682,Z7197,(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z4863 u78 78) u106 106),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R Z5510 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R Z7441 u111 111),(R u65 Z415 65)⟩,⟨Z1181,(R Z5000 u102 102),Z1181,Z1181⟩,⟨Z2062,(R (R Z5636 u32 32) u96 96),Z2062,Z2062⟩,⟨(R Z2909 u128 128),Z6789,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4366 u91 91),Z7597,(R (R u77 Z646 77) u78 78)⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,⟨(R u124 Z2274 124),(R Z5770 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6907,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R (R Z7094 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z915,(R (R Z4758 u78 78) u106 106),(R (R Z7768 u64 64) u128 128),Z915⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨Z2613,Z6294,Z2613,Z2613⟩⟩,⟨⟨Z254,Z3719,(R Z7235 u111 111),Z254⟩,⟨Z1103,(R Z4897 u78 78),Z1103,Z1103⟩,⟨Z1931,Z5538,Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R Z6662 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3886,Z7461,(R Z490 u106 106)⟩,⟨(R Z1230 u96 96),Z5027,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5662 u102 102),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2933 121),Z6823,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,(R (R Z4434 u32 32) u96 96),Z7647,Z711⟩,⟨Z1469,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨Z2364,Z5809,Z2364,Z2364⟩,⟨(R Z3209 u125 125),(R (R Z6945 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3574,Z7133,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4812 u78 78) u91 91),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z969 u91 91)⟩,⟨Z1789,(R (R Z5445 u91 91) u102 102),Z1789,Z1789⟩,⟨Z2669,Z6362,Z2669,Z2669⟩⟩,⟨⟨Z322,Z3762,Z7260,Z322⟩,⟨Z1126,(R Z4937 u91 91),Z1126,Z1126⟩,⟨Z1990,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z541,(R (R Z4071 u32 32) u96 96),(R (R Z7488 u64 64) u128 128),Z541⟩,⟨(R u121 Z1280 121),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5696 u102 102),Z2196,Z2196⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6850,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4464 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R u77 Z742 77)⟩,⟨Z1506,Z5266,Z1506,Z1506⟩,⟨Z2421,Z5957,Z2421,Z2421⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7159,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u102 102),(R Z7820 u111 111),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R Z5472 u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2709 124),Z6454,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3805,(R (R Z7292 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1160,Z4973,Z1160,Z1160⟩,⟨(R Z2027 u111 111),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2859,Z6751,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z580 68),Z4228,(R (R Z7551 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1322,(R Z5127 u102 102),Z1322,Z1322⟩,⟨(R Z2237 u111 111),Z5734,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),(R Z6878 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4596,Z7701,(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5305,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2477 u64 64),(R (R Z6026 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3386,(R Z7031 u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,Z7074,(R u1 Z18 1)⟩,⟨Z887,(R Z4742 u78 78),Z7749,Z887⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5356 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2576,(R (R Z6166 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3689,Z7202,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1070,(R Z4870 u78 78),(R (R (R Z7852 u64 64) u111 111) u128 128),Z1070⟩,⟨Z1865,(R (R Z5515 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2747 117),(R Z6589 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3874,Z7447,(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1203 u32 32),Z5005,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,(R (R Z5641 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u57 Z2916 57),Z6797,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,(R (R Z4372 u32 32) u96 96),(R Z7602 u111 111),Z666⟩,⟨Z1394,(R Z5211 u91 91),Z1394,Z1394⟩,⟨(R u124 Z2287 124),(R Z5778 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3179 u64 64),Z6912,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3534,Z7108,Z35⟩,⟨Z930,(R Z4785 u78 78),(R (R Z7775 u64 64) u128 128),Z930⟩,⟨Z1735,(R Z5424 u91 91),Z1735,Z1735⟩,⟨Z2639,Z6314,Z2639,Z2639⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3727,Z7243,(R (R Z280 u78 78) u102 102)⟩,⟨Z1110,(R Z4909 u102 102),Z1110,Z1110⟩,⟨Z1940,(R Z5550 u106 106),Z1940,Z1940⟩,⟨(R u117 Z2781 117),Z6682,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z500,(R Z3994 u78 78),(R (R Z7467 u64 64) u128 128),Z500⟩,⟨(R Z1234 u96 96),Z5046,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5668 u102 102) u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2938 121),Z6830,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,(R (R Z4443 u32 32) u96 96),Z7653,Z715⟩,⟨(R Z1473 u13 13),(R (R Z5243 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2368,Z5838,Z2368,Z2368⟩,⟨(R Z3234 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,Z7139,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R Z4824 u78 78),Z7801,(R u4 Z978 4)⟩,⟨Z1797,(R (R Z5453 u91 91) u102 102),Z1797,Z1797⟩,⟨Z2679,(R (R Z6398 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z330,Z3778,(R (R Z7264 u64 64) u128 128),Z330⟩,⟨Z1130,Z4950,Z1130,Z1130⟩,⟨Z2001,(R (R (R Z5593 u32 32) u96 96) u102 102),Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6733,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4130 u91 91),Z7503,(R u4 Z548 4)⟩,⟨Z1299,(R (R Z5102 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2208,(R Z5707 u102 102),Z2208,Z2208⟩,⟨(R u121 Z2979 121),Z6854,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,(R Z4486 u102 102),(R (R Z7681 u64 64) u128 128),Z758⟩,⟨Z1510,(R Z5273 u106 106),Z1510,Z1510⟩,⟨Z2455,Z5974,Z2455,Z2455⟩,⟨Z3352,Z7009,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,(R (R Z7166 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4843 u78 78) u102 102),(R (R Z7826 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z5477 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6470,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3826,Z7405,(R u68 Z366 68)⟩,⟨Z1164,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨Z2032,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2032,Z2032⟩,⟨Z2882,Z6758,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4262 u32 32) u96 96),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z587 68)⟩,⟨Z1329,(R Z5136 u102 102),Z1329,Z1329⟩,⟨(R Z2241 u111 111),Z5741,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3087 124),Z6884,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z809 u96 96),Z4651,(R (R Z7722 u64 64) u128 128),(R Z809 u96 96)⟩,⟨Z1564,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1564,Z1564⟩,⟨Z2495,Z6062,Z2495,Z2495⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,Z7078,(R u65 Z23 65)⟩,⟨Z895,(R Z4747 u78 78),(R Z7756 u111 111),Z895⟩,⟨(R u1 Z1663 1),(R Z5376 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6186,Z2598,Z2598⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3696,(R (R Z7214 u64 64) u128 128),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,(R Z4875 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1881 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2753,Z6606,Z2753,Z2753⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3878,Z7453,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1209,Z5010,Z1209,Z1209⟩,⟨(R Z2079 u102 102),(R (R Z5646 u32 32) u96 96),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2921 57),Z6806,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z670,(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7620 u111 111),Z670⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5218 u91 91),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u109 (R u77 Z2339 77) 109),(R Z5788 u106 106),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3183,Z6933,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3545,Z7119,(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R Z4798 u78 78),Z7782,Z944⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2658,Z6330,Z2658,Z2658⟩⟩,⟨⟨Z302,Z3750,Z7248,Z302⟩,⟨Z1116,(R (R Z4924 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1947,Z5558,Z1947,Z1947⟩,⟨(R u117 Z2788 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z515,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7476 u111 111),Z515⟩,⟨(R u57 Z1248 57),Z5056,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,(R Z5676 u102 102),Z2154,Z2154⟩,⟨(R (R u121 Z2945 121) u125 125),Z6839,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z725,(R (R Z4447 u32 32) u96 96),(R Z7657 u111 111),Z725⟩,⟨(R u77 Z1479 77),(R (R Z5248 u102 102) u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨(R (R Z3259 u125 125) u128 128),Z6983,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7143,(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z7807 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1805,(R Z5458 u91 91),Z1805,Z1805⟩,⟨(R u124 Z2694 124),Z6414,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R (R Z7277 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1137,(R (R Z4956 u91 91) u106 106),Z1137,Z1137⟩,⟨Z2007,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2007,Z2007⟩,⟨(R u117 Z2836 117),Z6739,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4140 u32 32) u96 96),(R (R Z7521 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1310,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1310,Z1310⟩,⟨Z2217,(R Z5716 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z771,Z4528,(R (R Z7687 u64 64) u128 128),Z771⟩,⟨Z1520,Z5281,Z1520,Z1520⟩,⟨Z2461,Z5990,Z2461,Z2461⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,(R (R Z7172 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R (R Z4849 u78 78) u106 106),(R (R Z7832 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R Z5489 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,Z7421,(R u68 Z373 68)⟩,⟨Z1172,(R (R Z4986 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2044,(R (R Z5619 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2895,Z6779,Z2895,Z2895⟩⟩,⟨⟨Z595,(R Z4275 u106 106),(R (R Z7577 u64 64) u128 128),Z595⟩,⟨Z1336,Z5147,Z1336,Z1336⟩,⟨Z2247,Z5749,Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z6890,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4658,Z7735,(R u65 Z840 65)⟩,⟨Z1568,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1568,Z1568⟩,⟨(R (R Z2503 u111 111) u128 128),Z6082,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3422,Z7043,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R Z7050 u111 111),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4690,(R (R Z7740 u64 64) u128 128),(R u65 Z854 65)⟩,⟨Z1573,(R (R Z5346 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6118,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3677,Z7193,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R (R Z4859 u78 78) u106 106),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R Z5502 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3840,(R (R Z7433 u64 64) u128 128),Z387⟩,⟨Z1178,(R (R Z4992 u102 102) u106 106),Z1178,Z1178⟩,⟨Z2055,(R (R Z5632 u32 32) u96 96),Z2055,Z2055⟩,⟨(R Z2906 u128 128),Z6784,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4309,(R (R Z7587 u64 64) u128 128),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1346,Z5173,Z1346,Z1346⟩,⟨(R Z2267 u60 60),(R Z5760 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3102 124),(R (R Z6900 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7086,(R u65 Z28 65)⟩,⟨Z911,(R Z4754 u78 78),(R Z7763 u111 111),Z911⟩,⟨(R u65 Z1700 65),Z5399,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6218,Z2608,Z2608⟩⟩,⟨⟨Z249,Z3713,Z7229,Z249⟩,⟨Z1100,(R Z4893 u78 78),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5532 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z464,Z3883,(R Z7458 u111 111),Z464⟩,⟨Z1221,(R Z5020 u106 106),Z1221,Z1221⟩,⟨(R u57 Z2086 57),(R Z5657 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z6819,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z677 u13 13),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7632 u64 64) u128 128),(R Z677 u13 13)⟩,⟨Z1447,Z5228,Z1447,Z1447⟩,⟨Z2361,Z5802,Z2361,Z2361⟩,⟨(R (R Z3206 u125 125) u128 128),Z6940,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,Z7129,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,(R (R Z4807 u78 78) u91 91),(R (R Z7790 u64 64) u128 128),Z966⟩,⟨Z1779,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1779,Z1779⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨Z315,Z3759,(R Z7254 u111 111),Z315⟩,⟨Z1123,Z4930,Z1123,Z1123⟩,⟨Z1982,Z5576,Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z6719,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z526,(R Z4063 u91 91),(R Z7483 u111 111),Z526⟩,⟨(R u121 Z1270 121),Z5072,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2162,(R Z5691 u102 102),Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R Z6845 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4454 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R u77 Z734 77)⟩,⟨(R Z1495 u125 125),Z5261,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2418,Z5859,Z2418,Z2418⟩,⟨Z3331,Z6995,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3595,Z7154,(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z1002 68)⟩,⟨Z1816,(R (R Z5468 u91 91) u106 106),Z1816,Z1816⟩,⟨Z2705,Z6430,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z346 4),Z3800,(R Z7287 u111 111),(R u4 Z346 4)⟩,⟨Z1156,(R Z4967 u102 102),Z1156,Z1156⟩,⟨(R Z2024 u111 111),(R (R Z5604 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2847 117),(R Z6745 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4204 u32 32) u96 96),(R (R Z7538 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1317,(R (R Z5123 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2230,Z5724,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6873 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4570 u106 106),Z7698,(R Z784 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5297,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2472,Z6013,Z2472,Z2472⟩,⟨Z3382,(R (R Z7026 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,Z7071,(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z7745 u111 111),Z879⟩,⟨Z1599,(R (R Z5351 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3683,Z7198,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1065 117),(R (R Z4864 u78 78) u106 106),(R (R Z7848 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3866,Z7442,(R u77 (R u65 Z418 65) 77)⟩,⟨Z1182,(R Z5001 u102 102),Z1182,Z1182⟩,⟨Z2064,(R (R Z5637 u32 32) u96 96),Z2064,Z2064⟩,⟨(R Z2910 u128 128),(R Z6790 u111 111),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z663,(R Z4368 u91 91),Z7599,Z663⟩,⟨Z1358,(R Z5193 u91 91),Z1358,Z1358⟩,⟨(R u124 Z2276 124),(R Z5772 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6908,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7096,(R u65 Z32 65)⟩,⟨Z916,(R (R (R Z4771 u32 32) u78 78) u96 96),Z7770,Z916⟩,⟨Z1720,Z5411,Z1720,Z1720⟩,⟨Z2623,Z6298,Z2623,Z2623⟩⟩,⟨⟨(R Z275 u78 78),Z3721,(R (R Z7237 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1104,(R Z4900 u78 78),Z1104,Z1104⟩,⟨Z1935,Z5541,Z1935,Z1935⟩,⟨(R u53 Z2762 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3911,Z7462,(R (R Z491 u78 78) u106 106)⟩,⟨Z1231,Z5028,Z1231,Z1231⟩,⟨(R u121 Z2123 121),(R (R Z5663 u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z6824,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,(R (R Z4436 u32 32) u96 96),(R Z7649 u111 111),Z712⟩,⟨(R Z1470 u13 13),(R (R Z5238 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2365,Z5810,Z2365,Z2365⟩,⟨Z3211,(R (R Z6958 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3575,(R Z7134 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z7796 u64 64) u128 128),Z970⟩,⟨Z1790,(R (R Z5447 u91 91) u102 102),Z1790,Z1790⟩,⟨Z2672,Z6374,Z2672,Z2672⟩⟩,⟨⟨Z327,Z3763,Z7261,Z327⟩,⟨Z1127,(R (R Z4939 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1995,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1995,Z1995⟩,⟨(R u53 Z2819 53),Z6727,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4072 u32 32) u96 96),Z7491,(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R Z5091 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5698 u102 102),Z2198,Z2198⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6851,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4465 u32 32) u96 96),Z7674,(R u77 Z743 77)⟩,⟨Z1507,Z5267,Z1507,Z1507⟩,⟨(R Z2423 u45 45),Z5958,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3339,Z7004,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,(R Z7160 u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4839 u78 78) u102 102) u106 106),Z7821,(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R Z5474 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2710 124),Z6458,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,Z7398,(R u4 Z353 4)⟩,⟨Z1161,Z4975,Z1161,Z1161⟩,⟨(R Z2028 u111 111),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2878,Z6752,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R (R Z7556 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1325,(R Z5129 u102 102),Z1325,Z1325⟩,⟨(R Z2238 u111 111),Z5736,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),(R (R Z6880 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z806 u78 78),Z4602,(R Z7702 u111 111),(R Z806 u78 78)⟩,⟨(R Z1551 u78 78),Z5306,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2478 u64 64),Z6034,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3390,(R (R Z7033 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z7075,(R u65 Z20 65)⟩,⟨Z888,(R Z4744 u78 78),(R Z7751 u111 111),Z888⟩,⟨(R Z1603 u96 96),Z5366,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2581,Z6174,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3690,Z7205,(R u65 Z213 65)⟩,⟨Z1076,(R Z4871 u78 78),Z1076,Z1076⟩,⟨Z1871,(R (R Z5516 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6594,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,Z7449,(R u65 Z427 65)⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨Z2076,(R (R Z5642 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u57 Z2917 57),Z6800,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z667,(R Z4374 u102 102),(R (R Z7604 u64 64) u128 128),Z667⟩,⟨Z1396,(R Z5213 u91 91),Z1396,Z1396⟩,⟨(R Z2290 u106 106),(R Z5779 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3180 u64 64),(R Z6914 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,Z7109,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R (R Z4786 u32 32) u78 78) u96 96),Z7776,Z935⟩,⟨Z1736,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1736,Z1736⟩,⟨Z2645,Z6318,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3729,Z7244,Z281⟩,⟨Z1113,Z4920,Z1113,Z1113⟩,⟨Z1942,Z5552,Z1942,Z1942⟩,⟨(R u117 Z2783 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z506,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7468,Z506⟩,⟨Z1235,Z5047,Z1235,Z1235⟩,⟨Z2147,(R (R Z5671 u102 102) u106 106),Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z6832,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z722,(R (R Z4444 u32 32) u96 96),Z7654,Z722⟩,⟨Z1474,(R (R Z5245 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u109 Z2377 109),Z5839,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3235 u64 64),Z6976,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3582,Z7140,(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R Z4825 u78 78),(R (R Z7802 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1799,(R (R Z5454 u91 91) u106 106),Z1799,Z1799⟩,⟨(R Z2691 u60 60),Z6402,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z332,Z3780,(R Z7269 u111 111),Z332⟩,⟨Z1132,Z4951,Z1132,Z1132⟩,⟨Z2002,(R (R (R Z5594 u32 32) u96 96) u102 102),Z2002,Z2002⟩,⟨(R u117 Z2833 117),Z6734,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,Z7507,(R u4 Z551 4)⟩,⟨Z1300,Z5114,Z1300,Z1300⟩,⟨Z2210,(R Z5708 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2981 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z759,(R Z4488 u102 102),(R Z7682 u111 111),Z759⟩,⟨Z1517,(R Z5275 u106 106),Z1517,Z1517⟩,⟨Z2456,Z5978,Z2456,Z2456⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,(R Z7167 u111 111),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4845 u78 78) u102 102),(R Z7827 u111 111),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z5479 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6474,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3827,(R Z7408 u111 111),(R u68 Z367 68)⟩,⟨Z1165,(R (R Z4982 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2033,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6760,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4264 u32 32) u96 96),Z7567,(R u68 Z589 68)⟩,⟨Z1330,(R Z5138 u106 106),Z1330,Z1330⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨(R u124 Z3088 124),Z6886,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4652,(R (R Z7726 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨Z1565,(R Z5320 u91 91),Z1565,Z1565⟩,⟨Z2498,Z6074,Z2498,Z2498⟩,⟨Z3417,Z7040,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7079 u111 111),(R u65 Z24 65)⟩,⟨Z897,(R Z4749 u78 78),(R (R Z7758 u64 64) u128 128),Z897⟩,⟨(R u65 Z1689 65),(R Z5381 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6194,Z2599,Z2599⟩⟩,⟨⟨Z228,Z3707,Z7217,Z228⟩,⟨Z1090,(R Z4885 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1909 117),(R Z5521 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z3879,Z7454,Z440⟩,⟨Z1211,Z5011,Z1211,Z1211⟩,⟨(R Z2080 u102 102),(R (R Z5648 u32 32) u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2922 57),Z6807,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z671,(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7622 u64 64) u128 128),Z671⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5220 u91 91),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5796,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3184 u64 64),Z6934,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7121,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z7784 u111 111),Z947⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2659,Z6334,Z2659,Z2659⟩⟩,⟨⟨Z303,Z3754,Z7250,Z303⟩,⟨Z1117,(R Z4925 u102 102),Z1117,Z1117⟩,⟨Z1948,Z5566,Z1948,Z1948⟩,⟨(R Z2805 u102 102),(R (R Z6710 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z517,(R (R Z4009 u78 78) u106 106),Z7477,Z517⟩,⟨(R u57 Z1253 57),(R Z5058 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2156,(R Z5678 u102 102),Z2156,Z2156⟩,⟨Z2946,Z6840,Z2946,Z2946⟩⟩,⟨⟨(R Z728 u13 13),(R (R Z4448 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),(R Z728 u13 13)⟩,⟨(R u77 Z1481 77),(R Z5251 u102 102),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2408,Z5848,Z2408,Z2408⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6986,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3589,(R (R Z7144 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z7809 u111 111),(R u4 Z987 4)⟩,⟨Z1808,(R Z5460 u91 91),Z1808,Z1808⟩,⟨(R u124 Z2697 124),Z6418,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R Z7280 u111 111),(R u4 Z339 4)⟩,⟨Z1143,(R Z4957 u91 91),Z1143,Z1143⟩,⟨Z2009,(R (R Z5599 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4196 u91 91),Z7522,(R u4 Z560 4)⟩,⟨Z1311,(R (R Z5118 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2219,Z5718,Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z6865,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z773,Z4552,Z7688,Z773⟩,⟨Z1531,Z5283,Z1531,Z1531⟩,⟨Z2463,Z5994,Z2463,Z2463⟩,⟨Z3373,Z7018,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7188,(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z4850 u78 78),(R Z7834 u111 111),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R Z5490 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3833,(R (R Z7422 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1173,(R (R Z4987 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2046,(R (R Z5620 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2897,Z6780,Z2897,Z2897⟩⟩,⟨⟨(R u77 Z637 77),Z4286,Z7578,(R u77 Z637 77)⟩,⟨Z1337,(R Z5150 u106 106),Z1337,Z1337⟩,⟨Z2249,Z5752,Z2249,Z2249⟩,⟨(R u124 Z3098 124),Z6892,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4660,Z7736,(R u65 Z843 65)⟩,⟨Z1569,(R (R Z5341 u32 32) u96 96),Z1569,Z1569⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6090 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3424,Z7044,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38159 ok38159)
