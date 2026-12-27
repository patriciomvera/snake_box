import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30482 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 11342766243) (lf 1008919572671741980) (lf 11342766243) (lf 11342766243)) (node (lf 1712329) (lf 8855446079352376918102) (lf 1712329) (lf 1712329)) (node (lf 1941731) (lf 1153018272367902752) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 123151744991237) (lf 1812045835) (lf 1812045835)) (node (lf 34637770743823) (lf 1080959575597416494) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 140752723296278) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 7969876246530466807864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 112159246417996) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7600977394952135344186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 124808529166416) (lf 53332287348809) (lf 53332287348809)) (lf 141304224719037)) (node (node (lf 33537319477275) (lf 1035953267547095140) (lf 33537319477275) (lf 33537319477275)) (node (lf 2089151) (lf 9298194953222417596492) (lf 2089151) (lf 2089151)) (node (lf 53332287299617) (lf 6936669407425293664276) (lf 53332287299617) (lf 53332287299617)) (lf 3326231))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1035945568885194780) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 9298194960918998990938) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 7969930276531855818784) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 810743599364210734) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 9371954891426951331886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 1130517866417356832) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 7969876249829001691198) (lf 2056437) (lf 2056437))) (node (node (lf 1253527) (lf 1008919575289135182) (lf 1253527) (lf 1253527)) (node (lf 3825639449) (lf 1080966172667183162) (lf 3825639449) (lf 3825639449)) (node (lf 137453652033690) (lf 7010429357724455305228) (lf 137453652033690) (lf 137453652033690)) (lf 1153061709118554302)) (node (node (lf 4093878293) (lf 810743593928343580) (lf 4093878293) (lf 4093878293)) (node (lf 5570601027) (lf 8265123242996786741326) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 7010555462912068419604) (lf 1892579) (lf 1892579)) (lf 3408175))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 1400971) (lf 1135032458745249820) (lf 1400971) (lf 1400971)) (node (lf 936861435992506508) (lf 9298240002412830916708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523751535) (lf 855774095462613028) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 918833288956182580) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8855355988668131672116) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022420481317765168) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 10268893333) (lf 138547391594580) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 9298194943326812946490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510256157) (lf 1153018271025725452) (lf 6510256157) (lf 6510256157)) (lf 3293443)) (node (node (lf 104463940632718) (lf 98961684070428) (lf 104463940632718) (lf 104463940632718)) (node (lf 1630279) (lf 1035945568885194836) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7674737328758622568468) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473729))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 15906349233) (lf 8264979110216524578862) (lf 15906349233) (lf 15906349233)) (node (lf 114912858300559) (lf 140754333843470) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 855780692532379696) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 102263641767994) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 8265105214304626065460) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470535) (lf 1022424880303865918) (lf 52232641470535) (lf 52232641470535)) (lf 2105561)) (node (node (lf 50031738724379) (lf 1008926169741606919) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021045) (lf 8043744298613848326220) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 1153012773601722382) (lf 52232909938767) (lf 52232909938767)) (lf 3293453)) (node (node (lf 55528894275619) (lf 1080966172666970140) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1080989262411497556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876169) (lf 1153024869035114522) (lf 1876169) (lf 1876169)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 1144027563506122780) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 9371972927815693402198) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 828750298675085344) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 125353251864604) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 8265105211006091182126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 1022424877887946778) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419117745) (lf 855787289602146364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 83418980840614172431630340) (lf 1008918475643289676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 8412634134196832010298) (lf 12416508055) (lf 12416508055)) (node (lf 12691792317210304249880) (lf 124809066037336) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1153060609606975676)) (node (node (lf 1946378261) (lf 1135032459483644004) (lf 1946378261) (lf 1946378261)) (node (lf 4228325425) (lf 963883575726997582) (lf 4228325425) (lf 4228325425)) (node (lf 141302345441441) (lf 6493974571253223391252) (lf 141302345441441) (lf 141302345441441)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 1008926169741606940) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 9372081016405773746266) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1153040262600785952) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 95666437783598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 9371981913024715604014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966728) (lf 140752723378208) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056419) (lf 140750239809598) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 1135020364721520718) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 8265105217603160948794) (lf 1515673) (lf 1515673)) (node (lf 6510305365) (lf 6936669403027247153164) (lf 6510305365) (lf 6510305365)) (lf 17249067261)) (node (node (lf 12819112091) (lf 95663149137948) (lf 12819112091) (lf 12819112091)) (node (lf 13624729795) (lf 8486511193479468286030) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 1153018271562596372) (lf 59930162274341) (lf 59930162274341)) (lf 3277113))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1144040757645852700) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027648652) (lf 9372081023002843512934) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 1153018272770555942) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 981883683739484212) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8265069185507607035956) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 1022435874480783408) (lf 5704933445) (lf 5704933445)) (lf 2007221)) (node (node (lf 10805780629) (lf 981902375437156438) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 7896134317226884448332) (lf 1548349) (lf 1548349)) (node (lf 8389304397) (lf 7231979437793722482700) (lf 8389304397) (lf 8389304397)) (lf 3514795)) (node (node (lf 15100813465) (lf 1035926877187244060) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 1008926169741606996) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 7305757412386998288406) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))) (node (node (node (lf 1253509) (lf 98964972404764) (lf 1253509) (lf 1253509)) (node (lf 15906152589) (lf 8043699246124900122670) (lf 15906152589) (lf 15906152589)) (node (lf 113813078204559) (lf 1022418280415428628) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1153029268558086192) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1008908580038639674) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 8855419039062914973748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1022425980218163268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753864687800)) (node (node (lf 10404369013426366930962) (lf 1135026961791287386) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564735) (lf 9298122895628379537484) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 855762000834707470) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260687)) (node (node (lf 11342749859) (lf 112155823800348) (lf 11342749859) (lf 11342749859)) (node (lf 5973286983) (lf 1144040757645852756) (lf 5973286983) (lf 5973286983)) (node (lf 1080990369708572840) (lf 140747823890458) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 125351037141020) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 8412724223781565628506) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 7969840204539308245024) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 131950321729564) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 8265123225404600696878) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 1022407286104293408) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 891816086621175868) (lf 958547) (lf 958547))) (node (node (lf 98966046916740) (lf 1144026464464650316) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819161239) (lf 8265069188806141919290) (lf 12819161239) (lf 12819161239)) (node (lf 14564384921) (lf 17181925470) (lf 14564384921) (lf 14564384921)) (lf 69826975096895)) (node (node (lf 18143888187405) (lf 1135033558995271782) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094107681) (lf 1135020364117213262) (lf 4094107681) (lf 4094107681)) (node (lf 140752589619360) (lf 7231844334202947633172) (lf 140752589619360) (lf 140752589619360)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 1515689) (lf 1135026961187029020) (lf 1515689) (lf 1515689)) (node (lf 5167947789) (lf 8855473106447699329120) (lf 5167947789) (lf 5167947789)) (node (lf 16980484325) (lf 1153018272636338212) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 1026916381478387758) (lf 11745222795) (lf 11745222795)) (node (lf 7583703057) (lf 837768492375031860) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906933904) (lf 1022424878559035428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859763) (lf 1153035867104346182) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 117656670355540) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 9298140900131284402234) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107603021) (lf 6936696424625011425292) (lf 6107603021) (lf 6107603021)) (lf 17249067233)) (node (node (lf 10403111055) (lf 1026916379263352860) (lf 10403111055) (lf 10403111055)) (node (lf 55531042021443) (lf 9298185947122674466894) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 7010609506107596963860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 6862999539014284247086) (lf 11879669901) (lf 11879669901)) (node (lf 44535523106831) (lf 1022405085738827788) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1153029267886997542) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 1080962875541815348) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 981883680853753908) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 1022424879901212728) (lf 48933972254741) (lf 48933972254741)) (lf 8523800679)) (node (node (lf 14563942553) (lf 1026938371845161046) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 963882476215369804) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366270349736509468) (lf 7674737324360576057356) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3211529)) (node (node (lf 2617548835) (lf 918836583665713180) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1135026961187029076) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504023721) (lf 6493974574551758274586) (lf 15504023721) (lf 15504023721)) (lf 3211591))) (node (node (node (lf 1384593) (lf 112159246352412) (lf 1384593) (lf 1384593)) (node (lf 1062946280492531852) (lf 8043708253324154880046) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8781587041621250719886) (lf 1022435872601735188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657386792661942320) (lf 1153040263674527792) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403094675) (lf 1035930177802911802) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8486511179185817124916) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 140752723673156) (lf 118211661586583) (lf 118211661586583)) (lf 1007707)) (node (node (lf 12550627467) (lf 1026943869269082208) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 9298140910026889052236) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 1153029266276384782) (lf 6510338129) (lf 6510338129)) (lf 3277077)) (node (node (lf 12148088997) (lf 1026932871938015260) (lf 12148088997) (lf 12148088997)) (node (lf 13490512069) (lf 8265123247394833252438) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 7231862355198526914592) (lf 892971) (lf 892971)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 139646433132572) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 9371954915616207143002) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 7969849211738563002400) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 138546786828295) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 8412724199592309817390) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573265) (lf 1022421579755667488) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 972880879913992252) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 963883579015348302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465954029718) (lf 981886979388637242) (lf 104465954029718) (lf 104465954029718)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (lf 14093884496544365527102)) (node (node (lf 2214830093) (lf 1144046255673950320) (lf 2214830093) (lf 2214830093)) (node (lf 1441185969646010416) (lf 8412679181188222074958) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859683) (lf 7231862348601457147924) (lf 1859683) (lf 1859683)) (lf 3309861))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 1080987063388209180) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 9372026976508780085344) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 1153024869706203172) (lf 2072813) (lf 2072813))) (node (node (lf 1187857) (lf 1135002772669693998) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 7600977391653600460852) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 140754334023716) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 140751447769168) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 123154362794068) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 8855446063959214129210) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107537437) (lf 7010501415318493364236) (lf 6107537437) (lf 6107537437)) (lf 141304224686305)) (node (node (lf 87971266216078) (lf 1144009971319816220) (lf 87971266216078) (lf 87971266216078)) (node (lf 918844288368394372) (lf 9298239990318203011150) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 7674701299961603538964) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 12685025445) (lf 9371756733043346669614) (lf 12685025445) (lf 12685025445)) (node (lf 100949364644900102929465414) (lf 140754333827084) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 1153022671488221232) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 1144013270459334708) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1080962874132299828) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1022424880169648188) (lf 52232775721031) (lf 52232775721031)) (lf 17248985273)) (node (node (lf 32437539397651) (lf 1144031962022789206) (lf 32437539397651) (lf 32437539397651)) (node (lf 8389107765) (lf 1035940071327039564) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701915) (lf 1153003977508569102) (lf 69825498701915) (lf 69825498701915)) (lf 3178765)) (node (node (lf 12013838499) (lf 981886979388424220) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1080987063388209236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892521) (lf 720660609083113498) (lf 1892521) (lf 1892521)) (lf 3457359))) (node (node (node (lf 1646761) (lf 117653515763717) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1022425977131155478) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 1153024871048380472) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9298185932829023305780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118761685827734) (lf 124807858077766) (lf 118761685827734) (lf 118761685827734)) (lf 2056411)) (node (node (lf 120409073868939) (lf 1135030260326170720) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 9371954907919625748556) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 140747018584078) (lf 53332689952801) (lf 53332689952801)) (lf 3211543)) (node (node (lf 1368103) (lf 1144026463994478620) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9298140915524447191126) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 6789194540624220913696) (lf 811051) (lf 811051)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 1035941170838618140) (lf 11745435815) (lf 11745435815)) (node (lf 1777865) (lf 9298167937122211463254) (lf 1777865) (lf 1777865)) (node (lf 2056429) (lf 6936804522011184791584) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 123154228576284) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 1135002771931168814) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 140754333909014) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952529) (lf 1153029269094957112) (lf 17248952529) (lf 17248952529))) (node (node (lf 46732801187861) (lf 963882479369502796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 918836584202731578) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348761) (lf 138002668699728) (lf 53332287348761) (lf 53332287348761)) (lf 141304224653501)) (node (node (lf 2214830107) (lf 1035953267681312868) (lf 2214830107) (lf 2214830107)) (node (lf 4228358201) (lf 9298239989218691383372) (lf 4228358201) (lf 4228358201)) (node (lf 12986944728738332016672) (lf 693635712783958036) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162395))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1080981565829988380) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9371981937213971415130) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 936836689732173856) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 9371972905825460846638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1022435873407041568) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 891817186132803646) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1026933973798649934) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423310975000) (lf 1135009369000935482) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 137453651968154) (lf 666609716973174796) (lf 137453651968154) (lf 137453651968154)) (lf 140754603163838)) (node (node (lf 4093878285) (lf 837765192095219740) (lf 4093878285) (lf 4093878285)) (node (lf 13356277955) (lf 8855419053356566134862) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 7231916391796985692180) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 1144039658134208540) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 9372081021903331885156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 1153025969217847332) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 98961684070405) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 9298077846437966217268) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (lf 7852433461)) (node (node (lf 10805780631) (lf 138547525812308) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 9298239979323086733370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402701) (lf 7010609501709550452748) (lf 8389402701) (lf 8389402701)) (lf 3416479)) (node (node (lf 1318945) (lf 963869282075574300) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 1080981565829988436) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 1153030366190682132) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 1384583) (lf 138547391594503) (lf 1384583) (lf 1384583)) (node (lf 15906250893) (lf 9297996778346138517550) (lf 15906250893) (lf 15906250893)) (node (lf 131405666967751) (lf 1022405086275698708) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 1153025970023153712) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 963872583899070522) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 9298122882434240004148) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1130517868430622782) (lf 52232641372183) (lf 52232641372183)) (lf 2105529)) (node (node (lf 50031738707987) (lf 1026940570734198874) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 8265105227498765598796) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 1153018271159943182) (lf 69825364451415) (lf 69825364451415)) (lf 3162383)) (node (node (lf 55528894308389) (lf 1135009369000722460) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1144039658134208596) (lf 1646665) (lf 1646665)) (node (lf 1876137) (lf 855768597904474138) (lf 1876137) (lf 1876137)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 117653516222492) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 9298194958719975735382) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1153022670414479392) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 125353386082332) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 8486466139891008454702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298454544) (lf 1130517866014703642) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107209818288) (lf 1153025970828460092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 810731505810817156) (lf 1026932874152804428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259559) (lf 8486421110491804434490) (lf 12819259559) (lf 12819259559)) (node (lf 123709622509769) (lf 138003205570648) (lf 123709622509769) (lf 123709622509769)) (lf 1153060609606910140)) (node (node (lf 33537051025421) (lf 1144039658604183652) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228325409) (lf 981897974504915022) (lf 4228325409) (lf 4228325409)) (node (lf 141302345375905) (lf 6789122476433113088020) (lf 141302345375905) (lf 141302345375905)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 1384613) (lf 1026940568519524380) (lf 1384613) (lf 1384613)) (node (lf 5436448837) (lf 8486529217773582450784) (lf 5436448837) (lf 5436448837)) (node (lf 16980517101) (lf 140748226543648) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956875) (lf 963865986695086126) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9298239972726016966702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8265082710607389065360) (lf 140754333990944) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 7674737355146901635140) (lf 2056403) (lf 2056403))) (node (node (lf 1761431) (lf 1135020364855738446) (lf 1761431) (lf 1761431)) (node (lf 12416622761) (lf 9298122885732774887482) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 6051252709085342334988) (lf 6510305357) (lf 6510305357)) (lf 141304359002353)) (node (node (lf 10805764239) (lf 963865983540641820) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 8855446074954330406990) (lf 14161600707) (lf 14161600707)) (node (lf 64328208785445) (lf 7010591491709087449108) (lf 64328208785445) (lf 64328208785445)) (lf 3309881))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1135039055815114780) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1153022670817132582) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 1008905281503756340) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 8855364995867386429492) (lf 12148170915) (lf 12148170915)) (node (lf 5973385285) (lf 140752723509296) (lf 5973385285) (lf 5973385285)) (lf 16980549861)) (node (node (lf 12416393365) (lf 981902375571374166) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 8265069198701746569292) (lf 4094124085) (lf 4094124085)) (node (lf 5704884253) (lf 855760901323079692) (lf 5704884253) (lf 5704884253)) (lf 3547567)) (node (node (lf 15100813457) (lf 1080962874132037660) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 1026940568519524436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 7969840199041750106134) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260741))) (node (node (node (lf 1384581) (lf 98965106622492) (lf 1384581) (lf 1384581)) (node (lf 15906349197) (lf 8265060175009817395246) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 1022420479438716948) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171728) (lf 1153030368069730352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 1008908577555300359) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 9298140896832749518900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1022431477776384068) (lf 119311441748167) (lf 119311441748167)) (lf 2056315)) (node (node (lf 10404369013426366930954) (lf 1135026961925505114) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 9371909871923351961676) (lf 4228341807) (lf 4228341807)) (node (lf 12913288357932669026382) (lf 7305793436785970806798) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3326223)) (node (node (lf 12148056227) (lf 963882476215304220) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 1135039055815114836) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 6789140497428692369440) (lf 909421) (lf 909421)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 126450682986524) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 8486511200076538052698) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 846764697184600096) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 131950455947292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 8855419035764380090414) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858316945) (lf 1022413883174158368) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 1153030368875036732) (lf 958515) (lf 958515))) (node (node (lf 98966248267908) (lf 113258623828046) (lf 98966248267908) (lf 98966248267908)) (node (lf 104465954128038) (lf 9298086856935755857978) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101272265) (lf 7231763265011608305676) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118)) (node (node (lf 33537319477269) (lf 1144040758115811430) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094042145) (lf 1144027563506171982) (lf 4094042145) (lf 4094042145)) (node (lf 140752589553824) (lf 720657310548230164) (lf 140752589553824) (lf 140752589553824)) (lf 3326241))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1144034160575987740) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9298194964217533874272) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 7010591500505180471332) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892706443) (lf 1035923580733145134) (lf 13892706443) (lf 13892706443)) (node (lf 11879702697) (lf 8264979113515059462196) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 936838889090973732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1728691) (lf 140750776680518) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 117656804573268) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 9371927876426256826426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353557) (lf 7010483400919983849484) (lf 8389353557) (lf 8389353557)) (lf 141304358904033)) (node (node (lf 12819062935) (lf 1035923578652311580) (lf 12819062935) (lf 12819062935)) (node (lf 55531042086981) (lf 9371972923417646891086) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 7231970434992514236436) (lf 16443547845) (lf 16443547845)) (lf 3473723))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 810743596075876398) (lf 12684976293) (lf 12684976293)) (node (lf 52232238784527) (lf 1022421578413490188) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194343) (lf 7010591507102250238000) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 1008905279020630068) (lf 1466515) (lf 1466515)) (node (lf 5704818709) (lf 1022435875017654328) (lf 5704818709) (lf 5704818709)) (lf 8523800663)) (node (node (lf 14564139161) (lf 1035945571099918422) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 981896874993287244) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438240419868) (lf 936825694615896076) (lf 12839492374438240419868) (lf 12839492374438240419868)) (lf 3227913)) (node (node (lf 2885984291) (lf 927843783054671900) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1144034160575987796) (lf 127007486173379) (lf 127007486173379)) (node (lf 1974503) (lf 6789122479731647971354) (lf 1974503) (lf 1974503)) (lf 3260743))) (node (node (node (lf 1646737) (lf 113258757996572) (lf 1646737) (lf 1646737)) (node (lf 1062952877965000844) (lf 8265069182209072152622) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071971074416656526) (lf 140752723279892) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1657386792527724592) (lf 140749300285488) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013707411) (lf 1080966174076698682) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 8855446060660679245876) (lf 134702591025301) (lf 134702591025301)) (node (lf 118761685926086) (lf 140754334285892) (lf 118761685926086) (lf 118761685926086)) (lf 1007675)) (node (node (lf 14698111115) (lf 1026943869403299936) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 1153030365788028942) (lf 6510338081) (lf 6510338081)) (lf 3293461)) (node (node (lf 15369314469) (lf 1035940071326973980) (lf 15369314469) (lf 15369314469)) (node (lf 14027399367) (lf 8412697199984778100822) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 738678306127511584) (lf 909411) (lf 909411)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 981902372551442460) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 8855464095949909688410) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 855771896439357472) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797112474236461060) (lf 138547525812252) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131404458746023) (lf 8486511175887282241582) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595473) (lf 1022424878290599968) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 1153040264479834172) (lf 811059) (lf 811059))) (node (node (lf 1252047977019793414) (lf 981897977390645326) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 104465551376534) (lf 1008908577555513402) (lf 104465551376534) (lf 104465551376534)) (node (lf 6376087579) (lf 6493920523659648335884) (lf 6376087579) (lf 6376087579)) (lf 115457101795695841518534718)) (node (node (lf 4093911069) (lf 1144046255808168048) (lf 4093911069) (lf 4093911069)) (node (lf 1441185969646010400) (lf 8855401038958056620110) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 827491) (lf 7969732111551181389844) (lf 827491) (lf 827491)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 1433771) (lf 1135030259721961500) (lf 1433771) (lf 1433771)) (node (lf 130306155323533) (lf 9372081019704308629600) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 7231979450987862016036) (lf 1941709) (lf 1941709))) (node (node (lf 1140973581) (lf 1144009971790233646) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 918833285667848244) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 1022424878693253158) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 140751984640088) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 125353251864660) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 9298167921729048674362) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353501) (lf 1153011673955860492) (lf 8389353501) (lf 8389353501)) (lf 17248952545)) (node (node (lf 104464343318678) (lf 837768490630152220) (lf 104464343318678) (lf 104464343318678)) (node (lf 8412634141899923931268) (lf 9372081009808703979598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 855765299369590804) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375425))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879620749) (lf 7600896323561772761134) (lf 11879620749) (lf 11879620749)) (node (lf 100949364644900102929465358) (lf 1022424877082640398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 846773493277622320) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 1135006070466052148) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317923927) (lf 140750105632828) (lf 65427317923927) (lf 65427317923927)) (lf 2007257)) (node (node (lf 50029725442067) (lf 1144031962157006934) (lf 50029725442067) (lf 50029725442067)) (node (lf 8389107741) (lf 1080976068271833164) (lf 8389107741) (lf 8389107741)) (node (lf 53332690001999) (lf 7231844330904412749838) (lf 53332690001999) (lf 53332690001999)) (lf 3195149)) (node (node (lf 11476983971) (lf 1008908577555300380) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1135030259721961556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974501) (lf 1153009475872096282) (lf 1974501) (lf 1974501)) (lf 3490127))) (node (node (node (lf 7379454317793767374980) (lf 117656670355484) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 963865983540953134) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1130517865746268182) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363537) (lf 7231979461982978293816) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 1144016568994218042) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 9298194940028278063156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211594469526) (lf 140752723689542) (lf 118211594469526) (lf 118211594469526)) (lf 2056379)) (node (node (lf 981886983751221386) (lf 1135030260460388448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 8486529206778466173004) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 5903651739295679725588) (lf 6510288977) (lf 6510288977)) (lf 3227927)) (node (node (lf 56628003282983) (lf 113255335444508) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 6936768493214165762080) (lf 614443) (lf 614443)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3342685) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 1080977167783411740) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 7010591498306157215776) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 123151744991239) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1144009971320127534) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 1022405086678351898) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952497) (lf 140749837156408) (lf 17248952497) (lf 17248952497))) (node (node (lf 83417800140907063963435012) (lf 981896877879017548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416606359) (lf 8043699252721969889338) (lf 12416606359) (lf 12416606359)) (node (lf 103971162662587912732344344) (lf 140752723771472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609606975724)) (node (node (lf 15944730714125) (lf 1080989263820882020) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228358193) (lf 9372026965513663807564) (lf 4228358193) (lf 4228358193)) (node (lf 141302345441489) (lf 1153006176934510612) (lf 141302345441489) (lf 141302345441489)) (lf 3195163))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 1384615) (lf 1135024762163740700) (lf 1384615) (lf 1384615)) (node (lf 44535388921925) (lf 9298239996915272777818) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 1153035864554209312) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 918829990421299246) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 8855473078959908634670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 124805307940896) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 936853182406590526) (lf 2007251) (lf 2007251))) (node (node (lf 1237139) (lf 1035941173053407310) (lf 1237139) (lf 1237139)) (node (lf 1515701) (lf 1144016568389894202) (lf 1515701) (lf 1515701)) (node (lf 1126020317460381850) (lf 1153002877862707212) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1153061709118554302)) (node (node (lf 10805797015) (lf 918829986595848220) (lf 10805797015) (lf 10805797015)) (node (lf 13624713411) (lf 9298140911126400680014) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 7674638249566820237332) (lf 1859747) (lf 1859747)) (lf 3375413))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1080990361923141660) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 9298240003512342544486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 1153029267752779812) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 98964972666932) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 9371864822732938641460) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (lf 2072821)) (node (node (lf 12416393367) (lf 139646903238740) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 9372080998813587701818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510190621) (lf 7674692288364302270476) (lf 6510190621) (lf 6510190621)) (lf 3449251)) (node (node (lf 6509830173) (lf 981883680853491740) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 1135024762163740756) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 140747421237268) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 1646727) (lf 95666437472284) (lf 1646727) (lf 1646727)) (node (lf 12684927117) (lf 918829987132964910) (lf 12684927117) (lf 12684927117)) (node (lf 114912858267791) (lf 1022407285298987028) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 7305793455477668479024) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 981886982274367546) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 9371909858729212428340) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 140752723623998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248755897)) (node (node (lf 50031738707979) (lf 1026940570868416602) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 8486466156383682871372) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 1153022669206519822) (lf 69825364451407) (lf 69825364451407)) (lf 3211535)) (node (node (lf 10773132748219717271556) (lf 1144016568389681180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1080990361923141716) (lf 4899528773) (lf 4899528773)) (node (lf 1974473) (lf 1153025968546758682) (lf 1974473) (lf 1974473)) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 119852807913500) (lf 15503581351) (lf 15503581351)) (node (lf 5302214667) (lf 9298239994716249522262) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 7010609512704666730528) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 126452763508764) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 8855401021365870575662) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 140752723329050) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 1153029269363392572) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 1080976069681348684) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819259543) (lf 9298077849736501100602) (lf 12819259543) (lf 12819259543)) (node (lf 15101272279) (lf 140752723837016) (lf 15101272279) (lf 15101272279)) (lf 1139548161054703804)) (node (node (lf 1946378253) (lf 1144039658738401380) (lf 1946378253) (lf 1946378253)) (node (lf 4228259873) (lf 1008919572671791182) (lf 4228259873) (lf 4228259873)) (node (lf 140752589619408) (lf 6936696429023057936404) (lf 140752589619408) (lf 140752589619408)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1035947767908483100) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 9298185957018279116896) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 7010510435711887654948) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745239183) (lf 963865986829303854) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 9372026949020989390894) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 1022418281489170468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056371) (lf 891820484667686980) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 1144027563976278094) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 9371909862027747311674) (lf 12416622745) (lf 12416622745)) (node (lf 8389402715) (lf 6493974566855176880140) (lf 8389402715) (lf 8389402715)) (lf 141304359002337)) (node (node (lf 12819112087) (lf 981880382318559260) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 9298167932724164952142) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 7231952420594004721684) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11879669925) (lf 1144046255204073500) (lf 11879669925) (lf 11879669925)) (node (lf 44535523139599) (lf 1022398488668962828) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 1153024869840420902) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 9298086853637220974644) (lf 12148170899) (lf 12148170899)) (node (lf 7852466261) (lf 140754334122032) (lf 7852466261) (lf 7852466261)) (lf 16980549813)) (node (node (lf 14563877013) (lf 1008923973201428566) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 9298086866831360507980) (lf 4094124061) (lf 4094124061)) (node (lf 8389304349) (lf 1153025967607234572) (lf 8389304349) (lf 8389304349)) (lf 3383707)) (node (node (lf 123156108083344) (lf 1135006070465789980) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211393167559) (lf 1035947767908483156) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175128805) (lf 846759199626461206) (lf 16175128805) (lf 16175128805)) (lf 3342661))) (node (node (node (lf 1646725) (lf 102263507337244) (lf 1646725) (lf 1646725)) (node (lf 846773498378748044) (lf 9298077843139431333934) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074416656582) (lf 1022421578950361108) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1657386792662171696) (lf 1153035865627951152) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5570256915) (lf 1026922978548154426) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447589) (lf 9371927873127721943092) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1022435875822960708) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 12550627475) (lf 1144034161046044762) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 8265123241897275113548) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 7674728318260832927758) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 15369281699) (lf 981896874993221660) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 1144046255204073556) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 6936714450018637217824) (lf 893027) (lf 893027)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 131948912214044) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 8855446081551400173658) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 1153024869437767712) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 138546786828293) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 9298140893534214635566) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085573321) (lf 1022418281220735008) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 936852082894962748) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 113258758045774) (lf 1237015) (lf 1237015)) (node (lf 104465954128022) (lf 9371873833230728282170) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101272217) (lf 7674485122781442850828) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902529086)) (node (node (lf 2214830101) (lf 1144040758250029158) (lf 2214830101) (lf 2214830101)) (node (lf 3825606689) (lf 8043744299713359953998) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214162190496) (lf 1153009475469443092) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195173))) (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 1026943867054456860) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9371981940512506298464) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 7231952429390097743908) (lf 1941733) (lf 1941733))) (node (node (lf 13892968591) (lf 1080959577006932014) (lf 13892968591) (lf 13892968591)) (node (lf 11879702673) (lf 8412553066105004310580) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 936838890701586468) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 972891875030270032) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 2214797333) (lf 119855693643860) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 8412724206189379584058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107602973) (lf 720652912501719052) (lf 6107602973) (lf 6107602973)) (lf 17249050865)) (node (node (lf 12819062927) (lf 1080959575597105180) (lf 12819062927) (lf 12819062927)) (node (lf 97926090784102505085681668) (lf 9298194954321929224270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1153024868632461332) (lf 15369543845) (lf 15369543845)) (lf 3506491))) (node (node (node (lf 598033) (lf 3359103) (lf 598033) (lf 598033)) (node (lf 11476967565) (lf 8264952088618760306734) (lf 11476967565) (lf 11476967565)) (node (lf 52232104534031) (lf 1022424876948422668) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734831) (lf 7674674293757002055728) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 1135006071204577332) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 1026919677798547508) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 140752723574840) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 7969822190145161576596) (lf 1135024762768031830) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 1008918473160163404) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 7231790287708884205582) (lf 53332690034775) (lf 53332690034775)) (lf 3260681)) (node (node (lf 11208532131) (lf 102260219002908) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1026943867054456916) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128745) (lf 6936696432321592819738) (lf 16175128745) (lf 16175128745)) (lf 3342663))) (node (node (node (lf 1384601) (lf 8926167068) (lf 1384601) (lf 1384601)) (node (lf 1062952877562298508) (lf 8855364992568851546158) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1071971074416623758) (lf 140754333892628) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17248952559) (lf 7010609525898806263864) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 118761685926038) (lf 1022431477910601798) (lf 118761685926038) (lf 118761685926038)) (lf 2072827)) (node (node (lf 14698373275) (lf 1035951068658057312) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 8412724216084984234060) (lf 1564859) (lf 1564859)) (node (lf 53332690018385) (lf 1153035863346249742) (lf 53332690018385) (lf 53332690018385)) (lf 3326229)) (node (node (lf 15369412773) (lf 1080976068271767580) (lf 15369412773) (lf 15369412773)) (node (lf 14564270279) (lf 8486484176279750525014) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1153011675298037792) (lf 909387) (lf 909387)) (lf 3293529)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1008923970718318620) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9298185953719744233562) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 1153025968949411872) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 139646903238684) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 8855446057362144362542) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 882793496149786656) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 140750105591868) (lf 679987) (lf 679987))) (node (node (lf 1252047976952643590) (lf 981897977524863054) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1515577) (lf 1026922976333430842) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 6789068428839538032652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304358887615)) (node (node (lf 33537050976269) (lf 1144052852743716988) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441185969645944864) (lf 9298122896727891165262) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 843875) (lf 1153011674492731412) (lf 843875) (lf 843875)) (lf 3227943))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 1400995) (lf 1144037459110920220) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 9298194966416557129828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7674701308757696561188) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 1144009971924451374) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 8043699249423435006004) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 140754334040102) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 5972959257) (lf 126452763508820) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 9371954898024021098554) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510256205) (lf 7231916387398939181068) (lf 6510256205) (lf 6510256205)) (lf 1157564759124345056)) (node (node (lf 104464343318670) (lf 918833285130780700) (lf 104464343318670) (lf 104464343318670)) (node (lf 1026930679425286276) (lf 981902372551442516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 1153025968144105492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408193))) (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 15906250917) (lf 837765193840148526) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929432590) (lf 1022431474152505358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1153024870511509552) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 927843786880041018) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1144013269855010868) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 140752723607612) (lf 52232775720983) (lf 52232775720983)) (lf 2007225)) (node (node (lf 32437539397643) (lf 1008926169741606917) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810909) (lf 1135019264605585484) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 7674584203072756809742) (lf 69825498701911) (lf 69825498701911)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 1026922976333217820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 1144037459110920276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112393) (lf 6493992588950267789338) (lf 16175112393) (lf 16175112393)) (lf 3178833))) (node (node (node (lf 1138699) (lf 117656804573212) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 981880382318870574) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 1022435872735952918) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 855785090578890808) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 927853682350473292) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 140754334302278) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 18143888236565) (lf 1144037459580928096) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 9298185946023162839116) (lf 1564847) (lf 1564847)) (node (lf 6510288929) (lf 6493947549655459119124) (lf 6510288929) (lf 6510288929)) (lf 3277079)) (node (node (lf 10846892702916925472774) (lf 963883575726948380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646789) (lf 8412724221582542372950) (lf 1646789) (lf 1646789)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))))) (node (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 1135020364117164060) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 9298185951520720978006) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 7231952427191074488352) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 123154362794012) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 8043744282121173909550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 1022413882771505178) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 7674701321951836094524) (lf 16174948529) (lf 16174948529))) (node (node (lf 83418980732527781374738436) (lf 981896878013235276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308695) (lf 8265060181606887161914) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438467608) (lf 140754334384208) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345131196)) (node (node (lf 33537051025429) (lf 1135032459349426276) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358177) (lf 9372081008709192351820) (lf 4228358177) (lf 4228358177)) (node (lf 123709622460577) (lf 6051252713483388846100) (lf 123709622460577) (lf 123709622460577)) (lf 3244315))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1144031961552699420) (lf 11879653541) (lf 11879653541)) (node (lf 5167996997) (lf 9372026973210245202010) (lf 5167996997) (lf 5167996997)) (node (lf 7315693645) (lf 972865486751203360) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 927837189676056622) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 9298194936729743179822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 137999447474208) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 972881979425620030) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1080977169192976462) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 8043744288718243676218) (lf 1515689) (lf 1515689)) (node (lf 1126020317460381850) (lf 5903651734897633214476) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 140204511707326)) (node (node (lf 10805797007) (lf 927837185984806940) (lf 10805797007) (lf 10805797007)) (node (lf 14161584323) (lf 9371927887421373104206) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7969786154746709934100) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 1135033558256893980) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 9372026979807314968678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 972867685774458916) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 98961684070407) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 927840484922605620) (lf 1482931) (lf 1482931)) (node (lf 981902380672499858) (lf 1130517867491098672) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007269)) (node (node (lf 14563877015) (lf 139647037456468) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 927853679062138956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402653) (lf 1153024868095590412) (lf 8389402653) (lf 8389402653)) (lf 3482023)) (node (node (lf 10625756950164750401552) (lf 1008905279020367900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630151012419) (lf 1144031961552699476) (lf 56630151012419) (lf 56630151012419)) (node (lf 15503777959) (lf 1153018271696814102) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 1187973) (lf 95666571690012) (lf 1187973) (lf 1187973)) (node (lf 15906349221) (lf 7896125293534955274286) (lf 15906349221) (lf 15906349221)) (node (lf 131405666967695) (lf 1022413882368851988) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 7674728336952530599984) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675923) (lf 1008908577555300357) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 8265123228703135580212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 140754334236734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1777849)) (node (node (lf 10404368996933625331722) (lf 1080983766262743130) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 138551150198964) (lf 8855401037858544992332) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 1153024868229808142) (lf 69825364418639) (lf 69825364418639)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 927853678659469340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1135033558256894036) (lf 5436416071) (lf 5436416071)) (node (lf 1974441) (lf 1153030366593335322) (lf 1974441) (lf 1974441)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 123151745450012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 9372081014206750490710) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 7674692299359418548256) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 126452897726492) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 9298122879135705120814) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573325) (lf 140754333941786) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 7969885255928744820796) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 927843783457488954) (lf 12013854871) (lf 12013854871)) (node (lf 14564384969) (lf 140754334449752) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 4093878299) (lf 1135033558861054054) (lf 4093878299) (lf 4093878299)) (node (lf 4094107697) (lf 1080977167783460942) (lf 4094107697) (lf 4094107697)) (node (lf 123709555343520) (lf 7010483405318030360596) (lf 123709555343520) (lf 123709555343520)) (lf 3244321))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450153) (lf 1080983764853276700) (lf 1450153) (lf 1450153)) (node (lf 5436448781) (lf 9371972933313251541088) (lf 5436448781) (lf 5436448781)) (node (lf 1974509) (lf 7231916400593078714404) (lf 1974509) (lf 1974509))) (node (node (lf 13892722831) (lf 981880385204600878) (lf 13892722831) (lf 13892722831)) (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966672) (lf 1022420480512458788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 936856480941473860) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 6510305309) (lf 6789122472035066576908) (lf 6510305309) (lf 6510305309)) (lf 17249067249)) (node (node (lf 12819112079) (lf 1008901980485435420) (lf 12819112079) (lf 12819112079)) (node (lf 1613893) (lf 9371954909019137376334) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 7969822183543728963604) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 12685025451) (lf 1144052852273938460) (lf 12685025451) (lf 12685025451)) (node (lf 52232238784583) (lf 1022401787203895308) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 7231979452087373643814) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 1035926879268028468) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 963869282075836468) (lf 1532083) (lf 1532083)) (node (lf 5973385237) (lf 1022420481854636088) (lf 5973385237) (lf 5973385237)) (lf 16443547829)) (node (node (lf 12416458905) (lf 1008923973335646294) (lf 12416458905) (lf 12416458905)) (node (lf 8389107771) (lf 9371873843126332932172) (lf 8389107771) (lf 8389107771)) (node (lf 8389238813) (lf 882782499087351820) (lf 8389238813) (lf 8389238813)) (lf 3178761)) (node (node (lf 1335331) (lf 1144013269854748700) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1080983764853276756) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 1153024868766679062) (lf 1892581) (lf 1892581)) (lf 3162439))) (node (node (node (lf 1253521) (lf 102263641554972) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000868) (lf 927837186387722286) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 936862535504150670) (lf 1022424877485293588) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510795824) (lf 972874282844225584) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1026922978682372154) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 8412724202890844700724) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 124807723860036) (lf 119311441649815) (lf 119311441649815)) (lf 1040507)) (node (node (lf 14698111123) (lf 1144034161180262490) (lf 14698111123) (lf 14698111123)) (node (lf 8523341871) (lf 8412697194487219961932) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 882783598598979598) (lf 6510338137) (lf 6510338137)) (lf 3195157)) (node (node (lf 125906229436579) (lf 1008918473160097820) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1144052852273938516) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 7010501426313609642016) (lf 893003) (lf 893003)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 138546787287068) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 9298167939321234718810) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 7231979448788838760480) (lf 2056363) (lf 2056363))) (node (node (lf 9887580933094851559428) (lf 138547391594524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403519221903) (lf 9371927869829187059758) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353743) (lf 1022420480244023328) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 1153035866433257532) (lf 974931) (lf 974931))) (node (node (lf 1252013892092182534) (lf 963883578881130574) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101167016493206) (lf 963872580610719802) (lf 101167016493206) (lf 101167016493206)) (node (lf 1008925627905540248) (lf 5682263784414951669772) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14093884496544902398014)) (node (node (lf 33537319477261) (lf 1135039056419192944) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806195463340117327904) (lf 8265105228598277226574) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1153045214162190496) (lf 7010501419716539875348) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260709))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 1035951066443415580) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 9298240000213807661152) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 7010609514903689986084) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 1135002772535476270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686383) (lf 9297996781644673400884) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 140752723410980) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1153040265822011472) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 123154228576340) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 8486511182484352008250) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353549) (lf 1153009474932572172) (lf 8389353549) (lf 8389353549)) (lf 17249050849)) (node (node (lf 12819030159) (lf 1135002771930857500) (lf 12819030159) (lf 12819030159)) (node (lf 125907840311491) (lf 9371981930616901648462) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 7231979442191768993812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 12684976269) (lf 9297969756748374245422) (lf 12684976269) (lf 12684976269)) (node (lf 52232104501263) (lf 1022431474018287628) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194319) (lf 828759094768107568) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1035926877187506228) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 140754334187576) (lf 52232775721043) (lf 52232775721043)) (lf 17248985305)) (node (node (lf 1269787) (lf 1135024762902249558) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1026932871938080844) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034767) (lf 1153002877996924942) (lf 53332690034767) (lf 53332690034767)) (lf 3326217)) (node (node (lf 11476967587) (lf 963872580610506780) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1035951066443415636) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892553) (lf 7010483408616565243930) (lf 1892553) (lf 1892553)) (lf 3440975))) (node (node (node (lf 1646745) (lf 9060384796) (lf 1646745) (lf 1646745)) (node (lf 1062952877964951692) (lf 9298086850338686091310) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1071970524325265550) (lf 1022424877619511318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194321) (lf 846777891324133432) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 9371954894725486215220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1022435875957178438) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089211)) (node (node (lf 120409073868947) (lf 1080987064797626464) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 9298167931624653324364) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 1153040261392826382) (lf 53332690018337) (lf 53332690018337)) (lf 3162391)) (node (node (lf 8412526037914533249156) (lf 1135019264605519900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 8855419057754612645974) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 7010510433512864399392) (lf 909355) (lf 909355)) (lf 3342681)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1026938369496236060) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 9371972930014716657754) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 1153030366995988512) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 139647037456412) (lf 13758472331) (lf 13758472331)) (node (lf 131404458745999) (lf 9298167915131978907694) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 1022431475360464928) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 7674728344649111994430) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 1008919575154917454) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 1035930175722389562) (lf 3825639465) (lf 3825639465)) (node (lf 137453652033738) (lf 6936642381429482881036) (lf 137453652033738) (lf 137453652033738)) (lf 140754603163886)) (node (node (lf 1946329101) (lf 1144052852877934716) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 9371909873022863589454) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 6789194534027151147028) (lf 1876195) (lf 1876195)) (lf 3359023))) (node (node (node (lf 1351813) (lf 3539315) (lf 1351813) (lf 1351813)) (node (lf 1532075) (lf 1080989262411497500) (lf 1532075) (lf 1532075)) (node (lf 1062963875027697860) (lf 9371981942711529554020) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211047) (lf 7969849213937586257956) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 837768495663366196) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 8265060178308352278580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 1022418282294476848) (lf 14430134467) (lf 14430134467)) (lf 7852564565)) (node (node (lf 5973155865) (lf 131950321729620) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 9298185936127558189114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402709) (lf 7674638245168773726220) (lf 8389402709) (lf 8389402709)) (lf 3162371)) (node (node (lf 104464343285902) (lf 927840484519739420) (lf 104464343285902) (lf 104464343285902)) (node (lf 1026932878649892996) (lf 1008923970718318676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13208364209366475784230) (lf 1153029266679037972) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3440961))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 12685025421) (lf 8043618181331607306286) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644899552838074382) (lf 1130517865209397262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 7231979457584931782704) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 102263507550266) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 8043744285419708792884) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 140754334220348) (lf 48934106488855) (lf 48934106488855)) (lf 16443449529)) (node (node (lf 50029725442059) (lf 1008926172224684122) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107381) (lf 1144026463994544204) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701903) (lf 1153011674090078222) (lf 69825498701903) (lf 69825498701903)) (lf 3260685)) (node (node (lf 1351717) (lf 1035930175722176540) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1035953265466703956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175112361) (lf 1153018271965249562) (lf 16175112361) (lf 16175112361)) (lf 3244369))) (node (node (node (lf 1006739467) (lf 119855827861532) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 1008901980485746734) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 124804636852246) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952557) (lf 1153025970560024632) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 112159112200268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9372080995515052818484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1022435876628267088) (lf 53332287348821) (lf 53332287348821)) (lf 14020088513050675347516)) (node (node (lf 18143888236557) (lf 1144037459110920199) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9371972922318135263308) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 6789095454835348815892) (lf 6510223393) (lf 6510223393)) (lf 3293463)) (node (node (lf 10847144904496058220550) (lf 981897974504865820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 8486511197877514797142) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 792721501656055840) (lf 1958125) (lf 1958125)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p30482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c2f285e70dd2176c7ed86f90c162594584868b1a0e2544286898c92a3242c30a860b16de01ec78a804b1306254467e84710792248a5b7c0d918b2341c37c8615088a10bc5b7853316ad2c262f285e712c71be45d986f90a6614fc584896292cb25943508a2b0ba6179437485db1fb61be403480610a2a14440a3814d190631d45ba8b9909220efc67984d317673fac2968bca97331be41ef8d1119fa2e642718bf296eb1be4683898d8afe30442998bd492cb1a8451586e90bb63f6c37c86f7183e259428a852d185d259651585db0dee335c2f285e70c2a182c4c68395199a1a1c0698d0718c22dd4688496392ca258c03d4b998ac615945cc497392e225cc03d4b7588e6114c5d947958f2a1d42584c6f90946129c5ba8537182128ae2ed8fdb0c162c243458a2b0df23fb42968fea9fdb1be45e54a2b8df215342998a2a9fd72f2c5ea8537093e2d5a584c25f0bb61a1c48582ad0ba6179418e83490c2a2c2422283be96ff0fbc09e85810a1212343f888410fbd2dee15e807a9613316468386f70c2a1bec2218cf3085a2dec5848b7f06da3f847c1490b9a0e1854020803b088633cc62c842d12153fa630b860b1e3a01ec7f3c04b055526364c5898d00f53f9606a807a9fc707e418b4fe19d8a0e627efc85d1f963ef27edc6f9183a29047ed852f18593f6e37c8c1d14823f6c29c8b7c9fbb15945ce4fdb8c2a182c24f868b04be11127ecc2b70cb20a9a7ebc131027e139a7e8c3371fa214727eac4bd07560f627e9cfbf0a4a186c26284c3048208f40174fd18f6e1f1440047198de2156438c47e790861f9a3edc8130fb53f3e070807a9f9b1f143db4fcb906620827a5c5fd1e961eca38cc36d0e313f2642a87ad0e2b1bbc38a869906653f1e77d88489f8b19b415682a29f87180c2ff83810e4d1d1e2ce87469f831b4432387129f7f184435785249f7b0f242dd4fbb892211c27dcc40f087d3de61fe807a9d831bec7da83451d820b5416b8f789f6f1e2c3c1c8450f051d563aa805a9f6b1bec30c824904963afa3d5c80b0f553ece25d84e69f63048403d4faf8c821c4a7d6c8250bf93eae32a871e9f5318bc20c8f8a9eef1bb436987168a4f1bec35982d505ae3ddc2934fa7898600ba7d2c6fb0a421acc1a347438e86212a7d1c47d0cdd3e861678f549edf09147b7474d8e9a212437f4f9f816a11ca7c4cf890fcd1fe642b87f89f3b1bbc38c4f9b8df6092c0bc83449f330f5c75e4f978c9a1c62408c6571e451d263a488109d9f1bec7674f6986ea3da21a0c6fb059e0dd41a04f958c1e3e4e37d83770e4d3e4637d81751d913e3e095831a9f1b04ac27c4f8b8cae186a7c4c84310b53e1e20d8417005d3e167a98f838dde1b4432387148b8316742e04f818b4219741eb85ca9eff1cac3904f7d8b42169410748238e9a208c2fe47ff8e921ffa7b7c2cf02ae1bec7b74f7b909a1fea7bcc41f1eef10740174f75847e3d2637d82cf1e913dce20a8411005d12be25787fa9ee30d8c31c826e9edf0de41a34f6d9e9e216a7b5c5a30b4a00ba7b4c6fb059e0d1a7b3c6d30ace1c4a7b2c6370e153d8e761882a9ec318ec7914f5f8c823d7637787149eb738746de81911a993d6605a824506f20a9a7abc59f0c6a3c8a7aac12b06293d4e7a088549ea31acc27d4f4f9086207a3d1c235050d1d1e1e485c08e8b167431e860d0e2a215442d885d0e9a1d143a3882b103e1e8c2e0828705160f042f880a508de3d3623c866e9e9720cc4124f4986ea0cfa778cef10e353d1e25b84e49e8b12f409584fa8e271bbc3894f43846a0abc1434f4190ae212279fc8330f45042e01d8f3502151d5641487549e7b0b4c35a80f9062917161d183da8527013c2e28293041d0c0601f821f03aa07da17bc2f70d4e0c0279dc0dd03993ce63b78f37908e1e320b5c4bd0a4105a60b5800902d13cd607a80f30d693cce164833e9e630b1c18a4f2f807a1b240894f2d807a052c03d45c98b42172430d4f2b8d920bea794c0510752103c1ec4f27809e08ec11e820e9e4b0fc41f9843e9e471bec11f861a9e43197478fc40f0c353c76027822300f53c6e078810a9e3303c40a5810a9e2f08ec31d84130c353c5602883f700f53c4e051863b04dd1e5642387948f9f002c002800100b60f2c3a788450f9d3c4624e807a9e1f03640514f0d8dea18c436587069e17100403d4f098d3e0ccc783c83b10861ec2782c0ef02213b7637c8edc9e0701bc28b4f01896e13fc2724eff8cca11da77ec16f02e600ba765c4bd0df23b2c293841d07b53bee42b87ac9df306c418d44af8e862162254c4a900e612ba77bc12b03813bd61e8802e97cb29142a08be49de71bbc1b8864f046a1c64778ced7066d3bbe09584f49ddb0b2417f4eeb83760a540dc4ee98ef621043b34ee78df2104c2924ee590c20e743a5c74b0f853b8e16786b4901f3b0c4074ee183e201ea76fc6f9097a3b7620c851e9db71be47654ed98df60b3c19f4ed38dde3b623d7c6ef1da61d344248ecd0f5e1d0c42c8ed98e2e1c6434685eb0dfd3b3619a86931d993b5e42c8ed5909a1eba769c6ef0f5a215419a86990e2d3b4616183329d9f0b3c122833e9d9b0cdc2f886fe9d971064764c4bd0a4d3b1e1d183f10d8e0ef2762c7bb1d87215c42a4ec18a4a1acc1a24ebf8a4a130c262802e9d7b168432f820d0b95) (ReplayFast.packedGroup 6 0x34aa3f1c369063a0ddc1bf832511ea22dc46986f3046a0b0c1a5839706661e4e77d87ba8ec71bbc119823f11ea0dc438d82c310b23b541994753903e210c3eb44a392f21244494855f0c9a11e435084050c3218342e9898f1f82215442e885710661eec3ec845b014a00ec01f8753116e0dbc138803b007e0ab413a834909460e723a9c37d0d0e0a9a350c03b0082111a251c1c5112d073e0e7803b0082185422386f90d42128c4b485311281128e37c854909451bae419881a8d43243c4828533094723fc29b8934891b0dc4671448b8c8e16ea15cc8410ea6016a152c7e3038e1ee43c941cf891a1a842f285e70c160a9434588ef0572128c7f885d30b4e1bac35686691a0e32ac24586e7057a01ec2888147029a31d43f88cfd07ce316401a8c83008a335c09d8d070196182c34582b70ec6073c65e8cb904360b8c3cac05b0f2a079265ec6ad06020c5a62cc6b90c4a166c17e82fb03be0d242d786ff1032210c42747f187ba00b415b87638d5a083c18b448b9a0e1a847f88cab01961ba468783ef027a160424587df0fba210442287f10ec6142428384d518b20f7401583a319e6134463a814b0219316667e804909be320c0a2807b01b2034c62c8c6100fe02a2246c6a10bca179c30582a50d16128c7f885d30cd2112c6838cab01963fcc3748d0f027a160424683df1fd6034c65e448d9a0e343c1f7844b0d56135428387f110821f7c2468f0f1fd613dc0698ff5828a01ea787c42307b617140138cf3085a3c3c62c4ff39a0e3fcc288807b01a631842298d109fe7341c22583df19fa113c688428f851e083a7f8c96312a21ba27f4c7ed0eef21143bb4f378a2a01ea4a8c14f12a1128e3058615009601442388f370dce128c7f58fe89073213441c869e9fd7341c67e845118c13fa6355804d00a213dc48c8d0f09be33f2251c04d19050a962f284a30d423fa437486870bce0a9465ec32900f51e3e0e3878f0ef50a966878ccd0d56185c305804d0096013c0288c8318c232f41528cfd09ee09ec26f88ac8edf211c3b744a38bca23bc7f480db01be129c2518fea9fdf0fb42844feb8b4e343c6558feb18b13fb64c687509fd70efc67984cb086215f45aa4fe98d0e1b9c7f580df19ae3fa46664fe38a5a3f8a7f5c6e70d0e179c66b8ccd1e6e01ec0a88fe9872a32aa5b6cbc90a922db27f1c5370a662d5279bc04f009a1ab418b4ba781ce0462584c6f716122e7e5d385550aae15645cf4ba7974e2ebc2b08c04974f158c2b28b9696131be437b8b0918322e865d0856717e12c2637c86f711aa28ae5fd855b174d23562ae855f17290ae62e985e70bca1ab430582b90d1623544858a2b1a212ad67f18ab516ee14c45ed4ab58a5214ac5ae4a2b8d421ba47ef8b0900f6126c5158ab49613144479b4ab58d5a1aac55a812b09f60c5c58483da94570df45154fe3982e2dc429e8bd09e6f054479b857319553cde37c86f71876305c2b18c028eb73cdc3ad4fdf8a2a3f6e253807a94571a843748ce70d5a0da47ed8fdf145601ea7efc3690c2e182c7ef48d58c160ae434585e70bca185c46a83691fb60ca403d8fdf81aa0a9c37b86fb1fba2d141b78a629fbb0db41b58aae9fb70da43568bf3809a013c18d48d58ba6179c47785e517e60ca446a4bf38c160ae4345849b0dce339c1838d110d5613d455a48d58dce166c37c86f70dd61aac37d807b1e2a01344b5899f11ee264427b86470da2255c2b184bb064a1c6c46a885b05861b045d9c843173320ec34f4b7b8ece21043f84b758f162dbe422876295f3071c3f8878f90821e3a55ac6f90dee25ec6148bbb0ac2303a4bdc97b1fba2fe24bdc5630ace2e9215cc8ef0bca1a844bd86e906520ae24c4c55d0ace16545d642b98bce174c35086e915f21a1c2cd86f90dd61aac30a860b16de0ae47f4807b1e2a0da414a804d132213dc23886470da2262455a895696df179c2e986a10dd22be419286870b361bac35586150c161bec15e807b1e2a013402588f7132222e446a84f708e2191c368836f046a0d2c161895712560ccc7de8fcb0f652be637b899f06522dea4bdc97b15f21bdc37c8c2917de14a461d4b09805a083a57cc5e50bce1bdc4bd899f0d0e145403d8bef01b21bdc37c8c290c2a11142988b8692f71a1c2f385e50df21854305897b0a2a14344c48d10956b1c6c7ef892a931b211c3ad49899312158c2b28957173a01ec0698472931325ac5fc807b0ace034c2398ba492f71be44bd8c1712d626324bdc6e70ba6179c477859b0bca1bac35686fb13122cec61986470da225ec28881471806158c1b6871b10ba20cc4108fe30b7925ee4bd8b7a93131b9c34385e70bca1ab448589889457051c18a498d8bca1a1c2f3898992c6341c2bf8caa930704ac18b496382a2254606e807a92170134027831691df176c2f285e712a2242c30b860b12c61a2c4778987131201ec06d827291df1bec66f8ccd069e0e4c47788ed1956259606f807a92c7254448586fb12c6337c1a788ef11da2dea4b1c951130e26245bd495192161bec3508cdf12a21ba466b8151072232aa4a8c5db065a254459f834b15f1254619685db12470d641a78ab492171a8451586e912a2242c0a88caa921725442f285e70bb63f6c65589630c2a182c3458d071216037403d8f15009633f42388c6108a2248a4a8c6a11456)) (q (ReplayFast.packedGroup 6 0x192c01881c30b3600ec15686790d0e320c1cb831d03f636dc2d4845483f723d4469834b0082176c4c386c1007a0f0c1b38db2806300c404dc03b007e0adc11d82708063128c2ed8987116e0b7436081cf11de00fc018809b03f638c41ca8df483f700ec01f827104ee343c11f83490f5a23d442b82c30f4a0b9a04dc5db130e1b0416c86a70dba25043df803f008237c471783951c6900c602085db130e1b0416c81cf116e23bc16e806b00ba174c00b820f131e166c01d803f0cd20ab4343830300621fc463a827f0c4e243c221861904ea026c6a482cf06cd026e01e803f0dce393c6cb8def1c7e38f42688b7e80631b0445b864b0b36218c01e803b006200fc6c88d490dce13847278e2d1b2e37bc69c8e3f1c7a07ec09a819101860fb4216809a89c322dc01f80411c9e38ea181c6870cf2176c4c386c100d601742e98017041e1a9c36e831706260c0c05283c319fa34aa181c9410dba1a9c0358687055a176c4c386c105b2073c45b88ef00ba174c00b820f131e0c0c48783b30f3d128e469830d8d9232f216ec7e30bb6261c16e85ab0b5200ec01f83c3061a344c13fc3c3061a32f446981cf116e23bc2e9898f0c9601ac02e8017041e01042ed89870b3600ec156867904fe352416082cf11ea1bcc11a834b06661ecc419882508ab17f420284430c36243c1278429084a351213fccbd11a622dc4c7859b063a1b9c22a8721133a1bbc368827f05821acc18282cf09ea23d44a08955046a0d2c19984b71ab509fe390899d131e1b4437780a5116e192c035805d002e083c01d8019007e01b47c7895507ba128c30d8275197210141a48df7072e09fc3e185fd0f8a209a251c619047e11c447a898906961d8a22accbd11a622dc2cd8e4e861b32f446980a5039e22dc47785d3131e192c035805d002e083c2ed89870b3600ec01f86770d0e343c13882770f661ec41198619047e0d24419884311ea2084412883b0de617f42518d49061a1c844ce86d10ec6122c22a83c108ee24a2186c6b3116e0c3464e44a3997a234c11f88f505861bcc45b88ef0ba6263c32586e709461c844ce86d10ec6122c34f84e1078212d427989548947393c45b43c3839e22dc477806b00ba174c00b820f131e01042ed89870b3600ec35386c90dba250446983130766243c1e184a308851f8e01d803f1732344c5cc85db130e0b743f18cbd11a616ac0e788b711de174c4c7864b00d6017400b820f0b360ab46c88d4919ae387445b8cbd1c9e234a6a4ccbd11a635241894d9185820b3c47a86f3046a0d2c19982891aab3cfc3d94cd78dce32e644b81c50b2a25e25ccc2dd0fc600ec01f868704e209dc11f8b98993b08cc32583811c0e267434b8763091613841e084fb12a92e6665e83668fc7176c4c385ab0d4e1b2436e89410f7f0ecc487830391a6073c45b88ef00d601742e98017041e263c02085db130e166c01d83130606110c1e1c41312d212e47224303807600fc343827104ee08fc1b342dd839e22dc477806b00ba174c00b820f131e01042ed8987003201b41e18d5519ae0b743458e510cae09ec49483db1cce114473242dd916e0ab465e82dd0d82234a16ec59b007a010465e88d303c636dc65c8d91193a385c3f18c8305ba0c0c4ce87bf0d6a1b4442184b5173136de65e88d3007a01047418db705c639ea741c8d30b3600ec01f80411a920b0416788f50de608d41a583330f5a215c40a85ad0c4e243c22186191cbf0d9c13a4cb9997a234c43186e71972393e1818d498d6a12d47224cb9817a00f401d803100823a7c6db8d491d4204d40c8807f012e0fbc65c4e4586ea381c11a88f49c0f0dd41c088f5133a1bcc1a582c30da23c226adcf070d3d335e6aa85db130e32f446986c1008222dc035805d0ba6005c10781cf11de1a1c66b8e5f04f6393a6aac0a500d601742e98017041e22dc35386b70d921b744698313062e335c695865719f934ae4c7805d00320104036892907b604ac1c08955133a159c1e48eac99fb017400c806d02560f7423a4cd7839e23bc2ed89870b3600ec01f868704e209dc119823f069223d437982c306661eb442b88150b5a189c48784a3893e128c1c0899c87870f0c4a04cbd807a00fc67e43c3839e22dc477806b00ba174c00b820f131e176c4c386bf19ae32f41e14d1390361a2a1e1c03d007e0f0c4698cfd858e33f21e1c06700ba00ec009804103c634ac48783c30886356c20780b68787263c4318067007a00ec018801300ba0064020806d121e110c207892907b602dc6b58d551a260f0c09a81910186026a695c54b112d32f602086a70d921b744698cbd0f3e0e547414cbd807a01046c882e31c0d1e7e45b859b00ce00ec009805d008234ac3cf8857102a16b4313890f0886103c65e4d2b8c960a2411a88f519e70dd41894cd7839e22dc47785db130e1a1c6798cd71a1f00f401d803f04e209dc119823f069223d4379833305820b0c4698cfd864a0bf266bc59b00ce004c02e804119ad33ce34388b70082176c4c3859b00ce00ec009805d007e073c36488ef11a609c413b8233047e0d2447a86f305860ccc66bc7ad10ae20542d68627121e124465ec0b71ae132e67f6805a8137016c7f6809a99070b8c172839698eb00fc0208e448fe300ec01f87f091df0da41b7899d103f1954390481b8c1e09c23f8c0bd0176) (ReplayFast.packedGroup 6 0x204e42688168ea3215c3a847cb90521f2a3cbc8290f2d1d7e414875e8ed320a43b447e190521f823e9c8290fa51f2642087c88f3b21043ce477b90821dea3f5c8130fd520664198fac901b20cc41847a790861e9a405c84310311ee63dc880c900b1ee440247cd8f721f323fbc7b90fed1f563dc87d48f33202c3cc4803908e200a3e3c8470f8d1e1642387848e7f211439f479b908a1e6a34fc83f0d3d1d5e41e869e8ea320dc34f405b8eae016a3a7c75100b51d063a7805a80231d0400847c586e2193c3778161046a3bc23dbc7b70f8a218438d45bd8b3a16f23fdc859109a1fec28e4e078dde3e5a199c6f306650cee379833a866b1bcc19a43398de60ce238dc6ef0e351476378851c8b5f166c2d745b18b3616c2629c05118a5126e317849a903f1bdc40f479f8c5a1e7a2d4c62d0b51073e37a81ce9bef01447ea4df384763f626f8c6f71f550a4e11082928b8b01442e24def847e3dc26dbc6651eb136ce37a8f649b2319347b34d498df23b220b5c6f902d5351637d8f329a7300f478c4d2b807a3c6a107c04f041d0f7602883dc87c301441f043db80a20f6a1ecc05107b10f7e02883de8e471bdc39147258dee1c9238fc6f70e3d1c9e37b87268a471be429145218df214821a3c6fb068d147e37c851e8a4b1be429247098dea1c22051c03b014507762d281dc822300f4088410d807a043205bc04b016d172e2d085ca9a2700f4782410f807a043a089c03d022507de01f81f6877701041dd43b980820ee21dec04107790efe02083be867f1bec19f43438df60d0a1a2c6fb068916de2cf85b68e1b1bd4386470b8dea1c2a383c6f50e0d1c1637a870497331bb45cc409b8c5e026a687c6f91f7d33f60278f7c99af0104763473f8e7e004265ec3dd0b460eac35a4cb98c26092c12486b5193b12fc260802e9907184c30880931ed531d670a8e79072a3972210c3ad0842008c2634c6d8c8e16f2629c3a907b52e6637886f31661262e16783751f1d215642a898980a213e2491c5a50c2607dc138449b857a126a477ce85072a38aa46dc6d10da6302a467c3290fc5218e431855f0aba2e72431cbad0ace300a288cddf02fe3502091c1230a22218a446c64f0c8e2a9a42ac4f910aa13d2431c4f909ea0fcc42ac3ab07b5214e41d8596909705440e648258982209241dc5131e6d1eb63d689f716ba14d45b84827828e051437448258a2213da410c5150b291fc65f9802901ee083c18d47e3864e01ea3ecc1950332348a3e1cdf31b260b8c70447bf9a66067c6c747ad8f5a152c29c8bd08f5b285c2988a308f3f195c248868a8937195c24d868a8ec70ca4090831486071edc3e283028e9b15344a247218d7208d41b8864f0b571bb42d546ff91b6152446f46798d72189433bc6ed0dfd00c604d80308bfb38e46da82e31cf116a601d8041093e1122275c03b007e09d202ec3c919f100c601881cf00ba0c3427585d3119d13ae275830d11420dbc2ed88cd0d72189416e835b10d113ae1868fab11ad0f0e32b849708e90b9e762839a83f708d4768405d85b200c437685db03f60b9c02e83c3116223b449184e10bf90f0e0e180310c4a1af4376803b007e0d6427084eb0dfe21244258857109a1eb43de839d055a09c42e982331da223c202ec1fb039e0172173c1cf1f56176c4c581cf1f560b9a127c24f0c350b9e0188359039e07ec02e86250d7a1bb445d88f9046a0b0c1b583c280bb017400b806b06ea0b9c2e9820e83f700c437685db039e07ec45883591f56262c1b785fd0b5223b22fec5db046a0b0c19987b70f8a21847c185d3130116a601e803b11120dd47ad44258cae125c34541fb8062073c21281fb0b5116ae37f8f411f9116a640f803d0076174c4c988b3111a0dbc7ad445590661f620fdc359103e189435e845503f613ae16e84e186de0db445141fb917623e41b581fa88ab1894167823f068e1154167806b00ba005c2dc820f0dda1b4432382dd0dfe0dbc42488571f1e05d442a88ab115e128e2b1871288ab22740ba853b12d9109601886250d7a1bb41b485d308aa22cc1ac8375084a23c222ac3690062189435e835905ba0dd41c081fa8853109c69881851ba9109e0be81911a5107ee312859b0d7a1bb401d804111f207ec45d823505860ccc20287ad10ae20542d68427088e2442212c23505860f0e199874d0f590e5e429874b07310b763768f850dfd09fe27586b483f723e445d823505860ccc3258f4a8063026c01885d3131e176c4c3805d002e01ac0e788b7041e23bc18688d3116e192c3088613007600fc020827104ea1a1c1a48443121e07ec47a827f06ea0b9a13fc89706ea00f401d8c6d18a6064464c41fb8c4e1b042cd86f3046a0b0c19987ad0f66215c4198815104a16b42fe8429084a315a018c09b116e00fc0e788ef0062390c2ed8987116e166c0e788ef061a234c360803b007e0dd447a86f3046a0b0c1a583330f5a215c40a85af0c4e243c13f804100761a1c22440318ba6263c0e788b711de0c3446982dd00d6017400b820f006200ec01f82e711ea07ec379823505860d2c13883330c1e1edc39087c5133a0c0e4308f8285cf0b3c11f831b034a0d1a16ec03b007e0dd40fd827f86ce09da0fdc1cf116e23bc47a86f3046a234c1a582c306661ecc41988250f5a215c3dd80410bb6261c36085d3131e))) (q (q (ReplayFast.packedGroup 6 0x1ad2869c5330a5226bc868cedb136d433e1b689a3219b05d41a04edb8d8a3b6a865cf5d0bee0cca864c0fd098d42ee75f83b9074613ca76dc737136318e438246b7936242ec4db86310d6e3b6c38250c78c820db48134edb9db61cdc4d750bd879236442b3885d08aa116276dcedb21794316394871e9db73b6c4dc90c38e5241a2860c3811e6142e63c98398a16f1bdc8224f0d87021c9a76dcedb136326c435f89a89db73b6c85c89a09db742ec4db8631216e3b6c42e880d06ca3c3439a89b5217f190431184850cd53b6e85d89b70d1a1adc76d870706c2268c1b68f5d1f0619044d985d3136942f64db90bb8d7626a276dc735136a19043898f5d0aba157c2ac836d1356269c4d689a302ea3b6a85cc6c3135142de4d489a50d761b0c4db89a10c6e1adc1b2870ca16b0ab433650b39d8a26b27dcc48f1f7142b63108641215a153429d854f14ba29f45328355082619dc346836d1eba216476a88412163055c29150afa1462172856c54d0a76153c53e8a652157104c0ba85229ddb0b2477682f902960432854c1f50c6a09ba409c8131059429e319843f088e036c2f185e100f5429613b827303d6090401750a3901a19b2850c3251e61427e35e83530ced42760a68516a13714fc2a389a898633d8c3354be597ca30c284cc5e7006201ea84bc6db0d69047e0148023023e402a84acf3521193f7e1ee83d91e523f7a849c40f0cca41c23b5c7d50ed5424632f82a2a117422c3a0508f81ce0422224c5ff0c1a110a220c4490c0a1102152c0cb054a1222846c14902190a7614e90709e3f0ef41dc86331e3d422e3bb8116a11303a40be8106a10f1b3c2db50858faa1e02841c4d1073e0ed223ac10105c6134417e8ad488df11bc23a50818cb61c9a83fc0db096141f603c80750a2d3f4603a8fd0a0f708bc15f5079829e073283bc3f707bd41d603981cca0e717fc3068444a0e318ec78d506f80f201c4258506d81de0432835c0dd057e01d40e6506987021c8a833c0d7109541967fd810d0d923cd2831c0e1096201e415f50618c421af41ac8676a0bf0b1c1894f5182563d447c7505d8c0a1864137505b8c724166366870ca0af10d421d861aa0ab086c01b804502621d52829c9130aca24d2828c6e70631413e23280b6a09b3f2c3ab504b8a3627fa824c0fb0d69411e0738106a08b0b1c35a41d983b207da3b0c05700aa01640f287990ee61d840828009012d410e078810c860b0c1435a4fd59faa041a820c5b5077940fe3b48808a07b021c051503b820e1db43bb8830a07301fc0548099206f26343b25035820a3fac08c503385a600ba809d0130ecd40c6075816702321dec3c345b38b660ef2817c167205b1e0c3ac47159d863bec38a502b8f7a1eec76a8ec30e2940a63588316a04f1bcc34a88190f66217438a46958d2a1a6c812cf5d20473b5c19950218832149277acc9d201613cc0938ef4a03f089c0fb501d825e405407587670ef604627bcc0411ef1406e25e84f49ab7356c0fd50198d320cca80bc0eb022d405604180a8a0271dec08b47c5869a1f12808c64f046a16aa807c4cf020d40363dc8780a017327427a50098da23e0c7b6848aa00f1acc27a5005846a0a225bfc3f116fd400e11e861aa00307440f24fff8d960ef421f4ffd808200ec2214ee38df63b8a7fdc14d02253fe635383449fef0b3c7e44ff3871e382a716ce2d054d3fb632e820b0b953fae3b787789fbf197430d4fd98c9e1c6a5b3c47b16cd16c631385b09fab1d7c3b84fd385860d2c19a4fd180de0afa7e4c373048a0d1a7dfc64f15393ef631c83630e0d3eb6106831a9f570c947b34f97869e21027a5c6c91e953e160ef85ae9eff17ec19d4f7d86a607ea7b8c64f1f393d9e1638f2a9ecb1b343834f5b8d8a1ba27acc2d1041d3d2e19286e89e830b1c19282f89e6f08ec1534f338d9e1ad278dc23b0c353c6623c84428b630ecc2d84acb83ea0bfa560cac108f62b2a789cf891f6539163678e449e1f32e41a24f09810a00ba552c64f15491d463a888489e0f18641394f0587a600ba778c06f0965099e133861a9da307d4766c6350b6d3b2e332861a9d9308fc6a24ec7829e01ea762c4130a3d3afe1d383b89d43196c38f4e9f9f12139a742cf530ced1f3633b8fc70669016e1da87cd00b53a0e31886cb0e0939ee41c88589ccb08c42f44e51848a0cfa727c2c3066931b63138c6c9c8b07d417c4e438c0a1c1271fc48f081e11b271dc6630e3d38d631b87049c5f08bc2f44e2d81a201ea70bc4bd0a3d31b61d985ac98b308d419d4ba78cc21c7a237c60d08dd2dfe1d183dc8e7f1cfc3a047458dde1d124a8c6ed18b1248e37c8fd290af1bcc7e8484d8b3e248a091c06102451fc616987f0908f12947ef410b8292042a422c6f91d7d210e01d8f1290831bb4766483f81962dfa41ec6d51f7920de0288eca906716746364825823e2092213c193084d07ee37981fa906301145d3448b8b3a122a147c04f051d20a61168950902f1bdc7bf45bf8b3a16fa19bc6f3066d16b62cd85ac820b00d408245bb8b3a16ea0f3c03703cd079601b81e4876b00e41da40978066025a04cc033013104660228118823b011408e411b808a046a08bc045022d042601a8108814f010c05340a9808602a20ffc04703fd07f602381fc820f00d408343cb80920f2a38bc6ef0e2d) (ReplayFast.packedGroup 6 0x1cfe2cf85a11cca38bc665459990d221ac03d44c990ca219c03d44759a1a34142c08ca881db1a8c31c87050e6a03b219ac6b112150c7e2bd8c9e85cf00f4886415b839a01d40a181598d6216842d28315062e0df410740ed82b2056c076415d8296044a0adc63906ca0d8c35187050e52057418f859f0b42056c2be857f0dc61b846698cff072a10047178cc882b71b84651857b0ade327c264852f0a8216640ad836d11c20cd458c415b8c82327c65183490d62167c2d186a31f3a0b9c42e831d101a4424200815b0cd6044c1de82650c3e318c64d8475192116662d08be516422b645e78fc106da343c42c81571daa3f4a264c4c919450b9e1738f9c8993167c2d086e32212100408985e918c608ac26783a19a12270218fc31f113e28642948a33066b253c687431f838a0c7a190c3f901b610e4259431f8dc2328c2b78ca48607216476a833483c30dc418181fa81db0d8c1b286391aee33e439a80ed02b3167c2d0806d00d617a2076c6e30692167c2d0815902ba03b426482ad03c228dc51a89db14721b44323836d0c3e42bc7ae41e1a212044c0afc19503323132076c15b01d9057688281e082b73144884818d033e32146958c6282b31b8c1a4826504be1324076815d063e324c64a838915de44240ad81591932321469581b302bd0c7e06b81e1a21207320afc6af1a121b8457384f5194a14d42b18bbe82bb1844357851e82b3184435781570a4a05620adc6090d620da41b6836f071229846498f3703560c520acc5a102b22cdc55988e711d62ce4597864720123e0c3608321063e187c0ad815f10ba1bac40685ad0b5e19ac33683eb073e07820acc6ef0b3216840b0815d02b230544ae896115ce304c320861f05861b04190831f0da23e0c42e885b0dd620345d985ad0b5e19ac33683a107d607860f080cd0e7d03b637785990b3e168451b8a35138e220444289db14721b4432382c30d820db430f8f5d10ba216c42c88610dd620345d98ed50e9616b42d7866b0cda0e847e9833307360fac10c81e1019a03b411c83210e7d13262cf9109022613246088a348993442437785990b42044c6088a0f146e271c4ed8a390d7e1b4432382c306da187c7ae885d10b61bac5d984c90b5930460ca8c1118d130ae1fd83bc9823060c0ca839518ce34ac6434aef8c221abc2cf85a1166a2bbc51a8c2b1f06216476a8fd302ae05842928c1092eb036c255494f82e605bc7b549218c12184435785a1009a012c028897509f611dc4a78d651241443e11481f6a18b044c6394ba18e1e2e7c5d04d09992a32441718c6299f31a8c4d84ccb995233541ca8cca98ff33e468484df18fd35de3048d77218a28f26bbc609218a35da886c0f12217021c7b551098b3e1684883c07700ea17a26bbc6110d5e147c6bb510580e2037406b884c9aef306429a8bdc9ae301c40e64d658ace01726b0c0e10961357e365870c9ab319843934d578ac615645944c61964e157459742d5808a356416a86c905aa318436d8d7698c3344c6ab80471ac20c246b282d51abe13446308d709abf011c6b088c705c6357c881c6c70601318616a804919ae35ca3e5c3a307790c3e3e587f285ab011c6b080491ae6318416a84ef07ea013418785c71979440620c847285ab011c16a8d6089e313c435a42d586121ba2124c2d504920cfa340c149021d19f6340867d0c3543fe026804b038126de0ba852721fd269e4db89a6a1b3104c29149b79db626dc4328867059e0dd487f90d8934f219443389af134e0dd416790ff135a14b47de89b6a1ff05d47da83468a4f1acc29350fd81ba212a87dc4bb0a3943e6315873521c93ef63628fbca0b318ac1b090588f131da43c450e786c23d92872c6c50e09437e0ab90d58a3a1ffc42f8d90a1673a1438949a7934e26d486f8735136d20f62ce883c934f269c4dc83772166438c4d686b3134e26e4393860f02ea0d1a867c74320c142ce85989ad21aa3b6c4d790b321ce26b2859d0b30c1a43e2859c9a71f2626e284dc7310e453bb6428880d0cd5149e292841f0a4d269e320909b135e3b6c4db86212166269c87289ad0832433c77686b321f1433e36886d3136626ac1eb850d1f3712f42794eed88323b6c4db86b71dda0d2433b88491d863d741b490f910ca219c125c4c3098a05d41a38249049600ba776c4191db626dc35b886510ce3e6c87c84c3098a00bc8678f5d1d0a0d644d081eb1dd943e60ba8524a1cb426c4d790d79db6435686b89b689471b4c25149a7a13626bc76d89b70c42269c87c90e51db626dc35b84bd1356364442c87430cee43541ac89a0a1f3426c4d790b3134e43e487e8fc121f626ca87ec9a9213626bc76d89b70c4242cc35b886510ce21643a186770a660d244d68ec102ee05e47b58ee2a1f7168477150f99db626dc2b38565135626b425e8ec521ef26942a489a8a16726a4352909b216626ba7c8cf9102ea18641a350b39db626dc2a490d32166269287ac50d1ddd426e84d89b721e71b14878c36321df18e438650ed8d8a0d8c875c6370e1943a63628ee2a1cf14a44d450e5935a438e86989a89e43168479050e1936e437e29f89a8a1bb0ebc2d650db9f9a21847ae4d498826352286cc9ad21af14cc4d44817883211b232ac6550702205a86ac35f05923e6c43388651d8205dc7b586fb0d923bb40f5802f0986)) (q (ReplayFast.packedGroup 6 0x20ce3688832906304b4418448b8da2122a147c221051d268e4d389a2a3ab1cdc71a51d38292410a16ac04305a91f2e1f887caa227033c88951d187023562768c6cf1da1073e30181ce8b8b0fc42e251cd8cca02d415551cb86960abc85c439786b20abc1cb9060a3870ddc76c51a5859a4692491c92317b2187c5ea862117b63a0c8e1872917b9471e838843704e1470e4918bd90c422f6c5b68ad30c3e2f546af836316360b0c1a4836d238e472285cc36b21723f8a7b2cefb0665248e491919f17b924e61b28f649247283c491835b06ae2f6c5b68ad29247283c2f585f123962c6c8e891d30d320b0c86d8ad31792104c8e6836d0be217ac8e986991eba216476a833702ae187449c8937238629fc32c8922a3a70db48e486d10ba62f5a8e8cb550c4e473e2ed8bd4a39b2db45ed51cba3962d5431490f317b5472e879918121562f2286dc36d02c2436c19b51c98bd617c481251c38c9e0dbc11a834f0e2a212433c8bd52386471e36885cf17ad47162098e16a3870d3c1b7864f046a1c54424867917aa3d7442c8ed506661a4c33b86210bb62f620aec14b02b90ba61a582e882bb05748a551c180f201cc15f51bf8b8e0f6a8dec60508e546ee28684f8a37316d40fb500f81d204e40c4900ea36f04fc15c51b58c1e186423b40018002000c0b351b381be07328bbc98d22ed46c601083bca2e305348b8810ca35f0e941dc51ada30228a4506853f146146ae06f884aa353035405b4f0b845e3c2a8d3c091011e186a845c0db21154696165802ea347460451451a181aa12aa3d2c657081e18b430d42e985863f8c3d282e892cb050c4b2430f861e0ed28cfc72f1be14676157866c9c6b1b1471a519b8d4a1ba28ccc5a30b421abc279919787e60f6a154cb6f0eee02a4004811685430aa430782a0851319141444d5f8c62357a8cac6070e19366e4308f9c9b33366c2658d98a32718ec21f519183da0772407cfaf101e160a8c7c149021a410c07a8524a31b1a9c18a5181a30214a4297852d142d305e5148bc90a9a305a125c6b30495462e310909e8127027c1208092a30f461c50791898a9227ba8c3c54f0a9a2d52892c0e7224946160d48522a303460451d91838a66283a8c0c53b0a6a2f6a8a8c3eb073e113c8a85047825a411a8bfc7550fe6141a8bec46f16fe4574794865d08e545ee217819f22ef01fc8bb51798b1607326b8c0751ae145de05d809884ab095430d51758ae2146c2b441fd83a207f28b9c03907d61d528b8c01d002a05341ff807aa2df0fd403d51238106448a824c033019604bc824516d8dbe3cd23adc75b013140ee267903aa2d7108c244508b8872028a824c045211509de0be81c681fb03f4824426d84da181c13b516989aa04628b3c02b208114160a88466861f0c3c2825165887e2ad28b1c185226945861fe83bca2bf035c0514f33858e3cca8aec3a307e20ee28adc439095540fe1fd85168ad7030422985710a3602a481f856aa26b020404c478f825e1e3c08c5125825a44d4892515980fe455e05d80a8903f1cbc40f515587ea0f628a9c085019e028a8a8c4e3079519863308724a27303c489c514f802a007403d514d8026006c03d4f2f9e5e04328a5cf35021945261f3844f0911451e1d283ba821f043c797cf2f1e69016e024839f00b5451624c883aa11304d484442ef85de34e2044c0890116186a8a1c5b50775450622980a8a0830ff4820512388a202a213dc27b014d416e01a912291cf18bc47344678076035c03d446188c2119c30d4fe386960dac0fd4b6d86ca416a55acfe3156a2db429f854316a53f8e7f18ab48f5b1eb423491410a9a15244f6514188d228342a78b5288d314ec299853713d10a5e234846b0c350a3614682970c3544fe07482e3020944f60398071077a00b40fb513b825e03ac3c78116a27305340864f0380e63c0a0f3c21303a2079a89bc12d01ce062481d51359fd6041a899c4b1095644c631684469e73071c79c81069e17038478542f38106029a0aec2f302b9109e2138d170302347a897c26f04ea0364051512187224482896c32502b944ae3b6878302cd44561a589d0a21702347b5501d8d5e4082667c0bd203932b688a910a98d3012c02f82ab057d31966328cad199e0b946345129864a327a893c12d224b039c08b500185ca4002891c7550ee2041a836c6130d62167c2d286a304e609bc173906c998333046679121872632fa660c391072a330280fc59f0b4a407a83ac07720e932be65782faa0db0bec0fb4caf862a05060a0906c98d705240e64c65995e31ac16f8c64995f0b841718caea23f1d543d48322a23b052406b81cc9927325464b838f192503b631c86a301da1c3288dc039006e32c288cc1d10f29445e0a59042a22b006c02f80a2a227021405b511186fa0a8a887c37d055544363aa8791038d44163be81189aef162c3824d658352069418a4d098292044a67fc13309ba329608c8fe90a09328e07881108eb71d6c0e340ed81da1cdc67c4c9f8b3e169488747a59df61e9264cc0230145324623283da990f0c048144c71825e0462633c531138131360518023021d304e2698c7098231abc27a4aef815e11ca18fcaef063e328a577c57f0afa33fa4b0c59f0b4a08ac0fb495d845609c2485ccf109a23432475cc9b09a2328a473c2bd0d1522062cf85a30779) (ReplayFast.packedGroup 6 0xe047aa4f1b8c7203b478d5219855e4862948c3fb077d4a3e15786450cdd48d6020803f0b6d485e90b923483d31cec0f4528d88261112940c23f24f149f62a4854d13f103fe09484c101fd49d60f5827095470b3c1ba8f6902e22fcc0b68f6a83d307a455187310a9a293291cc4452472111a939cefb0d3542c630886b4987f0dd44db4ac5891e163a551c1e90e621aec3109273069e19dc42788491df64a0493a85fb154649f48ef8ac506d630fa562c3370666055c16190d915892a8e0f486bb0c4249cc1a78677250221447e587310d9242c41b4836b064a0b1c850814105fa07d44a88aa2a16307a435d862124e60d3c33b88491df649d42fd8405250242c419b5275a50207a435d862124e60d3c33b88491df6213c42887310dda4a3493a927d23be30fe2a691e7139e26e44fc8a270586487494591d9149130261be8fc495472a8c1be89a7041a477c6048c3f0c7e1b541be89a7041a07e42de8c3ea4eb07a439892730d7618841a7867710923bec94086ed10a24a342a4854d113a227c4dc927513f14a361b582350c8a1a6c40c4c23952e083461151a5a34a1ad2945c6bb0dda4a2625b8798a50f479c8ec469b8bf21a6c199501b8a1a406a942c11503f20c6a941c14121414a060f4873124ff14cc2a68a32a4fb15240f448d78206235a93dc24524f305d47b4527782ae3da290ec48f243949ce0f487310a9214cc2a68a3313ca42ac4fc526f8ca22062931c1571fa5498602780510b95488e30c8270a3f714cc2a68a2ea3e3075418b4f1183aa083a740c17506ed2dd62a4854d13a11e9e5ba81c68eb70204061817f0eb50dde167837685d70e0484041e98e761cc439b926f244647ec61491c5181e12dc20986f9149e3a0493086f324e62bfc36182c302060bac93181e90f621e6462485a10cbe41c20f4c7372486267c4ce8fd306d23e9c168820721b247c43b18313063607a437281a51e22163a175c2c3238a303c1a6899f133a1bcc7f187b10f4e1e647d382eb189208f416881df23d149ce9308737149e49cc9318737133e267493ad1f51f4d49ce1a6899f133a0dac11a82af0c8a3e9c8f190d903f2055c1438d5524b147ee398873723f549c6321866c8f3316743cc526f8e6e312a936cf35022149ae16891f0a4d3106429152238e6e488a933c247048600ba932c4191f3d487e35f8623243e31b27a0c6c91e81498e39b8aaea4c31cdc5a2525f82c2496292ec37d1f59496e1be8f54a4b30dac11a8336a4af04840aa52559f9620f2929c12b03713ec60de81bb015a3ec2911c7312445494625e86b4a49f17ec19b524d8cca106430d524b810e05ea924c3bd0881491e1068312a48b0df418c524382ae4362920c0fd02f5204e409866a8f331b545d940118f3200427d3d0d91d8a05cc0b78fa6a3c70b2c8f14daf87f60ee26d6cdaf1b59478e11e91e284eb181430c82749f2b103c7ca523f874e48da8e3c23b243618ec11d859f1da207d48e3521b8b3e18d4768921b246d48f601f803b04d948ee331837f0e4d48d691a90869e673b4479983a7246948e624e83bca46f3b4491ac3fd077148ce311861f16f948c6247922f881e1112565c6cf159548b61af8ece9f6b0dd49144e818e623ed26d7c4cf09a63a026d6cdad099636ba915c23f05920d7c1a2522986be3b22913c40b0a393e8e3218fa29f2b123c239437786ee3e541a35225847e3da2911ca4f2443152c5c34e538112028a702ce751ca60e4c702521f902619b290ec40f1f3d3ed639b8fb4a4370e9430d4fb5949e267c4ce921b23fa3ed47b4521b8a6a05d461451958bfe183421f4dd1a32a0d126becd7d032a374290cc6450cd90d0e12283790685485e0f7802e9d9f0dcc7674dd19afa06246e847bf8f7e06540cc8d209afb35f40c18d88a42b01cc42a52138dc60c4a908c4790881483e1069090a3c3478428f520d8122021c222520b809a012c0df5209875a131a7d2c1751f4a18642915207805a480a902c2070541480e112820ea403110422280411ee547fe03a8223021a0bf28fecc2923f714d452751f99f9617027cfc6651f3d47de317868aa3eb0b1c0f591f0a3e702bc23751f18486081c0ee47cd8cf2212477d8ec30d7218943e683370d3217dc7ae51ef8c4a1ae42d750498c8a41228f6c5210a4613148f5c41f005d47a610581dca3cf130c20e851ea3cb104c7b051e383d607728f0c6af0c353c462508f109f8b197c1068fc48547196411d82b70c5e0a8c180826e9ecb21242fb8f64a3bf14348eec4bd1ddd3b6611f8ed8a3b708ec317861aa3b33af48ebc3f707b120463178419102146fe32782af1dca3e72897c6450c9e2fb286dc025047a44ba742ce851eb93f6e2528fda9efb427c7e38f7ca17b0d3486d50998bca4262787c6fb1e1d0c3e1f6830e9e7304d479c405b87ca016a634c06318d141b6300906c9fff18dc7ff4cb98df632e265ec051197942e61a590b8a09318848ce478f81d61e3a2b5c0830ad5355e075904884ef04bc13b4c619aae318208fc069023d1a5632690bc8be717cc34a484d8c0221324b2c04d12c944fe09b913ea2470304891514181824502799c59f1e6540061099000995b00ec6565039817640e2841c3e92105434e29a90d2a3730fdc8df4415845646e2049c4150125450e1fe9142934f0c9482f483d8c9220f22d9c3fd0b65)))) (q (q (q (ReplayFast.packedGroup 6 0xd340b0851d0bea493a939c6f30cee2144424927326954df67f193272431408e1b685ab8b564df43499022a6fb3d7434685aaa6734c7499c91cca6f7188433b51d78ffe217c4008fcd25090ea62e583a923ad4de610691cc8e8f19243a353779d863d7a565c35f24560b2456591171c894946043802e98b3193c1b7871a8f6f1be4928469d8d3a1a5c1b887b718b14dd634e86970d220d3c978c36d1ecb47249788f650ced4dce0dd808d037d4c5698a89e506b62d12785c65d24c208341be80b524ca497415081211e152bbe364803f007a0bf2249c49315dd28ae5cf8a2a82bb1b240ae46cf883e104c36750b78d9242da8ffc21f23fd42de7868609216d4dc60ab83368923103c2485119808e4462399c7331c754dbe34e851ca6db28342a38bc88c9714ec5e942198c9616ea0e9c21903a607929b5c62d093e4da6209843ea6cf3b1461353658a7628629b1c55b14114d8610591e2a6bf0fcc2ca535d86923a129adc34f06da3a129acc5330a9a286a9abc98f04062a9a9aac54723594d4e591854b16192dd65ba89d4a6a3150429e89f6a69f0d6c4f4534d86de3dc2942c36d20313d4e7a98f9ca0333e7438b85f7203113a694284e8a69708d493753498e6637c29a3c5651c0d4d1624b9264a6871e5c3d447e9822a07e43f484e88f9b0db43e65341a43a1eb299fc6411f394cf630f834f0cf2214499dc80d24313c1632e820b08e611b40598f04a5f304ac97c52478d4e491a99cc3c103f2170299ad2c51dae4962618c64d0aca1c4a391c37b0e452d06428880d20912cde1fa83dc963f0abc7d14b0b8c8230c47d747e388021f8a4efcb1f13be2cdc5a0933523aa2c2a96dc419263946fe1b791be93bf2c7c2a089de96834b6c5a05337816a3e7c77f849507b94b6e58f854d13bd080e0958665016a0df477b81bf25b64cdc10382032672402c7c684f5011e0f3435982a710520c5299cc15100f60fd41ff846ea66f0df47a88f8f239a0f441239032a5b702d433280df01ba4b6a99ac54b13bd4cce1e6846e804b0094014817aa233084c88c40a780fe029a998ce711b521344734532f829234aa996c38d1cfd34be697819f1b153b2e1228ecaa64f20343d9524d8c5a4c9a366c6f50d993c5e37c8f169ffb1be4926411f80c2047a12ec6d304b916a62d48ffc8b631afc2d845c18da2170294dc62d25353c6e37a8f1a9547184c5514c6d8d7e31b2919c621246547a616891e8a6573c5403d804b08dd1d1636887449a6b2a3c55383c914ed1f663ec8d93033e34d2994c60d0e3d4bb6209863725d94c9e24f868a8923124423642f784560bda992d3250a9615244e65325937a15345614abd957a14c42a589c4957b2af429a89bca6474c8c2a6854913d54c8e512854b16d14c865fc8535144918c63189234a63f01bc255531d816a3bfa98dc643090219aa98cc083206140d60739034a62f08d41994fa38c463e8a98ac34d069e293a989c34d06962702988c34d06962712987c34d06962732986c3a307753dfe76a8f7b1efd4c2e24286230cdd4c26320866aa60f1be42d0865f1e2d4c162408b82a16b437421f4ca582c228ea0f3c133194900de01b801103cd42a685a90a89eff3dfc28e53038b36189c97f53018c1a111a97fc6f30c9e08d440c52fd8a7a15044fa4ab9890a2ae2977c6f525dd4bee24b8592927318e449c47b58cca3cda2facfcd10c21ed43ff84bb0ac61c6c2fa851ca5f30f5c27d52f78c9a159438d4e438a42148c3528e4284bb19342b3871a849b093412e861aa5eb127c2c952f38a9a15244fa5217a3ce48da1dbc6331ee600bc1db843e9f133e2438b46cf8d9e485a978d1c91d094bbe3328f1aa5db439c3824ffd8c5a010401d929b1ff94bae2ff9073088e0fe425852e9820636f2973c6410c9a2eaa8fcc41321d6439e352851e8fd347e43f44d4586c2351430390e6a5cb055c0b552e3895e128a970c6410945457e043915ea04b0dc4327823520494b7e25e8ee2a5bb02d433292db9f3e18641534823848e0aaa328c651080e208a937c40b24dd4b66307827288b711e422d52d78c5e09c28f5d1e723d6147a865cec31df6432a2e0c6470b814b56161928a8ea30b0c3a8909ea59f4b3c55f503385a240ca968d2c125a2276a969c36d0f5d4b461a78a3aa59f2bcc23e8ac8a59b05d40b552cb93de0ecc51a5217a46a485a964c03f007a0bfa813c64d080e409a366c6cd20894b1e3318726a58b0dbc95c4ef786fa3bda961c37d153d0a8e1be82a2a5830d6c1a68b3aa57f035c83c529da53a2bd41ab8a3aa57b05d47e445f98dde17e2933c6f31daa499a597c535165d4aee29a8c14a573193c7ae51339a1e44cc29252b78a6a2fc295ac54d18754ace32086211d094a7e94f92b186b6276a957c37d1e611a7e37c86591e2d17e62f9869f17663f3442d90ca8be717e42f9417982f22cf41b78a60a55b06fc0dd808d016d4aae1a58af4a5533a342688db4a3b719648ed52a787ee13e2952d113037105e61b6836b154105de0bc81771ed54a8e37b86631e2d4a7e1a5929e90af058442b52a183f62a7a94fc34d138d4a761ad8359138d0d1e11f8346a4cf1a6c41c513389861314933861a9ffb01b4020803b00ce44cc7fe529b89224a662078442877f0fe41df529786c63b620aec2f902ba0bfa920d1a724814a560ce8d26a527) (ReplayFast.packedGroup 6 0x31ca055c09d064a04fc30486110d5e18042d086e701561a1c026804b00a223644ca88bd11f611c427b8fe3125e256c92a87b2868b0d1404e83250c02184c8948e5e868b2a8c0acc99d0e9a2272055c3290dc6426204ec6130c0202740ac82710156056404e8c93068a00ec19a86b10b4a168c35182e7010e0bf4017836701ee4e3a1a2c0ab02b2324c1a48345027d11d60f48bd2868b1844357859f0c0214941a28c1f185228cc31286b90cf2153c2a3885116e63064375849f21690d167d0927f26c9056604e813f090e0d1435186b105f2344c63289cf15fe0d6c0ac4345813a04fc358825f068a0c4c1ba86b1027e027423a8aef06cd02ae09f85a10b4a02ac39f93a082b31a1466e40ab8b4216949d0822502b1027609f85a10b4a1a8c3fa86e912c2179c342809d01560bd492b93a102b34e9410740ab8d621a8c17d81491925027609f85e702b21a8c3fa803f027e0cd475986e90d0a179c2f289610fde027413281251ed6239c05580e291cf0cd49d083111c59027601f86b10d460bec077809c8feb1fbc09f803f066a182430086a30bca179c37088e70d1601ec41384868fdf04fc4bf87ef0fe925fe35186830dd11fd609f86870d06332a3f7c03f07fe0cd435880df02a201ec10f93668e7f088439f47c78b42168c27783dc8e7f0adc1074475866a1ac415b82bb04be33f423a8312813b3dac30085a3214a027477044878d6216842d28315051e40a223ac6130d6218041388345056e0aec18b8cc1024a320a1a2c6130c0209c415b82bb19f9078e31f8643176d04fe5c2859f0b4204fc1a2856d2212399437386e3064a44a41f1840107ee0ff488d8475196e34346828cfb19e201240898c73027213447f78add0fde1fcc0f187c70eaa121c8414475827e167c2d08e6507fa0c9437186e72212167c5f18d0d19e213448624345868a03b439e4345827e167c2d08e650dce0d142008475027e16842cf91291cca0ff488d83f707c60c941a286e7170a30bc4bf8c3515ee187c31f8d0d196e33ec0f180ed18764184428880d0cda0ac439f907919511cfe09e838d22fe339426f8307190111d683c8474827f1ac4351873f01da04fa1a2c59f0b4201cc03885e8852b167c2d19160827f1cf42848b85052a1fd409f863f0e7a167c14a9109066a2e140f48be303d2188430886130c021ae41a2880b23de16b40ef83af04de0d249bd8851101a19ac23c843f08562d7a1a2c6210c221abc30986b10c0220bc427866b0cf211e41a4838f06b644841a7826f04e6325411580d720da3de428f8345087e11a44ec47f58e7a16840f48be8827f1cf409f850983d22fba09fc63f197e16842cf86e11992184c30086210cda20bc416880b1e9e1d0c28484010bd208ac137834926f61a342dd83e9027d142631f86210cda20b43a1882f101632fc3708cc9198a0fbc09fc13f0ada167c0f490610a121fd43d58323043647bc5f142958b42167c5c286090c221804351822f1c5e0a5420083f707fa100c23886e901da1cf421f81e916be2e4c23e8cf518ba115c6804c83836e320a660c6b10b421694107938a852b034c15f86b1052a0a441894c939982324a9d2c6090c260df40ac81ab054d4e86358936699ab337466a839119511cfe9d086e906260c5c20181ad0e7d4d9e18981ad062d2e1635780ed189629342a7853b26ce2e129d1c0ed06cd327e19286130c02327c137510b81ee442a716c6090c2638b467e53a18b3e168435182250dd24e7e20185e888b7196422d48d791ae22729cecaff149e040c5f75355a6aa36540cc8d24a6ab06549ce4fe587fe3f922e0cfc11eda17028d6d355230246b42a08bd0a73b067c69b53018a5228f27d0d1fd17dd3e461b782af1cc532e6016820b07b5262e1ba8fa10dce36741ba8fa102560b3c3b1898b04462fcc27a84f90d4a32e47b48171193a07547c883cd119e02bc0df846701be20a413891bd8bfe46f27c8c4f5097e46e427c4df58bfe4c026cec0171d9e026c879812b06ea0b3c7d6824500ce01b44c58fa104463e446ce90790a1a3bbc42a86a51b6e098491a85e89b3b00ec01f87ad0c7609c414881be9a7700f401d803f1b3a34ec0c88df4a73725b4299899c802f0dd494b82cf1f223e844c58223002e083c11f939b0c761eb29cdc067007600fc13885d3057d3ade2bf857d1d6d4c7681986b49d6717942f3807a9d63123c2374d759aea115c7584d799d723acc2288d78a3db019403085169f77195c028804b081e3eea34ac4070d293c6e7cf938526390ea632f820d07523c6a6f9d1e71dfa47b21aec35d26f5116e31782b71be61a2c052845a982b4e6c2ae856318294e6e600855917ed4e66026805109f54e5e31d8fb8a72b0b4435a4089814618bc0445393885e114c81c516f87260e34745469780a245ba2fbcff7048a197c1068fad03620aaa145c6970a390a1614585f705094e4632785aa8beb1b4c2fa4ff98c720d8c11f8ff90e194e3e19e8314a71b0d543d7538b862606cc18b538983f23f2c3a34d438322350a19dc563097617d47bf833b10b217dc38d52278976489a9c3cf831eda20ca9c2c3f307b91cae3958e3a8e8f1b543a3445f814a117a8d2c6c90df2184420f91a4a1631be48588524a70712dc36985f8a7031b4438d46cf8986131430286cea6ff106c0598476a49f0db42b186d30976)) (q (ReplayFast.packedGroup 6 0x25a002c0bf012a3224002913918dd025605f809501ca1aa464d81830156316c677851b0d5e18440ab85250c1233ac239845313fd1aa605f8aef0129056e3c48166815733bc05586010c22056c21f804b000a31bc45e8c89031a1dca055c04b000a31bc45e8c890a361804308815b087e1abc2929153015627b20adc0bf012a03962c28cf0817f33b40028c6f028231dc3e380bf02b6039435488e6817f135426f80be91cf04cc04a856d10f3046419ac7810fee141a0adc6af000a31bc0a087c718ee33b4308908d193630440038ce909be056c64485250306286c28d8cee82b733b40028c6f028231dc3e3810d1822001c67484df0296334464f908d19361aa40998045012a15b40ad833518b621e405e917e8f8f33b40028c6f028231dc09980950ada18443008ceb087e1f1c64d80cb11ce03c40ad8335195a316c0e38c55015645dc3c648e78d5e1f1c04a85970c02184421f8525104f1cdc3d647c78c02184421f800518de463c3d4c0ed0f5913de357804d00a213da3cbc04b1e111e5610b8322866b0014637819b0332336462a82ef066a0b9a09bc5450a8e2dc204ac6110d5e1804677851f012a322428d813718aa111c0c68a2913da15bc2b980ab19da46ac64d413799de0254644851b0c221abc28f800518de00f430085a10b4a168c09b804b010a454c01780ed087e03bc63b8c1f0f2a13ec1f98c908f2b2fc450d854717f104de0028c6f028202540028c6f223a06e204ac6110d5e147c677800518de1824078815b012a31541738087009a01449cc817b18ee11dc7c98c1f173e252a04ac00518de056c04a81370c2218042238c5b19de18246758473015615c42298b4a826f0014637815b18b602ec677813701be326c0cc88fb0eca26346414137800a31bc09b814d07fe18443008095088e056c62d80bb00fe33bc30484ab089611dc3e38c7701522dbc3c5875f039a326a3afc573033204bc0e3413799de001463786af19da04dc2b791d30282326c27a819914390a460a491b282b7012c45e413789aa136405fcce9000f16842d19384800b2edc66880bf1986239c0ad813718aa035c00380050c22180464a843f1901056e09b8c5501ae056a09bcbb7000e00140c28c890322326c3588d64817f001c00280bf033e315205fcbb719a200ec06c8137170a32ec0278221017e121c3af814319d601ec64a9074826f001c0028c9b0326097c66c40bf817e2edc668810105f632c41718007026e00d40278221090e447c06c803b0d460f8c485882700f502fe02380430521001e5db8cd10202087410d8cc305f632c2002c0bf19d62edc6688137000a31dc073879518aa1e5c0828007019a121c6614797976e334417182e11962099466c4795800a31dc07380bf19d62edc66881370b3e031c003810505b20b8c6438cb0800f039c0228ceb176e334409b80350b42168c3b687710eee1d541f183e719d245a41ee4005976e334409b80050f52001c65882e306451d862d285a300764942003c0bf19d61d7c01a8761176e334409b800718b6010c3a7898d000a1dc402685a50b4600fc4b082d9020a039400480e9005e3224043809718a9001e0028771009a2edc6688137000e32c401f910b191203a408282d912c1001e0028771017e33ac3af8761176e334409b803505c60414003800d0f291d7e06080cb18b606ac64d4005817e33ac3cb8005019a03046398cc30523316c65d8221052233f2002c0bf19d61d845db8cd1026e00d43aa804919d20fdc01a80bf19d61d845db8cd1026e1d540218c5b009233a4002875f0fc216842d183db0f8e112c6768cef0aea122421180970ee7454c62a476187c60fbc1f38aff19d902fe5db8cd1026e040401a86b10d46327c3b08c8901d21dcc16c82fd020a0bec3b88cc3132a316c02180bf0eaa0e5464d8cf101be162c0e6815102861aa24cacbb702021ac4351877305fa0bec6618cd1072a0e244ca8c9a8ee71d8464480e9176e334409b8cb7020a1dcc3d58c9f064532de5db8cd105c6258465847618ec2326c06f8c9502b51d865db8cd1026e04043b080c9018602f46618c5518b60bec01d825f0096442c6328cef18ee307c81a4761976e334409b80350b4216941c8838b072a33646708cc304b2097c1478cb118aa32ec17181d10ec2446264fc59f0b42084410e8cc30d0e10042f44c8381b603546418c54992b162c6784c8398b601fc04b4c818312067c644903d18a931ce67580cd018e330c62a825f04b633648008cb091d7135441846a987c61ac435485a10d4633b41f48c1111d5317606581c6983f13542d085a309ba138c6768b3719d12ede3718cf0970b07e418e93a083cb0c8c9a181e49217167c2d083e312152bfe3e38ce885f71ac4351825905f6407a577c58919e126560d78ce0921708bc34285e891f701fc2d085a32282455c675844b08ae465c67448eb997a33a2473c395193523667728f828e7f012c02782aa8c271cfc02786090c260de47f3873f8d621cfa45ec03d0b4a168c04680f1005d1fd63fa8a19149e14fc51e47f58fea4ad45ee47f58a8e1fbe2a08bee8e9b343c55a473f827e3f221a2c8eb18c504fe0b681711ed5027609f809d0e6a33e20add07902b502ae62a842f19d502761a2803b154602ac04e832506cd02ae1a2813f0e7e036415b80aa8e7f327c04e44719216) (ReplayFast.packedGroup 6 0x217443a8f9d0da60db4441c955131623d23ecc61f00760104375880d18da19ac908890e8f87026c43d862700d2019c01e803b007e010411d863911ba439413883490e6e1b8437182ad039a36b40ac806900ce00f401d806b00da06fc44187c311da19043ec889091db3e7442e8861101a1d2c1ce81c51122187c33647c380d601a4033806d037e00f401f838b0f85220e01e803b0fb2220a43dc87b1236233243dc62702b201a4033803d007600fc035806d1236252411d864112a6261c46e887b0c720d2444488ed04e2040c1b682ad037e3e7442c88611daa1d2c7e9839d02fe348a4a9c1590c8201a4033806b00da418431088511092203476181bf1f823e744a9898092d339a42168d40923700fc020891a90eb01ac034806700da06fc0ac8fc10e26263c32085d3132d189e313894110ea0c3446286bd00d601a4033806d037e056411d809b127e190431086772166214442486d1101a3b0c49e895f92a63e7243ac30d118a0d241a98ecf11bd189e035806900ce01b40df8159007600fc4af887511fe189c11d809b0c7221ec138893f11be0ab4320836d215e3e7243ac94d23aa24dc49a852f10e9257e318893a92b70ab46db49598a9e21d24a9c3691f89253631b803b0082104c223494b848a4de24a4c09b130924b66f582e51c0524961a7930e82b348ec4a28159113b227431c90e50e6e15044be491b8d8e3b32484cd1f1b1a05fc6c048fd91da18c447a487b86c6237204ac07f0176025405341bfa47606fc03d887b128a23f443d81bf00f6242448d89350ac624c248dc37d00322492484c8fd016a06fc03d914d229e3bdc76f894891fb21ec0df807b11fa414c0df807b00320df4484812b11ae3d1448283da921323f443d81bf00f6244c2b3893091fb21ec0df807b2476251243dc37d037e01ec00c923b10f604ac48488d7129624141ed8f4511fa24b44be855712d923f647e895f0abe246a4a5c50d11ad25266ce817a921306fc03d887b1b3a45348a780b51dee3b7c0bd4905841a414247ec5590aca247a46bc12b09ea2154359925c90f706fc03d803b008248ec46b887b129223f494d895b120a24b44b6855b26d625f2482c03b00824a6c2ae856712364dac48f48fd922215742b18567121224149a288fc929306fc03d88d710f60df400c923b129224442b18567120a23f4492d2db124a0f724a4c1bf00f6254c00c894923b217a24a4c37d037e01ec00c840f12dd21ee1be80192476240c4a5801910f6103c78d487b807601044ad8949082621ec22386370a9a255248bc9590076010494d895b122e25242af936b1299254e46b81bf00f625a44a9890292d306fc03d88d706fa00644b485671296006401f80410d8e16dc30286331e3623f24b4d23b1222254e3198c9a91af0df40df807b0032254c4b488d7083225be78d8925841a249246bc63111ae15244aa48d780320f648ec8423007a48ec4b7892d13260f242ed84ad133211f46e0830d11ad25be31885670a9224a24adc95b0ac61584496495b92b625624b4c96f0c6248ec9cd86310ac615244b44c9b8d8e48d24b7c5311291256e2b2891692a706fc03d8953013617a24a9c37d0032252e10691d9124b08ec8e6491d8e6e4392365c6c9058e1eda318c6cb0c61246636482c72591237611d863909d506fe91d804b00a206fc48c892f1dfe0df446e491980a248ec0df804f06fa3d444ad856112de237428f88e3809e0134359831a91bb013c02586190c1a0aaa0dfc0511d7a013c025804d1936327c1be82a1037e43fc15681c311c6249448c8563123a05d44398cad11b9238e0e185670aca254c4a5817510fa238c656c34d06da236264fc051009e013427d86b306fa0c6a64dc051009e012c33291b5221d325611283f70b8e17a2152c57f054932461f8930c85af05b416b8fc8991301d40389178990f1bd437d83669907275464189db0d8a321629f89e299071b244dd86c506ce278c4ea8359190a278483088511f96321c4f281e9174e3a8464189d313be20f44eb4c87990a278436489bb0d8a278c83088491d8627543528c8713ae14cc6c889d91dba274a643c6a521e9321664289d3092e1b1c4ee86c913761b144f183592692279433c88491d861cec4ea8e9d1906275c2b186d313b24b1493289a299071b243528c82990b1b1c4ee86c913761b144f183592692279433c88491d861cec4ea86a51b22275c641c50d09e613d474d8cd71a264aa2640c9e318ff14cc4ea4c7d98fa3abc2288eac98fb115c2298eaa98f3147c3d64c178c221abc28f8797a35a460460b45a3807616942d1879698df1844300844680ab014c02a8c6e98ef16842d19196917b100445e4c6f98de0462639c39f079531be3be87d30795318e34184b098b703a479c4c5582fe1e3a3a7c74f131a31460bf9134983f05f4074905a97e3167c2d0897f0bd12ede5238a130a6628b25d0ca0b14260f244fd4b85a6b24c8257fc0eb03cd2bbe1b689de932b08c4796490b88ca171214ac12d2069001614a800491f7146c271903091cf167c2d086a30b16127c2c38e650dd122f62cf85a1117923561f491b6917b1a1c71747c78c4a1ae416e4773990a0634628476180c20732354c587235503de46a8ba081cb31fc05fc0bf09b2137463c40bf99ee138c63e40ab809a03dc3b0409798c6067c6284095a06e))) (q (q (ReplayFast.packedGroup 6 0x11f4033803e850300ec2188d50807f01b440d8423095a004c05b8856807b00f401884eb132e153c448403d80ce01b4018881b084612b440b8013013602dc01f847d007a32cc65a8d5d05020e0471e42818c4609f41408fa30ca220aa01ec03110da026c033803d00d60afc1578da490db1664018809b00ce01ac171886d057e0abc72a486d8062026c033806b057e0abc3718e6c90af00ec0208d6d0862345240dd1d1102f0054018899909d6267404d88bb0b321c865a090608e331cc45d3467b86ce48f2018c0310b3313ac2cc88d2806313ac00a8031133a1cbc3904031808213ac00a809b0076467c04e88bb128a1524488862d00621cec465897d109214a477d896d1fc6104c47c8f230cf6110a383c7290e4513ae27587290136019c01d803f00d60e046f88725057e17fc40d46319b12067c69644eb802a251400a889c89c331f46b68d6f089e35aa1afc6c5136101a632b8497102d005e1b8823510ad005604d806700d613ac15f87070c620054327806900da0dbc38c82af002e08d41af923d069240ac1ce839910da233444481c509c21cdc4b9486d802a1c6404d806700d613ac15f8017046a0dbc327923d06921c5441588698c3e486200bc30d002a1c64157836f0136019c03584eb057e1c1c3278017007e48f46f7834910d223f4436861f21461f041ce8399038a138439b88e890d3005438c82af06de026c033806b09d60afc383803d007622fc43488831b5235047c88185067a377a441c06900ce00f401d8737039a1efc19e8d7c8e33026c033806b09d60afc383803f0e3237bc47947198e0e18c42758985002a193c18688d11fc61ecc7e686eb10c224fc636890d129a47544b3871912ed219630f836f0c9e46747b18f828e0f2194275809b00ce00fc0358883057e1c1c7184883802e13ac4cb82af0029219600b84eb132e00541578707002e13ac4cb80150136019c01e806b057e0dbc6d4830d11a60b94171839912361f044c3880d0c3e232240ac1851bbd1c1e00b84eb132e005404d806700d60afc15787071282010401e8da30dc2132c6d34707802e1c1c18688d302062502383c017112d1bfe2178e668d430b0c81244eb89d6132491e862f0d0a00c2264c62b0d8a1322275c015002e0d2487c862f00621cec4bc84eb061a234c16190250da2174c4c744eb802a0dbc1a48017007600fc47a823f04e2225c15681c5073a1eec76192b90da6220a270c03d03860e5469d82e31b51132639a8706802b0c3400a435f8136019c0358365057e48f200ac017013622dc450835f116a18ac00a84e110c9005604d835f116a228400b88b7007a005445487350dfe36d200ac09b002e22dc1b188a90136019c036806b00d21324451835f116a228400b88b70c6222c401e80150026010408187351b7e0ecc452894d115e05ec0b08d8486bf026c1af88a889c3026c1a4835109d608fc451435f8136019c0358669057e005c45b86311162187c320803b007e010431c8def247a09c445184e1069208cc30c8715102a20ac63693091e32229200bc35f0cd2005c45586a08dff040c43246a18dfe005c1af8621118222cc46f86a1082614cc47246a1802e18ec35042758c7600ec01f804104e92306186859980d2019c035806d118a15342cc427584ea111a459c3530b511bfe04d86ff061a228237fc09b11460d7c8c588491df60b0c1a980170c7619a4033803b007e01ac459833304661bfa459c09b09c122ae04d8067007600fc035863b047e1bfe15f8270802f22ac1b786ff06be026c18688b31182237442c8f5f0da6005c48148dda19e0d7a459c54912b122ae04d88aa8dff026c37f88ab914a152445446ff86be188437f887b869e16a61b888ec86bf22cc186835f0c5221ec2d488ab11e223741a7901091bb18bc46e834909d608fc1ac88be91bb21ec47888ab0c9e16a41af86290cee3a1442486d31262262c46e48f18d7a2312455c87b013622a22d4c87b11550d7e43d835f116623fc2d488ab81360dbc45445a98b5218942ed893a8b53231401d803f0d7a23c445588590e8619dc1a482750b5123c637e809b0da21c8439d88a9126e24f47be852d0b42194c46f91e512691c86317803086bf21ec459803f008218bc843891906920d7c390862512751c8604d88a912761c8446f48ed846a4e42459c87b127d22ae04d803b00824ae47ae88a50c9a4a6c453487b90f622ac18688cb10923b0c04d84e11f0623742e988b291bb3b0c04d84e11f06193c46e8235069e1c5246ec5d311e122ae04d803b00820c3446588491d86237445588a72536152445248ab8136364400b88aa9197176c37e862f00621cec46583590cf214fc4b848cb8a7e232a46ec64f0e1e36741b792c51f3a1b4c48b8549120521ee2a6889090eb04ac18c47d990ba1f0e40693088c4f13bc28b409b861a026a0accfe11f39026e43d87c30c4a189c35f85a70a921f641ac867710a221244068ec302b201a4033806b00da08ec04d85e910ea18ec4868641037e257a43ac09b0476189c0ac803b007e09c415688c910ea2432464c6410cd921d601d80410882111c20984790ce614cc4b347d98c4e00ec02088c10c76111c209853311911f0e313806900ce01ac03687c311a618e42cc90e50e6e150446547c3813621ec313815900d2019c035806d0f86265c32081bf0fb2) (ReplayFast.packedGroup 6 0x34403d4225809e089403d4c698d8a1c2262dc499092a01ea628cc510ab2157456f4c5195ce158c5704ae595ee2bb42aa8ae496cb158c2b289fc951b2a346998e0d033a363a546cb6503262a325cfc48508f6281239fca3913de11f450046f18d7e16ba303c6070bfe1cfa07bcb9f01ee1bc460c4c3f8d920b241b08dd097e30d443504ba79c6e39d41718db096cb350c6d84b41846a0dc419b4af9901a4c6a199c2c306960cca552c2ad02b12a8e163832505f92a366c781971a4129e636182c3270529d603b8ef0945708ac11882fc8c333c6c1be8619136f23d410391cc906707e44194243841a090a4cec36d1eba3b5c7e949998c8e1904552422d847a4642114c22d045209b24cbc439077121e6099887891430d4c4504993897a4be24c7c729174d261e07581668d8f167c36386b492ef1b44369898b130e302c510837512ed261e36986d1131608fc5109279130314ec5fa497d863a07e49c54977859e2fcc36289351dc6092c5fa852f0a722ffc8ea8b648fd70b1c17c4247829a40fa121c65d0b960f4c05a837d0556091c1218941005e049492e47db86e23f62272c9770fd61f6c1e484e492ef156442f87170ab2217c7ce86d30ab2217c99f852d130215b44bb8be50c9a25f42978a051f32288a4bec56d0ab2217c4bb933f0a5a26045f2864d0c9e1b4c4be498587e611948d049818ab2217c703898088b7115422d4981930243e42ac885f12ee174c5da49818ba6260487c855910be236c38b4981a1f2156442f89770ba626449ab855910be3dc24beca75125e2a324bcc37d134d25de323938092df0dac4b74973869e1914157862121461ecc428931712e31a4c9bd496f869e49ca4b6c21f1e2125a60b08a088f270e743c981fa925f19749308f8107ae04ac105937f120613ea411c5570ab215b45cf892f14f20df40958ebd041a197c7d683d5128202c441149678c8e128a24dc73b0936254a4b2c325058e07d418b814105f9258e0e481cb00f5257e41e8f6d1b212566398906892ab18ec37c8413200624c2009c0131fc9184e0098612827f004c09f495380263aca4a8c01323491a5e0098696929f004c98e494d802637ca4a5c0131e1525260098f04928b004c99543b780260eda4a0c013206524fe0098efc927b004c8f5493b802644ca49bc013187d24d60098aa29263004c7d34929802626da493c0131f61247e0098fda9237004c4b2491980264512125c0130495245e009894e9227004c85345278026149a488c0131de9243e0098f0e921b004c805490380263272426c0131099214e0098852919f004c467483b802620ea47fc0131fe123f600989629053004c41448478026211a47cc0131d8123d60098f8691e7004c7b9484580262112478c0131e3923b60098f14805f004c017407b802601ea37fc8ed08621bfa476cd3f085634f2474c33d06cd20de286901b1f3606cc0d6935f106d080e00982029043072441048e79ea64dea331c6630cb6083a472c01307fe3f3a08bc131022d074636481d0914b0fbc452475f81861d7a46ac04911a90cee369833a8de315b451540478de24d2a01bc047006d237e93f91fc91bb1b248ff48bb8c3e22ea40bc17d102d234e355830c85d711f417548d18df63b2a466c40117e104de29781369197100447345a58b4a4e521aec6bd06b91a76327869c8927103c24948c58a7e4d42082c12d020923061f28c7284270dcc4a541fd842607f2179c0bd05e5029e05d80a681ff0b4c07f42f98d920be20e8c2c7195d00de0e88036917f183497548bb8c7e4672440c8811e3d22de3648950916b1bc493748b38df2478202dc03900b522c60278c68915f004c201822f12c522ae8a085790f4d04160738104874f0e9c8b048a98d92440a453c12d01ce138c3a99104914b15d401e48a39c2a0e2c73c48a18e863b54161909f0be20cca44ec6d325e1225e31b8f2082ef004c0bb8d0e91231b14386488980a2013425e84fa910715ec711486d9d8a104c6fb863b1e490bf636482fc90af2be428348358fb620d2272c64d0abe12ec20584e50af611623f1c0130fc5206e271878e8e9f00cc3a74817817a316a3a9c7690fa602a400583ca8db300cc05d87408cf716ec3a984588ca3004c8cd82311d8d166618c8f59062913ae36c80fc89c3030c628430d829a419217fc643101a11f433542eb880e190c22c42cd841a47341d4428f80261434101812b254e235a140c027005605ea13ac09b1c3a0e24705409b872a4cb2036c0d5209d01ae31d8241013e09c2033c6c9059a0bfa020c133023100fe009822f00f500f609c84dd0a0e3fa4418403b862a0a3c18b4031802601347fa4019830a44fa00ac7310e45004e18680310026005400c890c802b0054009859909d61c8448780198136019c0358031057e13ac455867a802b026c018801309d62294455836704e9004e00c881b0136004c4538031124e191427589290c52166400a9061055e2144406866f090a247c0f48912803300c404d8067007601040358019007a0afc4b4403d9036004c018892701360abc45340199036004c01889270136229c15780670062026c03582bf103600c4033806d084612b47364013902e0bac04d8031007a22d423e806700da206c21184ad002602dc01d801900820f6c2708281007e115c2188d52807f026c018803d116a)) (q (ReplayFast.packedGroup 6 0x79249dc6f9127532164ea8c8513b523be4778e729b1b095c2304d8986ca3fea534c5450a5e29a26c3c16b0f2d34a623784ef0381254606f84b086bf0d7c3708e170c0a479c96684bd111243944a8836686bf1b841af427584ea34a47314d3b8dea0d8c69d4d8381f63d526c0c52f0a8a15045a94d3b9a7605ea548ca910a5e150453e4a91952214d453f4d7b9af63604504855913fd36062ab855f1465317e0ca8c5e9af728f450085651451261e04189869af32a142ae8a7a98bb15fc62e4d65a07a4d521afc35f0f2d354e20791929a9f35946b6854d0a762e2a409c8130b5d348e30f937c871b38241c78e1284d309a472b8e7d071a38225b2cd2316ca27fc2b38a1a9a47289c51985611411330e7af8f63119132b69cb915292bb25746a7842b1aa5257621784311d5d038e071895c85670ad4159807a904732b451e8823144d32b66568823198534166bc8d231a0a063c6bd4d799a4634146c64d279a4e37640c48d929a4f060c0ca8d829a3333ec18686030c2a10fa68bcd171a32349c0cf8d7a9a3306340c48d189aeb1b4c35040f181e205ea64ccc99211935ce6858e00998b33146ba8d789adf1a9c18b4d3f86ce099417e4d3d9a7a34fc6ca4d3d832a34f22dbc1ed0b6d35b66b28d6b972214d45d24d6593f6281c29989fe9abb03040668d62818b03140638e6c936326c41b34d558c42188c4fb4d519aaa40124aec95d00f5350e37090689a7f066c6da4d3d834238520c8c1911a8134ee07680fc9a47068468281891ba932fe6918cbf0306361269bcb85141534ce0be81931bc134b631d82570c3534a6700838b1cb1323665481831919345e0ca81830332345a691c195197f32fc6ed4185830a061c6a34c758c7609ca584cb0918ea38041c88e58807f036401f4d219b52134c7344d1f87fe12ca68dcfb702cd345615782889a23176403d4d0b9b5205f46ef4d0783ea2a8a682c1950336060c6c04d038b8e0c5a680c6b3062d33fe2078637088908be0cd822e99fb063c0d18d268c6318c40cc81951a3533ee3008611087d33e61c48dfa99ef08f44a64cf5847a211238ec71d1e1933c68f3915492130534821874c8cc7343c3d6442983aa198a127c261049d109e213842912124a546bd4cef86b2278a117c199030634a2069c22f01a533b679e88f483b3089c0ec8301062533ae12882630c3533a68c980a299c718147834ce18bfe4b625cfcce1173e06840d18d1899c3066c0ca81991a3d2e7e698819f1b191cfe334873f173e12044f34cd987ea0f7a133c25304cd331e31d8444997312343b6426984d20e241ca8e1a84d339841c58dfe83c719040f1425584d20952653c6052445318691d83810b311e4e1578792925b24b46c38d8b05be363262fcc6118bd32863108eed1915307e09a8c1e99171af49bd4ab98cd24b3c2408ab8816f033c04280b698f711bc20b83dc98c30e541c68daa98bf36841c58d9e98a3013c110807a925b24b417082e31bd9034e02580d29847013c03d46739ab21cf22a8c51b0aa119c602580cf00f517ae33985eb0ce12cce2bf8e6c902f358c7008da9102e377a596c6030c2a1112584c2ad161231d258ac65f24c12c261c98ff295cb10e48a1496980a20fc403d48f181d633fa05bd23b016d23ae04181668def036c259422384461bdc6508571194d208e2ae855514651bde2b9857f1a051ab66288ae48c171ddc475851684fb20c47f590468447088c2b8827d044615b4356860b0af6342a356c6f90c2a180c37a91648c17054481f448d8eee449a13ec12b044609f435586e109e90a9e41881870ef20a543c2835302d109f62b88d10844715b468182230aba1564153812b04f90a9e68186f90dee185430586fb01ee31847cf8473150e06bc246427d8d5613d43708d068447340c37c86f70d5a185430586fb04462cb45998557162a04ac236847304fa0f3418a831b01a20a9a111cd030dee088c671827d0352322c411855712d1208e1118ce30ada340c13e81ad18f62c2426a81a9191603ac08e87790f0a06bc62f80830df21bdc37a8c290a8e059a13ec6150c1606bc23942238d5a1854305836904fa11b423980d103560c5418d814f044623b2153c14f11e109f6681856d16121ab41b48bf30df21bdc35586170c163d540958f8f029e13ec27a822307ea1a5c47e8cb901a2331c153820f18be09f42dc882318451dae22891230ed6230266bc0c70e820ae45b7875d22b211ec04c42159c96085472c42e585c20b947194cd1828e1a5a213c429032e109a484c18703163462214c4291211212e781884a914f0f9c22788a6998b35e4229844f1ae5205640a8d409987156450d4cc1834634da65fc1891b29234630988d0997b23cc7b04cbb8b2216343f1c14f01be1f8a65bc59f0c6a186a009c04b002532d609880e705c2042243cc0eb07de21e2631c0db07f2456a256c40118c50a4e0708687080212b2126c1d50526013c1fe85b5049a23cc8a34cb381ce31c2658c1510a2d1d463768750913b0b0c1a586bd113932be8eb924e8f270dac1a58792883b107420f894089cf3f5c1cd812f027a139a41ccc5b0b250cee0b0833a8fcb0f2441c87e51e8d32b650e85631451327e5448563152132769bf802e965b2cb42aa8b32928b47cc4a240d381a601ea64dd37302f531f6026804f063131ce87f81c10376) (q (ReplayFast.packedGroup 6 0x4540dd8369071a1b9c477438d941e287425b884b0dca0e341b289c71ff21b0c75589da811723e4774884b0726257471a8f0301163624634495da0fa3c0c4258ab51bd232fc07b824722e2354a1c9c73d01da1cf437a88f91dd23c0c425830d011635f469380f7081e30521c6c3930719022e6be8d171a4e028c0458c1491f33ba48f688f90d8a24a477690d91e06347c4f78521098636bc93485231d8e396c4ae4eed91f23ba442591ed1e061b1437c8929061a323668b8e5b0a4524a63578eec91f33ba48f68c8d147a28745078a391476190436986210d764d6c4ed892911f20da49ae4c8d8e7a3ba44258cbf191a234c2904ee99dfa3ba487c87969dd33bf40ab81751dd228f4782c9db0f9a3bd687c8a3a9dd33bf487c8efd109647b478191391e0a24840ba86e10806145c0a98b091dd2176c35984c3185634fc77a4ee982ea1be47744f0582ea40f44a68b9f06ce18bc11e92749dfb44e40ab884b1dfa327c51e8a1d141e28e43698d6513b605d44118a290a6227bc31b8e3511221b9419e82689acb19044ce89c712720d943728f66993f3bf4781884b0dc238d46b24c1581ee327c60a4d65a272359264fc2af25de327a77fcefd22723c0c42586e125da359277ecefd147a28745078a3b1472190436985330c421aec514935b02ea276a77ec79710963c0c89c873d1aca05d42098d3d26aa147c35986e71a7d3bde2e983c9146d1f363e68e4a9243027449089169be737cc8a94ef5882644c2772cb291dca2cf2778c59d17661e643688c049ddb1ac448b90b0895f12bc9274ee99d660d9a765cecb177d3b962b38b109dc315345ec441d8a4a10748584e77987230042b38baa9cb71be4302860d0826394a1c9c3931cee0e5472d4ebf9d7e12a263ecc7d1b3d3b3610b821d1c913afe95190628bbf01dc03784b08bbb177c2ee807a9caf238c4674e0d87f23afa701c3f9235d36861de8da11d7d31ee766865708e6174c63d4d6f8ba6480a67ccd6f0dd10e4e1c983911cad261e448873c87070e0c7068cf91c050e1e8b78e5d070e398a3c4c9870f12405267ac6f9083233d472f4ec79d8e28f260acc151871327e64f8aa09daf460c51440f1810e03c2766c3f708dd3b2e0818ae09d8f28742b38a009bab4b9c3894d319a6206346ea45b78c6a16da6ccc1eb0fd535860cc8e1485c30b8416f8d988d131a246b04e1988164352660c19b198137fe70c8dfe8fb31f6499f4ec181b640f275dc20d06313ace36490449c3315bc2b98e1895ab1aec35c86bd15a91236246878a9277196449d45b197ce2e042d88c3c907f20fc35186010e1a1e5c41f8d0d922e343a654cd0d0afa32a2756c64125c6147241fce29107d3aae161834b24cd38a636290ee9bff386c2be8ea6907f1e5c7028dff107e1cf43cb8ead1c5238543fa8e9b1d660db475d88591d5628742a68bbe9d573a2c3698eab25ce3d7275dced50e8621040c18a39141e3ade35d937a9d5749a474e81b31d553ab66018b3b187630dc51d86d306da39ec3208f5d1c2a21640c18ed5133a496457a8a9f1c5b47d44a64e299cf64ac26ffc83f0e7a388241fc7971c0a20fa6fcc6bb141d218e35d90b2907f37fc6fc8797129a08f4756886316522cf459d8b110ace3a744ed854f0a9a20fa431c7971bfe37e443187f5129a08f4756918708261a7c2918e2b02ae153471692d30ace2872431c797129a08f47568dff1bf2300c61d8bad06da218c51d8e8904ba384c42c81831daa38a2759c9db1d5f153458d4e4b8bb628d2715c9231c9538a692c92c29bff37e4968488386622eca195c32d06550e361c68dfe8ae315c44414e2780ee4c7a6fcc7971bf238160ba88f89bfb08f40174df99c560e167598eae870737f41c283831bf137f6702838f1bf9389675b8e290af63892441cec11106389a756c6f91f5138ae3cb8e2b0c5e253486d81eb1d7538ae209851f0d661be44a6815d1d7538867568e2a8ae315bc2b985711c413b062be857f1d6905760f5815c9d77249464285470a820d5c56d483f8cd2384c74c883f0d063a523fdc40b0ff64bda715ce2b0afa3aea759c56f0ae638426e0c5e51b813abe709857d1d313ab62b785731c511e9e05e87a720293aae26e8dce9cf70d3c1a68a3a9ceb4a7c9558b3a9ccf2c4c23d8b0c9c8336ec73e82e31c81397e3178f8a8cb73c34095865b18c137a66f481831c55315e00284310856315a72ac12b2489392e2d48a7e9c7b4a8457a4e3796720db461c4ccb8dce332a6cdcfcd1b3538ce025805108dd0aee15d82bd00f538b62a68a009c471af45694e0b8dde1b4473d8fc09c131964056c0ad1e6d381e31485a89bf70db44e94df38dc21e7a6f7c36b262d0cae195807a9bdb0df409590a09bd74aec5ec4dd98a8214bc5e74dd19dae1f6a6e0c5db2362254a208c411088936fe1e8802e882310449244db189f61acc9c581b8814f0dbc8938ee9014d31ce0958c72902b20546d44da7810622aa04dc09b1b4d06460c88da89b4f39641c58e629b4b03ac6384da3800a0ebc83f8c6f09513686319922e9b3f250418a4d9d817a071a455c0cb1155239e32088e698ab030c62a4d938c424c6a36cc0430db11f361a787cc993304b4847499781ae3262248c3f9132d10a632b8490843f087c21449278c8a428a33dc37d124d1926324867a8e9f030c3a741e58436) (ReplayFast.packedGroup 6 0x5e619490f302f1092e1ba893521d2238c125443f94fe2d5458f8b8c865305e4940879685b73a6c6e784dd1d3905e619490f909b62c6c59784db065205e41ab8b6d156505e61948b6d09b62c6c55981030d860ca431c80ed16722cf43628b29096e1b4c37a926d02f2152c4488b0705b629841be90931dca36ea16dc4131ebe21843a5885d101a3cfc42d86410dde0abc1cc839d063a060c46485eb0be217b430f8479050e2ecc59a843f251a07e416082db0b6a097c9c58ddc82f318e40768b3d16521b4c377836902f208ec7fe82cd1dca2c4464689df0792216c3cc85c10fce0b0427444db89b62f7434a892089b70ca487c86950eae0ca434a8b6d069a37ac36684da8eaf4adc5df46cd86da19043698f5f133a21640b0871b17911a5619490f90d2a2f741948c390d9a301425b809d0de61bd45b68af705861b0c52a8aa1260e424c61a8baf0b3a1b5492a875694ab0b0c3798fe326fa1ec430f8ef1185e173c61a46cd97ba152c5bc46958d2a43e4194469586521b3434a8c01177e19041a68a5506da4c1c5b68cbf15c2267416186c302ae17e425a8ee694ab1b14600836d069a1bd45b180ed0c7208ec7fe8b97095211f452a836506fa3a1a52ac36d1d960df49368db88d2b1b34194869506da1b4c0768f170c7a3d7442c8b6d0dea424c9838a550e362bc44af8ac894ab2e344af8bd692930b0c361836d27050bfe31182fe8d2b0ca431c80ed0d9a08ec7fe837d07521a54192836503a11a561b692e70da63d7442c86950e3625245ec469595e22afc9678695159125265aa8b8d17ae11f434a471b896e354a366c329182a05e43668c0115120abc1a682350e2a20ac336861f17fa173c5b68cbf17e22b82366c6d302f2305419486cd1eba216438d8a7f096e354c5b68a548e371b4c60a81791eba216476a834d24862d02366c6d302f2305419486cd0e36217442c86eb129229fc53584b71aa629541b282c7064a39146368a9892932db40bc8af28d9b159c3698179182a0ca44a48a7f14e612dc3668f5d14aa354c42c49498652159c369817915ce2bcc366c41901da1bd41b282c7064a1b347d58e45098a0504797831700c229d44a4910695e71b4c5f88af3153a2afa573ce7716962a761578623198526de1218618909705849134833936231a2356c37d047626dc97744db95c22b9c3568cae8653212c19484db180630ec5ed84b70da62a741be85d31866191c1b68f5d10ba21647e58d5315ea20cc4d34a9d8da62a7c1b892b910ba1bac7e585db0ba630b46198c6d12be08645bb8bad08530f0421444db8fea2a741aa837d09b52a7654e8329011635848508f4b009a04844a986851c11358619485d3197e0db45ff83551ac215344914d619eca3a14161864715e12a761aa84db8a9a38aa194c08b06522a7459e837d187230ec310836915423df426d8af6953b212c960832906d22a7461b8c030da63d7c42c8ed501160df41b484db1c792a766b0835506520df4600808b09b62a726b0c35506520da431085a906fa2a2485686d326ee2122454c0b50f69136e39e8f4a89af12dc82643298e7a4b046b0808b1e960d9c74e8e8b1d36336c71b8329180a2cf461d8af709ae136c3108ba886534b040458f4b06ce3a2c0bc8cdf19ba22a4194810f1b6a0db4559810316352ea635e87509153022c7a586e90d4e0c4c3b18ba9022622a42fe8af497532ea45ffc6bb1c452ea63208cbf0c424dec8598851109e3f2c40688c926120ab423c92dd1dca2ea45ff8b97089e122a5d4c567171a2b2496a8ba89ac34b0439e8d61064a0d9c7458e9d02f22c5412191d923ce03da6b0c73d01161ba436483671d16491c0bc4a9d98722ce454e8d7515e5109e1b384269aa71b0c7554d279ff60d9c6824d1f8cb20adc8fb4cd19b6a38540be8de0997f1b4c3688bfe993f0dc46e881fa991b37547e086d317fd30662888e00871b02d41c64c158c823efa102c2052121248629a8c1890972c6c2a68b3a86070db41818f9c872742841b3438d8cca0acc79b42ed9ac2351a045cd43109613f404582ed071a28744118a2907263c0c83e8a0f0a6628ec87c8a3d0da628e415f86411dd6128c08a8f1287270e3450e82ed1452055c5079139072614cc77a4393947a1b4c51c853314761b146b290ef06c6276a1c6c08b10960e34781907d072643e415f8eeb0282345c12f8d0487270e3487c8c9e871b1e5c176c38d05da283c1c984fd24d2287451e86d31d8e28046c8885b0fce3bdc7a3438d85da28f41c9815702ea3c12176cf0310960bb42908d0f11a60e3233ec1bd060e06e2176c39321f244e44908f0323da0e4c37c808b1096479c1768b9f04a240f472d85db0cfa30ac8c942ed929a05d41b3895d05da2a8a4aec367059607ac17e43938116212c27e8393147a287451c86d31e0641f450782bf096e2574775811519a24b6c7638e9f1ba92576507864102ae05d489c89db1aca28ec31088ef8d764d6a1c9c08b10963bfc781907d057e3bac0a0838c8117212c774808b072623e42018517028e054c0dc895d104623ba4aec4030a2e05346938d171be603da47cc7350f2d0e4e774884b0dc2100c28b8153072623bc9348ec68727100c28b814d1e060e366878c8c81173ba442584fd11f2022c51e8a1d141e28e44118a290c821b4c29987131476216c42c87e71f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb44c886f917ce29e457d86c9064a0b1c49486b503ca30f468389650bc61b3c7978f27196e1d8c14d866683cb0db45f38a7915f63644430874b10b61f9c3698567096e139c2f9899110ba1bac2d3861f0d7e0a249c18aa7058a0df48fa8e7d126207942d847cd869a0db45da8b9114f22b34804938703f2269c4b2837d1762219469a445f8412117c4ef895f14d5117e104845f0f9a14ec52a47cd86aa1b4c0f186210a7616a43e6837d102242840a08d071a9e159c85986bb0d722f2a3e6c6d314fa218c538445f88be0d5449085670a9a4b4c2a7897288bf078c22f4677a1b22d1a22fc3550c4216a4369845f0ace364485988590d761ae43a190ad06fa479c1f0836d25a63a24751815706ce0f2486c923717bd117e31086d308be23bc48a836d1c5a1f3222fc36d0ead082609f820908be19dc5fd8c0f0a662f1a33bc67714eb2fe429a8bc48cef19dc539c53b17ed19de33b853b164d19de31083550b5229cc320862106fa08342e789a715aa19dc428880d181208cc8114a738a762a1a22fc45f14af303c3d7c54d178d117e22f8c0d178a2cac4ab8b9d069a0db452b87af16d1295e3268623204e08cc11a8a8f0b9e0df49078c07055a487a22fc45f12f315345e148d18466302222fc45f0ac11ebe762893121b21ebc359820b0dc64e2a2b0c54d162d117e1ad86410c4216a41b685ab11a208cc346937b10a2203460482ff8a9a29ea104c13f05fe4c541048bbb168a312c32189791852158420587a50ffa200422a8fcd24be2abc32f837d1d7a083411d83c108be0aaa4bcc209133e2fbc0f4854b0f5e2e1a104c209125715345924209841222e248bc53b184d22e629d88698a9a2f4a104c209109f15345f647af9d8a436449886b304164e2c3738cba8413153c34d886d0a9a251c4988209150a4cf42e78be28d3715345af444d8a9a2e4a17fc7af05fd0cde598853516450bfe369833711ee2c4c5a18b230c9a159c389885d101a14d459882ff161a24c4436820914c6173c22642098cbe08242e5444d90d22cfa19bc6d3066e0d341b68d6b04ba217442c8f7b1daa1e9434d8bd1184a1c6c57585cf183a187c1448a95041a25e219bc34d066e2ee45f58d9110ba216476a844d17063b1486c84c302ae49648ec8aaa889b1bac2e78c6d18810cde1b6834d0da619047af88591daa113448b884f21b221b40ab899d24b20cdc1198ebd14ae22e449881eb23d1245e369836d1ebe0bfc42e484f8da60db47af885d0df216845ae84b714f22b0c364884f14da197c11d921b16fa1afc2fc82c1122e1ad2427cf3f0c820db42f98f43051207e44b29232889b1b4c1b6834d0df224ac5c88a79159a11349b08930889b0db47af885d17221bac5a6844d0cbe08ec90d8c6d17611136311836d1ebe2174406921914ed0a261b6880d1e7e08d4157928f25fe113414447af8f5e213a535c54d161d213e4278a5a94c314ec2a68b1894b71534590484f94d629cc1ad83690c821884369836f109e159c53090b2909f213c52d48638ace218a539c3690c8218843778851109220347618d9106de296c11d8fc494d71b4c1ad92b314c3173c366497382ae43645ad47af86aa1b4c1b6853b0f5e25cc52ac54d179d25ce31086411d0a1aec35c85cf17951ebe1aa86d311a224842b387af02ae43642a6854f16b524862a68b8e922f130c8ec48d1a50e1d5a427c20d134d212e2e78c1a90230db429d86d30f9a364442c88a10fd3153456847cd86aa1f347b282c30a9a2b1a3e6c6bb0d7a2b1a3d2c56110951e660ef82f88eaf0d543108f5f0b5221643a190ac8ea3159c64f46ef86ba1534558435186a2327a056c65f01591b3635d86b9163904fe09f91d1011604fc377837b0d9a3a048d146ef827e467c09f83810dde1b3639486cc8ddf022c51c86ef13b639ec0458a3b0c42287451b86d50b3a280450786bb096e4dec3a88851138e4e244d347258daa269c3f490a08ddf04fc1c09081027d05e61b58972811704fc0bc870701151bb61bd86cd8e4a17fc872408b827e05e404587290d8a3d2c419417982f2467c09f4179827e05e434ace810f2d13a6274874682f304fc0bc832987020b1c4d390a1064a3c340a0821f05f905e609f8e75070248ec840817906523b820bcc381210248ec0bc8c0316762bd454f8bdb18660b0c25b86c30f321ec47f143299d5e2ffc310867710923bec42783290a9a2b4a194c3291fc62a22194c2c31fc629fc9458a9a84ab18ec12a844282f31bb43798b3a827f04fc879813f21f205e45b6813e82f305e44ed89c7147a28e450e86d306da3d7c42c871b141d04fe0bc8a3b1dae0ca434a813e865305e451d8ed702f2276c09f86c9147628744438a3d0df21b341948e7b06da1bbc76389290832397c1208cf48ddf3ddc42c87430cf2392a194c17913b628ec51e8a1d0da60ca451c46cd82f2055c4ed8a3b147a1b343e68a388d9b05e451d8a3d143a1b4c194c6410c4237e49ad413f827e4894366413f82f228743668175145212ec4118887027e1bec3778157147a08fc19487a51c322802194c63b1476271c35e8a3d0da628e41948621253a42ca34fc9170d3d1bbe0bc8a3b13de1b340ba853714511b360bc8a3b138e28f450e889d13b51a560ba922a8bdb21647bd92770a3917060ba901d1021136e1b090cc86534b9c60a840f11a1) (ReplayFast.packedGroup 6 0xbfe0b085f5058b14e45c34179802e47440bc4267846a0dac68a4179802e04fc0bc820b8e7607be97d81c90396125c719895283c7195c249862d092e38cc39d88212131076e19586e882f305e409f80171256296c1ad8a610832078c4ef81ef26f61bbc35d86cd058e0c942a788e124d2479c4a68b0327163c6c0ed863303f242b4459836f055e1d120f7c1e313be08b44248ec30da24b142a68a5c83c7078c369856083c729842d086f90832078c37782c71d661314261872483c71064320862110a221244068ec31ebe0da40f782670b620d9c1ad82430c824b1452e8a510206078c6da84651042044a0f7c65d24c23b74359894d0416484a0f1c65d08da11e46504179802e04fc0f7817903c648743d6841923ce4cda0f1c1e30f5e027416283e111710b161aa836719b60b145568c4717da2bf41b586d5096e1112162c621058a2a145548a59096e1b545d442c58c420dac7be854d15b9078e1aa836d03c602d4332837d19ce3a2c672836704763cdc8fa824f0d920c944588cec83c70d540f182c50f4a25e436886210b522a2a162c981058a29ca0f1c6d30f4a1ffa0bcc01703de090c0f1817884cf19749308f4b0bae17644b189190b2505e642781790e29078e17f865d0b421b4c13387c50df210647a5830d03c516c632e910108f219aa0f7c017027e1a743ed880103de260453985b1058b0db4368875683df07bc3d286d105891f6e00b82430d3a0bfe4bc817905fd1a7600b813f0d3a1f6c400c22d26811f6e3ed88010da6192a400c7ff0c9707a432547ff86da14ec2a68757179d1f6e0f786d30f4907be1aa81e917da2a1489781ef0c420abc3e6c82d0cd91e961aa899906da3d742a6875710b22a0476a926902ae2d0234ec2430f4a1a7436987cd0a762a5a34ec2430f8a1a723e6c179122d1f161aa836d0eae14ec54985a90c4a212a3d2c2430df2106476e86b3098a130c34e87250da6099a392c65d24c2168419281e302820c5c2e3820b19391a760f48bed02f22a12133c36d113a1d5c2a68ad884872c54121422d86fa3b7435984c50986238c4a5861883c73eac1338aa2802f04fc0f1934903c604fc11680168d370d3422dd1d726de0c0a19bc54f16e508b611686590e761eb415b924c802f04fc0f1822d08b60cdc22d813f03c608b400b8aaf181e2eec61487a510023f3433bd31524bd005e0f1867702c225ec34d8b9d151e102c34e834d002d1a6e369869b0f4a1ffc42f836d04b91a6e3e28a768cef25ec5fc8a95174a1b4c3ed885d1f96174c41e8c2088b704fc0f1845b045a298222dc22d08b622e22d8c53b17f5116e11685b106aa1b4c6a7864d06da3d7429d854d10b21d0c33c85db179508b6116869b08b621049a9445b8d36210411688110d3608b4420837d08b64c8c5e2445b8ba61cec33b864d0ace1c94203836d04ba116c42e47258ace19345ae8b81069a0db425b83c91d121c941b3469b845a1a6c5a28b2b1626298c369856718b221747e585d3107a277a34dc22d0d361f34408d22117dd1a6e3e6869b1022218c2a58bc490c7218c1b6825d10ba3f2c2e9883d154d218e2b386d3080e1f6c42e8fcb2606174c41e85db187920465b48a6d0da6159c3ed885d1f96174c41e8b808d371f3433bcb910a962d32222c6f305861b0c6ad422d845a11144208676888b08b433b862d1d8a104c436849f0d5e1114889854d161e2384662867512a919de2a7854d160508b634d822d1082153c33b469b845a2104408869a90831be476284130d5e476a408c73b0f9a153c40885670a9a0d5448092d302ae06244a68de91b8a00a484648118a9a2d1a116c22d0f9a20442a78a6690231f3411688110a9e2daa3e6c73b0f9920461aa8e070cef15345a8422d845a19dc38ac54d150919de11683550e2a19da1c9c59d25fd08b639d822d0f9a0e4c34dc54f0d351ff63d98dee845b08b43e6cec50826127c97a86b30b1a072c8c285e717e620ea116c22d0a9e2d3a38ac5670a9a4b4c2a7815721b2299233bc54d14dd0e4e1aa86d30a9a16a45f885670c521894779815721b22d5c90b8aba845b08d41aa86d30c9e0dc42a685a925721c54314885910923b5442081570ced078e09f895903c508260fc822c83c7078c52b81e304120e4c53a8c0d16560d345958bc51816167446d8957173a0db47af885d10b23b543e68289151e4c8c4a68ec523ea12d46a98ae28f9b17c43118b690d9f4dc486c439383c608241c945f390923b0c7e08851101a3f2c36885bb089e4c221c9c3930b6314ec226c54d17790e4e2b082c512f20d5436886210b52191c2ce88ef126629ec9ba8ba91c5a2b3a162c54d1781078e10481e3058a31245dd8b45089a0e4c614444d8f4a49543fe439383c60b141048393027d0f8637c8eb31e960b1c26188d3154628ac8208ed1273d0e4e5f781e9262a2eec62483c90a96479c5c383e1082643642268e93230a06941c9444d9c3e06540c185911b8644e46f342c58412078c427892b11720b14226445f9d223a3c26e8dc8858b0b141aa854d03de207441e41ef928e3b543a1918b0cf24dec56e8be30d2637bc4a68a8503de49aa162c54d17d1078e104845f03c62ee44af8c4483c7117c10481e3162607964af89de83c7078c0f2897b0da61c4c42c8f7b249e30844af8ba485373d2c1868faa83cb1f344af834d0f9a)) (q (ReplayFast.packedGroup 6 0x3b64162848f0c764e746d4825f25322dfc8f9907a840307bc09f8269002e1cec1ba82011f4a14241898347984a14d45f5431386ea0b3c5f9826111b60d1c0b68fa50df60e5c5718c0b151e0d5c43282af06de4b1460388610d8e1d2c1cc831d0626481c263426186ea0b3c1a3816d126a36dc3328ecf0c32105c1308f22872f0dd416786fb126a1d8c0878fa5059e3b641a483970ac614d4541836f237e06546dd4397952a3084157836f258a21843a58399063a0c4c19bc1f9270d07be1cb813f04d207bc19b801708ea17b41348017089a1bec2f94337827e005c134839703de14ec19b46139a8e067c6da43378c260de490e8fa5066d184e319899b0c2518ce3198aed0c9705d4934463386ea0b3c5f989370e422a5a309c937184d11d61348397002e04fc1e9c65d24c20dd416783d30ec6176441c4397872e04fc13480170df61cec23a85f38c26091416b83791b6e199445882cf1ca2093c20b861888eb04fc39d801708ea17b629d8375059e2fcc49b8a5488eb0e5c09f801706ea3e94325844d802e25dc1ba8fa50a760d6c226854d14f911361b792b30a9a1af45684397827e005c134873b0403197493085d706ea0b3c3b185d918b61b8c2e7820112890a1600a801684d304fc00b801504d20a142f6828504d20e5c1428269002e11d425d851912f6113420585f28beb3dbc28e45f3a1be3fda23ac28504d211d42f6c5191f4111d61428269072e0a1413480170a6a2a0c28c897b1a9e12ec20586d318b221647bd851d02ae4892226c5191a9d0a1629d826984d2005c142844d245a4a04614897b152a0dbc1ba8ea8889b4a04614897b089a0b3c1bc861315d61bec3b1810f17a2040c6e2444da5021bec1ba8935059e30a454a836f15d61d8c08792e917a10d769418aa2850b005c7da8285002e4a04434428584d2005c09f8375250211342fa863325020d6c3f48d9110b21d0c2b38c8b0a9a3aa41b78a7d179e0adc32c924c84d309a47da801684d304fc00b828504d10c561a48f4884d31424134851912f60c541ae83978a322e145e2435d881608fc25d85ed1b210c5613485191ad90a1609f80170a7609a6134834906b643341ab8aea84d308fc142927918522e945fc897b06ba2dc45fc864d12d608fc39d8c2504d22a5430982d706f20b3c7678f690b6232f432f895f184109a6575823f06de0abc8df815903860c741ba82cf1e920c546898e4104b209a21aecc291b222174406873b184a188c23e9308850b17d4855863308ea42ac39d828506ba0de4326823f10a221244068ec31b222fdc3108fc50be62fd2142d0ab050a0d762a68bcf06ba2b42142c85110923cfc4068ec31b222b7c5fb8a870d7a18841b782af251e239c1cb845306ea0b3c18e828503f20c4a319c5f52156353a2fad2810f5916c6935820704b23be415045619a2634ac03792ac8a730d342b18cae895f44e46ef44998502432220dc72d20d1005e00b841b027d11b6326846c84bb1b4c1b6849904b90cee19d8b8a87c315941f044998e36216224ac59d1c15124e39b84778d8a20ca236c1610816159434d445b82ae0abc1b592590f663bec79f87bb1e8625f41cc441b8e6e1b145b6883287c3102c22d4179a64e4a3a07ccba315261d445744017802e47440bc80f9002e04fc1f08b23243a2c34116853116610f860bc80f9168a04fc00b8a6326a60f840f18b4287c303e409f801702f2106c4ef836f164623dc1578865167e0f84319848f1d8a24c49b486b316fe38fc104874488372c8c47b85a10cba25541f0c535166103e600b91d101f10bfe6a3818d1bc108960f882fc83b71b240ed40f9802e03e4400813e8403325418941d5804a083a07cc13f002e075424787ad027e005c0ea84950932106407c858b0d523b748c28e57233503e609f801703aa05e420c8495091e126424b80f91fba08041128f4b06ce0bfc810919b119e012c33e42ffa0f63d2c760841b036606d4670847700a20f74467802d240633e2112c48f092e14549348edd20863b043578b9f07c20d9a100c495091e126424b80f924d23b7435286b31c1a1b8c9c58225240616dc88341d5827e005c0bc81d50402082c0e481cb1c6603e424982ff081e244c193c5e31ef108062c986e10b1d075600b813f0402082c0e584191c6649a476e91e7129a46140b981a5034e1acc6cf90a1220246f418d832706ce183c0ea82bf108609ca100c017040204fa20dd03d19462a32100ce3308360c9c9348edd129a1acc100938a883703e42c78e33107647cc1e7d1e7166d03e607c83cf091e1eb207cc0f907a7197493085d90bae258a07cc58f079e197493085a10bb220ec05791f308e646f41e985930c2a106c4a086d724821ad40dc80f924110f3e32e9261079e12542ec8963079e126424a846d0cba498446785d900f604840aa84af08ca3fb44a644af88321be432e926108ee06e41e9816f02e6328c4a0872488db197493085d912310f3e32e841908da0f3c1e99101015e02cc93088cf1282176403d81211a050cee1b6833a8927124c5578aa7151e2a5425789668927124c29c8c490cee310c62587b3101a22ea29cc235111a236c85e4493985230746128865184111161578623124d0bfe222836b069a124c92f8fcd05fe21846058f83181d124e222836b185230945b888db1539111654a853914d9) (ReplayFast.packedGroup 6 0x29e27c83f710a9027604991d1070204ac91d80a7255a1cc404e40a7870242048e8812b00e601c442a86e50cb502761c0908123a204ac6b8865b0dca485483c4093812641a40538093026e02741a481e51d02042c8fc85c0813b02743948092813b04dc053809301f2027205bce9909be373204ec0b7026e071405380930e5e02740f191d10ada12a41058e0e83c748ec2b681a922be41ac6708726816f024c0538137016e03e61b38e810c3102de05b8137038a024c0f1923b0e5e384c64b856d0702474413d83831d7e47047e88e0f0a2e03e20f1c1e3026d02de04e8137012602dc0d490810e4e48ec2b685ff1ae206942cc907901ae037c94640b7813a04dc05b809283df32e464c40b783521c9c30785ff247642042b68d71034a470c2cc87f102f641e406f920c813b024c91d81ef01260e04049923b0e5e04dc2b6906b0e4e02742ff860f04e6035c05b81cd02860702105c56d15722b020f2c137014e10320f1c0a70c3107663918016826f024c045872d03c5029e0f28093247604dc39481e3038a1cc439780a706ae0e048e88f0d03de158413d820b070624b4831825b03b216d4224427b8e621ca4372838504171a541b341ef812647441c081bd03760ddc8898d13084d07960498f0d0702420409b87311ae2029c0f78c61028607940e641efa0f2079606b80df20e504de834809281f315d470840a7814e024c39486ed08ed029e0f181c506ae024c053813701f23a041b3923b0a8e07945958c0d0f262a3a0f2c56d095207bc74a855b03ca2c4a0f7ce6708f607965dc879314ed04de8cf809281f304dc0f140a7a3a2024a04ec6730cc1024e049809d0a8e029c04987ef0139029e049809d014e03e2085c34d06b62ada07cc5470a822b6a053c093013a03e494080a70126027407cc56d0f2d029e053809308ea0272053c0a70126027407c85470a822f1207cc6d30a82104c3178547098e250c541869f1275029e049836706ae02740e2856d0e7a385407c810b24d205bc0d4915f034e06943408e8b1a8e359c6e780a71b69042e049809d06ce15b439e835701f23a742ae8cdd0df2424c18a40f981260d9c1ab809d0ada1cf407c84a91d2e11542ae8e9c81f3104c049836706ae02740e28e151a1236d408181c51c2a46142a38e8b06da2c8a049c093041503de02f8760812743e407b8d8121da024a07bc24b0127024c08580f70a5e2fea07bc10b012603e407b867c81f314bc5fb40f78216024c2f6810b012603dc2978b2681ef0d5c320810b01260714161879301ee103c07c92ef150d03e62ac8161060503de1b682c306ae19042b680f706063e740b0885d10b22e5476a80f90665042e08580930ced042e049810b0a822f1a085c09302161504567410b8126042c2a08b16821718dc44880ed0692071437a854117861e4c085855f1af2424c5c4410b8c820db4161933f0606217442c81571daa49a41998b8901f317c457c40938126103404980f90a822b7207cc5c10a822ac42a0836d15b21b148758349038a1b4c2ae871710c21d2c1ce839b043a150407686f5237e0ac407c909314a503e632086d30aba1c5c42e854101f2203c2808503118e230c5298ac70e824c1c5b7827b15ad03e62408ac68127024c08585f30216024c07c85450a5e2c1207cc55d06ae071436982c306da0d4438b91c9219621643dd8ed507363f4c18e853901da1b1437a854514d203e448386ad06fa3cf2085c093021614bc226410b812603b437a81e481f3055c369855d06da1c5c42e8539038a07bc08580f883df055c0e281ef021706241be810a83df2be4538410b9c3636ec08581ee83cb15740f285410a5e2c620f2c3570da60b0c29c836d06a229e48e490cb179e29f441586410476424c604833b12be2f32049c69b03ca024c2a08b2481271a6c0f2835701da18e40e2854105862fb43c98a8504763ff45c9855b09024c1c5f483c91e2e18f44a3837d0126055c22c87b10fae17ec19c44599e9e20f2049c3c90826149426184c5096a1f5c417845908ba17bc052866f01260ab4902802e896b1acc25a83c90daa1f9c7a784e883cb0d5c0e2869d0a8215740768639164246fc52e823b1ffa4c1c0f28b0e8d3b1574369836d0e2e216476a92431fa51a6e34d85088bf717ec22c469b8d3615142a08b028d370db4369855d0e2e216476a8fd302ae0b0c1ab885d14f247242a292690d362be45ad469b8a822d1a33ec5450a5e2d8233bc5450a822d4222ac455169212145cd445589022d9a206c52f0a822b4213dcfcb08aa0f243a3845908ba103413d463386e2366c98b447b88f64c1230cc5470a5e2baa2f9c5450a5e2dca18ac547062917b62978ade8b8315042a28aba88eb151c23a45098a8215145af431595c62a3c4ab8b2b17e20c5446d44c78a82151c56d8bf1164511d62a0854516b911362a08bd287a713642718dca872f187c40943478806145a18ac63b0df233dc7904313847e0c52162c4bb1d5909a61348195030635fa134cdd30312362a130cd2f032a066468e420b827e005c0f182018e6e3ef20f7cde3031a352a0f1c10f23a209a2087c0171f6a02760f7813f04d2005c04e83751f4a082c1a3409d827e005c13481ef040202741e98312813b027462581e30b821eb204ec99f07a6098455782af126e30a41ba82cf0df602743b1810f0cd2))) (q (q (ReplayFast.packedGroup 6 0x1b7c38440ff80ee024c4c58367020634f2059c093025613d409b80771316098405989b1173d02ce04980b3010e0376095898b23ba047a059c0dd012604ac13d80ff037213e427a85a30096454c355863b0165047e01281e481bb024c689826109e9027606e809300ee044c04e40dd81ba024a089c50d1eb50386362870b06be1ba206ec077013a1b14374835f18d102761a88093062a040c09380dd01c2024c089809d20d643f41bc8343049205c40f241138206049c049807701c605548af8087035247140bd8281003a367a06ec11301b9027603b809d01c503760c7811f0392038406e80930346142c62881d503520c620eac10300ee05520d1c0e1031e01dc343858c823f024c4c5809300ee063c08f8367052e0c6a0c7c0e1024e43f404981d50561049e0938093062a01dc69e412785d2024a070c093062a024c09582df024e01dc17f809d01c24cbc071c6130346068469240e180ee34240aa409d81264b340e581c900ee342411f809d0d5205540d481a702e205b48af824901c608bc9cc80e109f5055619c818f0342361204ec4f900a2381411f815501390bfe16f807702160cec3098077265e0bfa19dc2df01260cec0d4915f238a360c925433b80ee0b7c684810b067337840c48db4813b13e4028809c864f125c2c6431b80ee349c2c84297a5ea164c7608b9e824f044c049812705be01dc73c8e5d056206a414b42e984c23fec27a42df80ee044c58442b19b0e024a14bc3891d1509ae69981871bb509a60c08d8484af095c73641959b52065470042618d4a1aac357926c84af39ac6b18e690ed6377a107c657237a1a2a0eec2e31cb1023e09b91dd09ea1aac357808e83ab06a41724103823e024a03bc09300ee1be425e91dd1c2e479c9cc8611083e1b5c4a7407780ee1cec08141118b8e480a081c8f900ed03860708110813b13d409b86b3121d023e4c5924080ef01dc0498e17083e184404791e7097a1be404e873d11121b144a740918c22396a047c07701264b340b58ca3011e024439b8366812305ac5cf81a52035023e03b809302d64714760915f084d01de03b8d09013a077439e86c521de02740ee873d0d8a1bd403b907501ee024c4c5812b06920d7c0478203125e3e3427a906b07a21acc048836903aa0c7483c92bf01be33fc6d084591b022a4415781030dfe2d520eac3c120ea35c40e18317192a07e41078f270b6e220431e845915220abc1ce87c11e7e3f2c7a185bf13bd024609584f50d6635c44c582e506360754158408f8126262c04e81dd0e7a1c0c1af834900ee41d407b812b03862544047836903520df427a84f910aa03fc83586b31a060c7495f825707361f0440684591b022a44081843e811f077403b8093013a1cf4095808f0562024212bccc7082248040f68ca681230d7c16f408f8e060d7c37a9075081a023c27a84f910aa024435985c9063508be7198dbf08dd079627c8051121902ce0598297047a24420eec0770126162c2c481c903961cdc3d6812b1dde13e4028822f03ba0792117c09300ee162409581cb039213e40288303014d07962209195195a3e520eec327074d05560d481a501c613d209bc6a509e9049e4c5810a822323cc8c94103957a14d42a581030d860ba458240e187e20e8c4b485c50ba20ef203bc09300ee0384093813702aa04447fd80db1a2613e41bb81b882ab0d7c689815501aa0ddc27c41559a2606e209bc12701c2024c682835f00ee038468b80db1a0a049c04e8093026e012c1bb808522a6095c1358265086a321c39e80ed1b1a13cc8d486b312060a740ee413781c21172093c093023e01dc04980e11a2e11748a9848f04f5044e18a809281c30274089845501260274089835f0e7a1c0c37a807706761034076808f0122021c8d38351024e009425488bf088e038420a8270824f118c27c41139946044c03b858501262e7c19d924b003a0cfa089c1130e6e23a2089c0770b0a024c19d812680ef01dc224809d08a9038e35984c1026d01de03b8449013a1cf437a870104be038c0f28d1681c71b8c0498449013a01dc1af873d0e061bd407181b3067a13d4012840d0d661abc8d383390075038e224809306be0b9203bc07701c62e7c6518111845e33f469840e381c6112404e8c870e7a1b140f240e38892024c1af80770c62112404984590dc6098404e873d0e06345c1c482af0f7e2a440d981b5081a13e40aa823b00360fdc071407788920274134844d1a0a1cf40888113005600a4011807700ea01bc0518d5f21de07dc1c242698892024c1af8449013a321c39e86c503ca1b8c13444599bb237aa134c09d0892113439e809304d235f43818c870712116412b826501da11740258085036e13d448684f90d6612fc0ee8297237111761a881b888b3317c6eb81891b1d1136224809d089a115639e8639130d11360438449013a103439e44498126109e286858e881b1c0469d4385a0ba3ffa1c1c0d506ed049e905812b26e6049a1bbc46501f10d460958092867f021c093433b9316024a093c025121a049c0bd43398b8613e218ac98b06cd0c0e2eb8d1084f704ac13d81ba85cb04ac16fd0071ea90ac683a8d71029e31ca13dc12b06fa4a92105c2e51b2e0b7c6d541e58226442493641e38b0221e2085c357021504de043833f02f5047e08981111ff6047a07cc3f30961) (ReplayFast.packedGroup 6 0x142754305800a0c121c2c00511a50de600286ca861b00141864089800a02221bbc0050f6d0d460029092868b00147fe4343800a476a19fc00508c10a36002828c81fb001407e433b800a452a19cc00522d90cb60028f2e863f0014278431b800a425218cc0051fbd0a76002829c862b001483842ff800a425a17dc00520ad0bb60028f3485d3001430d42e7800a1ad20f2c621261104a609481e485bf1c4c7e086d314410b361b7836d13450b16310862913e90aee20b89b685630b1c18b42858ada0a14087429783d2285a13dc00525bd09ae0028ee284d31a9c3744261a626275212fc1e91431063e2b182c482ff193c319405d86fa0172070c0e501c105de0bf9038815b0ad4056413d869e4b4a093c12b255d044e09887948063191401840ed8a1e4a9a072c737022502fe2198e028157010c66b4097827a215a02ec23b059900c61b58f4280371b54272400796ae1f1c5ac400580ba001c0028587031d001600283af19f600c402f801b012e18446748c5710e1017601884f700a2013404b80e510f900c600380ab00ba00c43008891182d017602e80070d4609a2055c6a900bb00141d78cfb00621804448827a8063001c02e86a90061017601886e10c02439400283af02ed00c600380310d461f8c3748c89119900c60038005075e18442cf85a10d4600c43748cfb00ba463c41390751ae217a439a87ac80bb017401886b105fa03b41328261182d01760038d09000a0ebc67d809700ba315c4f480ab0009017600380d7207a343c3d440318dc63d2c1354007806202fc358805d052e0be4003825f029a096c3008891024e410c00283af0c221804223874c852f097c6898031017e121a12fc127017e00c402e80970d62180417d82fd18ca22444e68259938214fc4e34127800e049c00283af0b0a1cdc0bbccfb04f5049e05f805d19a902fe37380068063017464980070dca00c202ec005075e02fc0bb805d000e049c076890880bb02fc00283af00ba05de12f8c6e80bb001c00e80bf00ba1b9409391ed01da096435882fd06ce05dc3cb427b8c221abc63c405d824e180487280bf012e22f402e825f118a315c4f44127800e02fc2898515012e09ec15d812684f700142cf8296824f167c2d08e2e817f00c400380bf003a47b409387351a1a1e5a093c007017e049c1ff8da301da1abc76e8796824f02fc003801d0c12180420186e10d16442428b40bf800e00141d786110d5e00c42c2873719f631e2018cccb000d0076286835e800f09ec05f8031000e025c00283af0c221804821801d00ea0b9c4668443024d09ee16f8031012e0c7c466822b056209ea16fc031000e025c35882df1e56258463289c685bf00c40038349012e1ac42d082df08f223344bf8a2b146e28e44e380ed0c7e328451d42df812e00141d78cfb00b90ac645e857d19a60e5466442818d0a1cf213dc6b105fa09ec1d041a3910a4432093c31f00b900c689686e3000e32a401840bf81da001c09340ab8996304a02ec0050b3e4b2c5074031812e00141d78471141d001e018858f0d461ba439b805d012e1844357851f000a0ebc300800680631abc00283af00ba163c04b86110c0200c439b851f000f02fc30886af0a3e02ac6088007050100c62c7805d0062068c45e8231065a2132140c0e51a6d02fe22387ac806311e404b859f0c02168420088bd0462399421284a7093e247c63b8031111e13dc43e887310e21b5405f83c9080e192202ec6a3050201743744297911621dc1d988708503163c2cf86010b4201742008e65093e4394331405d8b1e1abc30885250e621cdc00283af012e18042d08281176e3ee48cc8c771a9e2d9402e8d3685031cdc331427b800a0ebc1a2426b926a4e8a117c35f0a2d085611582f883ab0c9403b4097812e063e30886af0a3e03b43cb417189a2042204bc6090c0215b40c7850d042a025c0c7913903aa05c20c7c0970d4608bc00e818f04d3162c65d86e8831f025c0ea859102e21cec0c7422f812e15b4357858d02821cdc398822e812f075400283af0c221abc300851f088e025c134858921ca1eb2134c1d5012e00141d786110c02111c357851f0d4609846bb87ac84c300141d786110c02111c357851f104e16320eac26103a908562c4821484c31844357851f000a0ebc13487370b0a0982134c50d0ada182430082158e3e439408741d583aa021c00283af0c22085406b915f119633a210ac1d501da1abc05584f50ada1644398810e83ab00141d786af0d621a8c85881d50e6e08542c5826199f61eb2117c4f5021d08560ea87310e6e1ac435186af216215b400283af0c02163c3d68fb92332043a0eac56d0c121abc351871f0dd208c40ea80d7029e03b447684f3021d075630090e51a1e18242cf85a10d46165c3748401117a399492687ac834718242cf85a10d46165c3748401117a3b049268e6482e305c43b9418fa212410a0bdd1170dd1007600e8061021905c60c18199189d057e7f58c98826f323c0c18caa824f343c3cb411f9d9a0852081cce104da338c7ab81f681ff3304176409782be025a059ccd104d609a46ca409d80e201d462640939e4a0f6a03bc09d00ee024c4c58476813b024c0598077013a14340e580fe813b024c04e87970dce477207fc12b09f213d402892a70ca102ce049809d016601dc07f850d06be)) (q (ReplayFast.packedGroup 6 0xed400580a8831b069c6b184531ce504ce0cf8fd522f500f6211842d0319003e2b685871ce639c409984dd007a39a426583ed11e2377c0f3800f061e108c218818da2be350201ece730b0e39c426e803d1b52133c89b8ddf017e35040cf8424807b00f406f814912d2063448585d10f950636739803d0746161c73884dd0266358c8e98ddf0a364c640c684911a8102fe21c915e807b39cc2c38e710ada39ac1f4803d1b52474c739856d0b0e39c473583e9022a13e426e8ddf0a362bfc05f8523143610fc5c2429f9c02164c04d8ddf01d638040788e730a360a7c6a0875f0102346a14fc115199a0f6c2478299837606e48898299053e0bea1edc56d1c0203c46ef913b1c0202f48a98d6287a703140c68081085e40bc04c431f8136377a177c60b0f15026e04d81238ae639ca04dc09b07a6070c078809b05de0c7c23885931ce6127c09183db1b8d127e09a831f07fe026c17780f107b6371c14a810509c61dbc735878d00a2071c05c832a88e333344e3813f0d92135488b8da9052a371c27682c705cd0c7e04d80f11ce20c7c6e38e7309ba10941e9d1171b510c7e738857d05de03c40e18ccd07a6135423886c9058e0c7c73583e91ce215f407881b11ac602f404b44718b22271a201c0cb017a39b40098d6287b70c1c18481b107b6398a177c2d9013603c41778e630246371c18481b107b739246b182a105060b4a1e9c591027d048e04d8d391b52449c6d4813501e21de43bb876f0f16411c62e8d211cda39cc091875f1ac63504046908a867b00741c342ef85b239cc04d8d3901360c1c6e38da9026a03c489387770f16048c0da8d628137026c72c813b01e206d40d98d631b8e39cc05e81230f1641a43bb8e730552046c225845709aa13745b28e6b19e239c20ccd1391b5106560a08dc681e3070c0ca81831bbe066c72e82ef00ee06646a0809b067a03c4739857306f2005a06dcccd01b610e404443a19ce615bc09342e3829e39640a18dc702a239c40a48da91ce6133c26e815f10620b8c3bc8e310ede32d41328e5c84d708c447641238ae6367206cc0d90bca179c2e9850d0e76258c1e985950246247a06cc50d06a900ee4af887c8043103c32b83db0f3d007e00f85e50bb6127c3168410803f007c39d849f0b2e00ec7dd804f004201342ed85d323aa14343738c2b062e4dac16082cf17320a1444d887d111e222c43b88730d720e8201dc73b093e007c2f388530b2e1b6c06c924d0bb6073c3739195074e0f4413589b11611007e2f285e712c61cec030801f249a035c24f8dc12329007e2f285e70bb61cec2e991d50ada100c47f804d0042007c02784a90dce458401d936b059e110423844a98e76127c2c644719136117e43f853310ed100e2f285e70e761b6c36e8963009a013c67c41d99bee1482055c1d908bd010e03f8043018600cc055910c85ef100c03d823105ed057e0af883086ab01344c442f986d635446f74127824e2c6c507898b01150b2616492bc824f11c456982c7064a049c949813e824f11c4569832506aa2f644918bdd06da0be41a484a91192330c41686990da63b546f78bbf024e29fa254c35517b211c456982af14fe0d94093810f141d0be65ee847115a60c941aa8bd905f20abc53f849586fa074217cc47115a60b1c17c81df06aa2f641b689231192330c417868d101616bc7228bd488eb0c34795435586aa2f743978474890f3eac7a585e5213911d623a8355890e283c1aa836d0ba62f5c3e391ce890f11c45698bdb0c561cd4385813f003a3d2a23acdf117b911c616c847488db3bec761834f0aca4a12198c34f046a25bc3478693116a1ff20b0c98b027d011e0238bab08da28e2023c36d02c228d41b6816108e2011c3608b6d138d011e30f859b25ce28041b6933f10ba1bcc2058047103208cc1b6933f10b23dec42e880d141e438c25c851d066212546048a3682c3058403b447186da4cfc42c8743090e11c41a7937a88e311c45d644878d221a4c35c8ca51efd11ee1a78eb682c305849c68b6d08da2eb223bc9c7141e0b0c25c86c3092a173c51b447580ee283a238c46d1475119632f820d0b963aec11883f71052053c47680d105411186387845f887e043a22cc45508922da439b845888bb0b6403b445993d601dc224893916d1112637e84550ada112408789ea88ab2d8c33b89ea88a33b543a189711bdd11262b680150891113639489388893005c4f54443858e3d2c3b183468743167436a84d710790b4e1d089af21c22db44d090e3135a1be422189b9134626a436286b706da0d2c1619383135612f417382d30b4a219c49e4443874226bc86190e087430e8422189aa874325644dc90d7135a11241d089b2889343444d1836d069e1adc16e8f830be218a442c89a51daa1b3a1d0c95913721b4c4d1836d0d6e43441a790d7135a4acc4da88670ca60e8487b44439352438c4d690d1238a15244d2444180ee005c1638982831f49dc0c7443f80ee30fc00b4241848237f2219c0c108a21d4a212c13301ce40ea20bd10108de197459b440d942a14cc51743d3892e165205bc45f07a602da203c37900ed09fe4c589d2800b001413f4255800a095214dc00505350576002815c87b7001467543d1800a3aca1e4c0051a590ef60028e52849f001412743b3800a4902126c00504990e8600289548713) (q (ReplayFast.packedGroup 6 0xce013842302ae057c18e8d41010200cc09c8e01183204ec270875b0eba1d643bd878304ea06dc6e38e7301d631c42aa8166806701246b182d51a82009c21181570002057c108807100f2003409d851102ee1d6c3a7844b08fe39b407c85d507be35246f88d7b1ce5009e0ab800102be01c403c800d199a00cc16a8d630272380409d8027095602242258c191ce615cc3d340279c0202f409d8157042201d403880791cda027402180a3004e008c22590150ece0ae401a810d1b51010e7008d411832010a013ce6d1c0204ec04180a3004e0f6426a80c51b8e13bc7398e711c4a45045bd8506818b02f40758c710efa0e4482a8e5d04ca38c2044c6f712ea118c044409d87d604ca019c07500e2003401981cd1c0100ce000800d130a39b40af821100ea01c403180330af239ca019d15302ae144409d800d130a350406280331cda1d6c442842d221a39a42418c910bba28e202dd26903b1000600080498272380200cc0d5022e371a000c1991bbe06f4735815f063a084403a807100c601e40e180011a82144402d8d63003239b41f38d5703fe371a00cc07900c601c403a821102be39ac0de81991bbe00046a08511009200342598e7304561774718801907d20f9473892911cd1006606180330276333488687550aee1dc47388019023d016e09d809d00b639b204ec3e70085016e0068953096500060cc81bd1cd6016c6e380011bbe0124108807100f200348a980a3156a358c0138939017a0ee46898e691a4236a41f28c1e80b704540af813b038606646ef81bd1cd601c403c80f1000205c47419153014624e46b18027013a016c1dd8d21102e14ac5064171801a2ad2000c0f102be04ec0cc8ddf037a39ac024821100f2003428c926912ea39b459983e7019605c4886878b0f0600020ccc205037a39ac038903d1a820664700819f07d20f947388e690bc64a420cccd411ce6030c0198dc702be08442718295036a358c22b91590ece1dec46a8cb3033239c214ac1c304d7057c18e8274840b057c18e80d504d506f6735815f063a06f406a82051bbe09ae0d98274840b035470080f102be04ec211831d0422081409180d51c021d6c0e38d410f221f841358e6901b639b48a48e7284d7012401c83e52219081606a8e01017a358c0ffc1b704e906f62118e6b02be33346e3813102723804078800f1bbe03ac739857309c623ec3ad881b0016350406580551cda112c14c405b9b8e084400680bd037a369466793190f1e1de42258b330a52263402d84e11cd2318c6a041bd9b8e003426a84df20fa39c20cfc15f01aa371c0988211034e358c73980bb0db2115c154415f82be39620b8c0f118b9057e038806300f2233a06dc00d18c60c8432b80da828713747394139801a35c208fc30d1b5103be6d483e307fe0fe41f98e711cd24cc47358139073e115c26c83cb0fa21dbc083845d02e1035600681ab1ac6050c0e6809b034a39cc06b80df1a8220549c98e6c813703bc846400d801a026c738813902be36a204dc00d040a380409a8da9199a0c32007c09b1c0100361358e01063e15b41358e0101e200343d3800f1ac50036006800f801e371c0cf8e71052a03540db83ff009a233c1358274801b112c0cf8e711ce6146c0ab826b1c0203c40078dc70ada358c0de80831b3a115c3c58e6b0f061e6c2778cd902ce16e41888307001a392408f81fe852b164c135c19f1ce2081673985871cda003c6e381a51bbe146c0af8da9031203a40d58d631aba020c229815b82b602a20cfc00f1b8e067c0d7c1411b51067e27e85911ce6003c6e381a51bbe062480780e90a361db43c181ab11d6358a0cac017021e351403b418d826a05f46d3415f832a003e007829e80af1a5c7354053891a071a01ec8a704d64522007c00f0b1a057c6d48149007a377c075800f1cda15b4739851b07a6350406b819f1cd60fd434b805700a613540d7818d22a506be6ef851b1ac635742b584610f1106361fa8f290d2e02140c68ce880af39b422584531ac6454c88981af047608142e28c532325014e0759175100e20243bd87e10ed2046402b8053202a1224135cd630846454a0cfc0eb07ce113c2719175100e20243bd87e1086604646b1805322d6454a0afc03d1bbe003c7368e7302be39ac22784e322ea4034418415f807a377c075800f1cda057c2678e711ce6146c1e98d4101ae05440808d21031215b434b915d0f96108c741818d09aa20c414a877905b21e1440181690aa60cbc15383671cb906361d183fb0bb20f720afc12d007a377c0758189020e1dd4402800f1cda15b473991370aa2138c211842b1cd604ce8ae8e68807b003c736803d1cd2067c0d38d631aba057c8e98da9025a039c0c681331a82457c73988a71cd621b46a78e830f95057e0af81dda3a636a20afc00f1cda069c6b1819f007a39a4666812d01ce04cc6a080d722be0b8c21b843d08e63ac430783f1074625a418c84d502be1f2c0f98e3104d607720cfc1a723a636a4739800f1cda358c6ae88a71cd600f473491d31b52133c73883fb001e0e8c0cf84d522fa45520cfc03d1cd21f2c74183a323a636a47398d63001e39b4229856d199a20c43bc8781131a1ee48bd85691a8214642d98b85131603f4925403d875e474c69081a7001e39b40c6803d07d615b46b18d5d09121f7c3ee87c916de) (ReplayFast.packedGroup 6 0x2184450874b10d60e6c163831d130600ea04bc08b113e012c02681b92416055c047837506fa223c43782d30da20d3c99a408f80a2013c32985ca8117022c8cf88928117022c443853f10ed022e398800f2476219a007c66900be018c13c82af001d02266c9883505d502163948f5a80ff326c0dd4075a47e3b42036c63b047a0ba202bc623090a05e47f140498d864a22023d3290a45010e492803d0216278a01ec10b06b20d3c4dd4027827e009c634835f007a26bc095888701da080c46b403d807a43e451c403d804e18e47de893901c2276c4e38039863a472a019c1f912c9009e71490c302c2276c0198157027e1c0c51e8735003a28e41b680271f9a218409591dd267e3e0c0478d7b0cba28da019c13f1316276c09f816b06922db401c860d0e6a3c3409f89c7058628a451e836d024e12e436185f90da228dc4978d7b006500e639a89db16da271c161813f02d60d2451c803905a61e4c15786450386494c05282f8807328a4977923b1af628f4019c477008d009e7e98365138d006676883fd0dc242ea009c38f0001003e15f8000801b007478140018032380418f80271ac6004c73680191c02003c6a0803d131a000473880391b8e00342708423130a39ac26f8c550aee39ca009c0011ce20fbc00c8e010b02003c6a080c30072371c0068e7309ba00cc04b400f801e000473880390286371a007c0130f021fdc0008e710032380401c8dc7025e003c6ef81e31cda036c73483ed0afa141a01ec7790027000473880191c0200e46e3812f0286046a000c0010032048c70040018072371c0138d63000200f47368013029a054c6d491271b52396400c8e010ef21ddc3b7878b0086030c6a080db0092377c69090888093009c6b18019036a09d2021c0391b8e009c6b180191c020e2c13b8e63036a377a01ec0191c0200e46e3812f004e358c00080cb008636a47398049036a398c1c58e5902a601b4418877d0eee1f843c581c70322033c01e805680db00e46e380431b52006470080cb004e358c02481b51cc60e2c72c81531ce604bc00684d509c6022c73581c707ea0bba024c0391b8e010c00c8e010196377c6b9913a808739cc257814d0032380401c8dc7025e00340218d4118aa1d6c26a842d048e39a2021c0391b8e009c6b180191c02000406786710d2e0fec7358e6909c645448428da4807306bc73980191c02003408080390196030c7368d4101b6010c73893310aee049a021c0191c0200040a38402807300e40138d630362377c00c8e0102fa04d473981b70002071c13a85770af2051473880131cd900e60138d630362377c3c6876f0086009c6b180191c0239cc0db8001001a051c0098e6d0af20cf409f400f8032003a013c0191c02009c18f4033825e16041f7808b09aa0cd408d40278032009c0ab80a50371009e0a080271b8e36a407480191c0204d40ab8d73006602f40068039202a01245b783070f1639cc58481c7031a15dc7368e7101de051c1174039803238046d4813502ae35cc0138dc7017a003401c81c71ce6063422b85771cda39ac73883f3028e189a024c0191cc609d414183091c91010e8078e70807300640ab8d73010636a4074878b0f06059c28d8e72804f006470080390f161ddc01340399b5203a400c8e01026a055c6b98083017a071c01c878702ce010c3bc876f0a524222021c019004e380201cc0191c021dec01340338032380417987670ef600cc0138dc6806700cc00c8039061209d201cc31100670294019837d054100ce72480191c020bcc3b3879d03fa38c416981570032380403b8d0b03020bd472e4027825e405a00cce7301aa371c00080271ce205440198ddf01d600646b1804b01a2004c34b807b1cda39ac1fd84e31cd245443ea8781023900660138e7101aa371c006801909aa138c73583f5196100660528033004e39c400c83ff07f60fd412b401981aa371c0198ddf01d6009c73881510002333400c807b0d5202e47368453202a1d9c3bd8119106204c46d48e590672423200cc03301aa371c6ef80eb001a014402f8e6b08ae00e43be801920f2396201cc7690fa6456489188c11a8239b406d8e68806707740d38d63006639b42298d5d004e39c406a8dc7000204b407388a71cd601441fa85051a82404c8ac40338352398c0d38d63004e39c40a880d51b8e000406f83ff0d2e308c03d8e6b1c920a8427182831ea222b2013c0d51b8e003426e80331bbe069c0d48d63004e05240a78da9106222943bc877d1cda26343b480391a820e8405f8d208073003403f80bb22b2112c713842301323cc403b40278066377c8e98026806703546e384dd006639b406a8dc701d601043bc876f001a0a448078da8806713742ba8878804f06a473181a71ac603546e384dd09fa00046d480e7114a39b406f80ef00f6308c1aa8e4905420a0c4564001801a01c403a81cd04d600046ef81a9001d000602481230066009c03684391cd200e407880431ac602f416a815f02760004108800d027e443426a83ed0f1e39c42778dc680db010c6b1815f027639b40788083115639ca021c15f0276070c019802700020c74108800d199a010c736808500da444c23583c916110216065800d086e03c4734857f00720fac0d1406d816a00040af831d00f2333418a829d0cbe39541ef4043810a10d41c1834300d9))))) (q (q (q (ReplayFast.packedGroup 6 0x38a41b189e51fc60dac85c87b3063a3cfc3d181f9035e289c0248a49124e173c30f8a4280931bd41a889b906c627947f187b105861bcc0248a18835f04ac4c1835f200d063637a8351032226e4322840f0cd21b241b282c71f560c947a083d114320cec72281df074e441c521865d0d7e095423c839682bf43cc07281910d8a190420786f506a20b4c1b782af16da057c8758edd24d20d2405286b3047a01b422d889713be21943a2820913b9057e37a835105a60dbc8ea802702be1564714933f0692216476a852900c5057e4e289d926221a8409986d1104605664978a2c80c7018c4e04153938a276498881fa81cb2db487980e5063a18e403b89f9137a2744320815f06da472c169823b0cca0d144f6837d014602d479b89eb055a158c0ac40e5832203945b689bc81cb054c072818d134a1b1400390f106de15b44e8815f0d4204cc53c86d10ab211544f9899313d90636072863904760d144f6817d8a52001a0bcd0e721dd0396072817916da2afa0bcc45d004d03960728b6d00ee26f2072d0f301ca057e1ab911481cb054c22e89d106da001c0728a7913d5054e0c889f882873a942bf8e1a80eb1ca4634406383f62752003c00702be2d72003c00716be01d458189e91316001c37e817c800f350c0318b5d010a0c743948707160638ec0038a65239624e455d40638dfa050c03186fd0286049c00381a3247629920a1c143050a27a20a1c143024e054c84d87311d4220dc3d641538286106c0934143800e48ec532856d21862d740d1806396060dec7d28ab4800f2d6c8cf8153035e018c5328b5f02862d7403a8b0306de2b2c9a7800680c7054c5ad80631606050c5ae807516be0dfc40f4143a1f22d6a031c2c900c604f45ad905902f1018e5ad8b0302862d7c031818c82872d6c0a1872b16b9050e5ad87330dfa2ad203ac36d00ea21647c18b59028606be2e98b5a82870db403a88591f062d64416834f0c82188482485ab11a2299203ac34f06da3b543a188a11f2e19e455d815716ae01d491b85db1da20e945ad819f14ca14940a1419196da01da0c6cb5d09920d940a9417996ba14ec4f4415f96da054e03b89e8828704f429d8063138101ae095925c80c7050c11d813d0a5a049c1b6834f0dfa14ec2348a15243a18843208d4f268e1594236885d11ce20ac7e5868d0d72284476885cf03ea42a42e28a131986122c9c382ad174207e4035801d09e6478c0314143827a14b4093801f08d104f60a98127027a050a0a9c179179e04f45e881af032204f45e88179179e18840a98349031a2c6432085a914fa057c4288849101a3b0c1b68f83047630245e6415f827a2f440bc8bcf02a60d240c68b19231619e45688bcb06da057a0bcc17926922f4a0bcc0d90e1e15b40bc813d827a054a0b8c36500ed04f61b2813c82a7054c7148bd082a7063458c834f0dfa05c45e9816102a62b420b8c1b9269205c20dcc18d16320d3c5e7862103722f4c2d48a7d02c22b44192849483732f3c91d81af94fa1914310818d16320abc0cf87cc834718841a7836b055e067c3de882d073a15fc947419f869e11420ccc21f0e4d06367ba8a0d00ee06340cc83610279066600a8796832348ec5e9418d86c22f444c5817d8a8e043a0bcc10f141905de2b681718dfa1e5a0b0c2d90279057e2e78965066e2f320a9c153028715b40a1415382a629f40af832f002e28320afc37d058e04ac7c78fad03f20db49c38bcc82a72f442d486210c521e5c5e7801f16a505161be82c702563eb20a1d36d17a104f603b8a0c8273028c169413385860d2c0bf4131a58e0b4a007c00f05ed048e0078464823f003c120411d801e0aea08dc00f0839045e00781da822b003c3f1410d801e0c0a085c00f12c5040600786ac81f3003c1c640f7801e0caa078c00f107d03be00782b2807f003c01f40ed801e126a075c00f136d0386007865081b7003c47240d5801e0a3a067c00f0a09031600788ae817f003c4ca40b9801e254a052c00f1299028e0078202813b003c1db4099801e250204bc00f127d023e007893c8117003c33d407b801e119a032c00f0a4d018e007890280c3003c467405f801e20ea028c00f11f9013e0078846809b003c47a404b801e2112017c00f005d00ee03d800f801e019403b400f80c2017c028804b009a00ec44d800f009e070c0e680630692022c2c585890e721cb423784f91126227c439887d0ace0df48df82d2811721dc030805f009e073401d889b001e06a4721887f0a624754438404f809e018e01d8e291135013e02780631125013e045886f001e0df416982350702227c327834906d20144027804b009a0abc8158399063a0c5c16090250da636c443e408b86ea003a032c04f009a0c94158400f8076226c030805f2416073403188930e6e4394007860710cd018e01d90f9113500ee0478157007621bc0ba845e807700ec44986210116227c030805f00c6019443d813d037e219a047c08b113e00ec44986410c42018402f804f009601340318065244a21bc1a7836d10f6219c1be9245037e0a8418e8aa4807700ec07b808b113e221c025804d011e06e4905888f02ae0da436886470a5a3d7443f885902ea3b543a18f9710dd00ee04b81c300a2012c1e18873011e223c01d886f06ea3e9422f403b8116227c368864d009e0d3c1b68f5d10b2) (ReplayFast.packedGroup 6 0x281c7cc8a46823702243208f9d05a602b476a86c51bda04e428c84bd04f6056408d89d324c626fa09cc70f01aa028c6bd4089815a3b541b78089027205b40cf8fe3037a07640edcb6d137d07661b78089027202b40b6819f1daa3f8c0de934d268e157c0c48b6d23be27120deca07139a4d1c1bc8a3082db05b4044813906de076c4e9416d9316022696286d3015a1d0c01c8089143a06f410089c320c2289209cc36f1f0602b44c5892f1daa277c0cf8fe3148e2db44e440ad82721bec0b6898b015a199408ececf05ae36dc08e824e815b04e40ee870f13164a0441180ad105a0b4c962928f0da618840ec416d82720774056882d0e1e05b494782d306e6078e4c58fa516c907761678641269a4cfc38982d306d217dc4bb416d8c42188c387816d0aca4a040ee41398c82207408f813901320db47ce80ad105a1c3c33586230c4205b42af818923be4d1c0eec9ed00da28c20b6c9e700da281a058cf830c823e7450193470abe078a04cc9d303b60da41b782d3047601ac086856502d901ae32f820d1d7a01ac15583d5016202620edc6411f3a4d1c0b6c55f13b2477c4ed4139903a047c09c892f1f0602b4416870f01460b4c94786230c420124523415982723e0c76f8158823f190401c86d325c236447ae92c506d20db416989d313b2090c11d841926722bba056c7a10c8211e40b680ad00721b4c9708d911eba4b141b681db05a502b60568139125e047a09cc36f0271047e08680ad08f219047c189df1dbe28b4051812b0ab20b4c51b82af0f46143421391bb03f2072c1e68061023d02b6056810d03ba3e0c50193470902078e51691df146d07761b6871113a630c423e89d9238a2742086d33f1f822bba056c47903ba04349a6933f05a60da42eb80ad0256018475d410d8a321c3c0868d7a83bb11e40ee89ff090228a4086c4270392072c08641dd83ba4d3499f82d306d204ac48291dc83bb0774240847d08a6477c4ed89ef04ce4c1c16941dd93a60de44df91df14021cfc2bc93070f260b4a0b6c6fb08f220b4320870f250207742518375131608fc94b816d144a25dc31085371f8a1124169863b269a3c845b241dd8c82262c50d86d302d9076e4e9926513b107661008a24837f364422586410e1e06341228ff724f2055c5b28a1b0e26102c14541af831a27f41098a208313009c51d40c78a3606240748081018e10bc0b3902d22c5050e0a18a3282df15b437e87f4807305bc5138039233e288a01cc03902de275c0d782d3144e28940d18959143906be91d8a26807305bc5138729035e38ec01c82d2835f05bc5138655144505be0c68a2321f228940c68a23035e007c0b78a1c835f289422c81af143e1ae4314818d1446275c1b6834f05ba174c51041af831a176c511418d835e009450e89c313ae06fc169818d144a0d2c1618371262e1ecc8ea844508b106fe0d789c313ae009450e81bf092628920dfc34b06da190431086bd05ba22842d58a21105a2342042d21d16c900e622689c31a861c1c042803913ad05b63878713258a0b4c7fb927b02da2d9433280b5023a11ca0decfb5035f2db4512818d8c42275c43d82d304760d3c1b6864114161aec23d82dd10a228844068c08804b022442e802502de2892044c70f01120b4c0d7933f0abe27f40de8a25031a111402441bd835e4cfc387856d10464a044eb80890373068c16941af859a022632081b9035e0b7c02e82431d7a28944fe83c10a5a022450d930708b106be387856d035d06e699f8f830abe288412189fc831b1904387856d10ba0634169805d14420b7c7c181af90464a041b689d6831b21743d9870f0ada4d34411928113ae3f8c5b689c2804b1c3c2b68173004a11620bcc70f00d905ce40690be82df14fc505414382de050c03b930082df05bc8ea81430a6601dc527416f828614c403b89f882bf01dc50a414380ee286208fcd0109e9036e24086d10abe2c2a045c08b0ada005c169409794be434c52e408b85a6297429a840714bd01fe1e8807680db4754012c42301ca0124334811f252e0644013806d1af638a4012907512a201fc0458ea50af61b84753408b804e0db44ec852913a901fe7548eb9090237ea012c4230092047c94b8191004e19a403686f501b63884012812b05ca01fc1c481ba804b064401380db0ae211e4710870108460394024811f252e025c1b782d30cd201b46bd8b6d0c8218e437a83a905be21744068025055a17aa012c5711c42009405084ac804b41bc11d8271004a10040454025804a0ecc0fb85b51be9036e31c86e121c9025e2118049023e0644013866900da35ec7548e1b028637fc83785df01b61b9473083951cf901b65b686390dea104c0bc90d923ce025c03641538dea1b14173409782e6025c04c85b0823f2db403b8669084601245b686390dea054c448837d00db104c86c91e7014a05bc08f806d0cce47a413281ed088e44f445f415386d2108c07280491af64cfc42c8ed521e62db40a9826100c6057a0a9c423009203945b690f306d235ec99f88591daa009c294815302bf0df416940e58092064450486c523aa009c50c80e5144e156c27f8b6d21e2273c4f286c305861bcc0af8a49075226e42e78d231485057e25b859d0daa1f92072ca1923aa009c8e2852914650126072815f032206344e786f506a226e432282af23aa)) (q (ReplayFast.packedGroup 6 0x8400581e68043002474d803f1b9e000c6da80e7025a01641f783ed018a3a5c7468d3d022a39e408c877f0f5600842fe832280432b94071400f807e373c0018db5224a002e0048e9b0006133c6da40098012002c70a80810ada00fc6e780031b6a04b4029800b000634f2005c00b007e373c0018cb91b69002e01f8dcf000636d4073812d006a00240e581510006002c00780768017054400481cb000636d42698e8d07f600ec74e85871d2e00fc6e781050016069c6b380c1114e3a4c3e581f3046217f2005c1510012072c0018db509a63a341fd803b04223a742c38e97007e373c073812d19be378428d80c71a8e002c749805b22ba1f2c1d18db3087a10dc518802101263a842e688df011228ba010ca31004228bc8e8808911bd002e1f388fb089e138c00580550f9d002600480031b6a00fc6e78041000636d401f8dcf00124492020c07705b207ba01ac10708ba0422004c0031b6a00241fd807c8013002474b803f1b9e000c6da80e7025a00d402280411962135408c877f0efa1eac3738e79008e044c72680950002033410e875507ce3a4c6b880d0808f0b6401f8dcf000636d409680451cf217f40288001019a08748b980471d1901060018d3d00123a5c70a857f004d002600180090d5234f2004d1ab001213540018db5007e373c70a827d0082020c6a3843900f9020e01f8dcf000636d4073812d02321ddc3c580828083002426a803f1b9e000c6da80e7025a04643bb878b1c2a31a41ff80411a8e020e3af8e9c808325d476f8ab480133a7404c8e150ae604fa001c00319be423407a83d11a11000e70a8cdf1d3a000c2bb830d1d35000e0868591007e0b6c74e813f09f2385474d8027007e373c097804501fe060c6f080870106422c1f88e9701960fbc28387ed0fe62dbc3bb8041000600243aa9141042203546b3814b0ce1020e74d8e8d0996049a01fc0831c2a3a742b9812b007e04fa03ec4d31d1900fe04d8e9b0106385404080a9028e144c3738e7902760e540e38e5d0f16034c01f8b6f00fa351a040c0cb01023a5a054c12b0106037c0d990690329026e04184fd0b2204ac09f407d80fa033a040c0c9018602f404d8e5d1a8e359c24780dc80fb04ac041814108963a7403e81b11ace114c22b8e971d2634f41f983df07b23a848f38b6480fb02a42b680831c2a05046da81350896378405980e90156026c0e38f390f161e0c6da8de101d2020c0598e9d09a6146c746816700fa02048458d468157020c054844b1d3a337c74b8595089e114c7498d6722aa06dc1d58e8b0236228a054c12b027e04ac0a080831d3a156c2af8d3d20d2289a04dccdf0192030c05e8e5d1a8e359c8a99113086a10ec1464083834a37840548e9b1d3a06ac6b38083013637846da80e902aa403c28d912a81533a7405d856d0b0e3a5c08e81a51bc2146c0d581ad0156359c74580830182114c2b580a90eca1e141b68168823b3a7405d85871d2e13bc749844f035a06940d58d2902d605046f081552095046e36f8304817704ac09281a5035602ec8468db48177419c6f080e91ace020c1a08e9d1a8e061405d80270072156c2aa815a821b337c18640d59cf2086c06a8e3881bf050405940dd99be0944131833f0525035673c8cdf042e08747268e5d22ce0932068c3f5196213bc6e784d502a23a7466f807b0d2e351c06f80d11d2e359c22991590ece1dec418830d1b69033e8ac8d66818b0fa41f68e9307463a32028c22700a102661ff8587196100b68dc802d022102561108050808f0fec0628415045600b40eb80cf18ea450a013c047004e1e5a023c13f238a049c8c48188802b005404c80b1149e152450c40158162108c00a8a17008e23140c440478162005421180d51a86011c3d640158a9203746a18731002a2834023d09b008e06a42c8401581ba02543118731002a38ec4ea833105a503762a48543141d03563878296816318e448e86fd031202c4035817310b902c631c891d0d8a1c1439486fd031202b629e8a18812b025450380992186282204cc09900d6217431187c280cb05d403240898112418204cc47d012a11f450390c31412076c211847d140e1cfc39b806b10b23ef46348ed513a60d247f189fb06da0b0c16986c32706035401c40958a9227ea044c8490e863b0c056404d86fa09e4035885d101a1904334870f0cca028c05a8243011208ec3da91cd055a0ad40fc8207009a4bbc04a836d0132355433784791f3d02661a8921d0e7a339a04acc8113b101360c686d300d621747e586410c0a1854207804d077a049404a85bd13bd0256369806b10b21d0c76a864106da070404a81570ac63e5c4ce8a3116da271204acd69012a352a044c0a3045901ae32080ad1ef60224169806b01320da41b680b1016a03740c6811f25c208ec3da8f4f13b20ab4417834524ca18747a640dd81120b4c03580b10cca1bec08e40b181120b4c03580ad1ef602640df836d06d21c3c4e981e303b902663208f831eba1b4c0df81ae80d7022416980ad0e86190404c906100d63e0c7ae868d26f60d241a78ecf137605144ef406b815a1d0c04c906101120b4c1b4836d1316028c13f89bb04760de403589d90aca043204cc08905a602c41b6898b01460262058c08905a6046c225812b01620df40918ebb03764dcc37380dc82373e0c04482d30236) (ReplayFast.packedGroup 6 0x2faa031c01b06cd0036032800d058e04843b1837d00d90036032832500de3d9c132825303d6176c317800d0172006c7a5808700c617941e8807900ea10440394075875a131404d4073884202bc63d400d864a01bc7b3800d017101be03282f5090e1cbc0f8862f0d9201bc19d80b90c2e01cc15e8f0304e601ec078406f8292020a032c01b00ea3d2c19286c90cea179c2e9809305020b1c17e862f02820c5c79392d700ca0f4419682ed05d201bc048920880eb0c9416382fd029a0d1a036c2c7064a0c5c02e8d6e80cb006c031c6f90f2d017616891f080af279c00a8a0480a70144029846f07820f5c4ef900906d203e40474053838602d4497808b011e277c15788d880a3142c1e69333035613e2012c01b00ee00f41b38003124a33ba00dc6c521e2006c02b8053004a1bd424c83d0803701dc028801b00e9015e0c880b71ff2020400dc2d900ca018c87c80530072430c02b90f91db6014c09f90c3004a1bd4036805d015628bc00d8a4480c7430c169806d21f2018a032d0c300c902067fc807580a600e4861802500ea28cc4ec834b06da29e40b040759db6014c01c813f00ea020429589d081033b6c029813f06960db453c852b000d01d60298edb027e430c29589f880c7014c86180251db6208c526813313c1014e02986a70c7204ac803801d0e19014e029872900ea263c00e8ea10256029a029c0530982054a029cb6d004a01dc029806300da43e45174065804a050a031cb6d00ee43e4031806d1429015e1b6805680c73b6c294802680af01b44f04053a1f22db4028807700a63b6c013852b02f9014e76d80250c7222441b1802713b228bc04e89ed00ae0404169403f85960572012c19100c600fc04080bd004a02f4031809f238a005403588591daa1b141bb806513a20db41bc805306964b947274063832200fc87c80811446471497e8a14807f064401f90f900c62db44e54063817a43e401f824b13c21c3c1a580ba807f00fc0bc80bc807f018c054803f0102027c05f80a909b601da031c03f01021b1404f8063018243c44e840c1813e02f4040855d0da63ebc42f874900c612040e2858309fe001a031c545002900fe03180bd010243e404f80c3018a030412e8b6d007d0316031808121f2027c2a080c08187018c04090f9013e030c06040a9a1f2027c05489e6818714f42a089e68183001c2a2809680c702f4362809f21d60d240318b6d00ee014c1b68a7913f5018e36290eb06920cbc05e80810aba1b4c7d788591daa0db40608b6d00ee018c169930712be284a060c0bd04ba02da05fc5451601020676d8080817b3b6c05e80818102009a05ec0bd218602fc056c0ad13f102fe05e90c321f2293421180e4817b430c0b880770d9243ac284409f816e027c16c8edb00ee02f416990f9142a02fc325836f13c20d2c161902514f21b44511899317c902fe8e88a4c817b106497740bb949a27844a48a14813f10649778edb23a20b6403b802705a6192c04f89e500ae01b44fc409f8c8a0abc76d802700d6217442c880d1daa4c2c7f1806d13a1025e50a8015000d02160e5810b11ba0212047c36d06de025a025c16b011e0dda014cd1f23ee195c88940238052008c07e804a805f00bc209863b013e48e2047c6b305a203ec04740b796da0142059c64d07c102c63128a3e814701ac42e89f7002a3554051892f05a60e4c52340ab86a22812054c0b1140902764f68015145d026e20f802e813315749b140798cea19fc174407180f201c4515803b017e085204ac38502f5024e39786e8810f1a0c7a5408581ee0c5a041c14d01e101661b380588103101c09f40698b3a191c368888310310186124810280b7027c04e405180ee00f2027c5d321f2013c02880d9050a285a028c04f003e001c29b813d00a2036403483cf01050146027801f00a2036450593491432284c4af89fa809f1cec02d80610bce013c2c940618a2a072c05c405b8e763d2c2ed90f9003e03642c685910106129c25283bf00c2038413486e90ba6179c83b80b9123605243d69323264a463418b8dad0a4223a418082e1016d015693e8a4e80a3153c2a680068093008c014812880870214411403d807a010c040403d807a271463389bc808700f402a89c4807b014c20c805b139e00f44e690f9139601ac320885d101a18e4977891d05a6009c157930b009100f602d89cf00a63b7c4e186d30dfa014493489c1008605d435d82590106272c01e92b281071cec193405380a6273404189bd002a43e44e5408380a602064e6805b21f201b44e5405384b202044e086fd00a5020602d89cf139626fc00a89bd238a270c2b386d30c4219344e086bb216642ac01e407d8dfa1cf41b3803d0005016e4e090690e1e07a401387290a7e273202cc9250005015629989c080a30da47d28054808701644e186d3139a1aec02889cb0a664acc4e28349219a010a028c0591386273402880270a2a03b2028c55d0a86014421489bc80b3273402c850d0a7e009a02cc9cd23ba14cc4e2405586da26ea029c01f264901463698f891e01011e4fb80151495011661291fb027900f637e803c8083028c075403f802a26f201ac20b174d00866f281871b79003e6a6819d1b79002e364833a8013007437440038006002474d856f1d39000e004803f05b6003c0048e9b007e373c0018db501ce))) (q (q (ReplayFast.packedGroup 6 0x23c0088091008e00cc00d80388067008c398807900d6217440680c924320b4c33286410cda0ab404886eb006602e437c91c7013a00de636806c8067001c011873100f200f406589490139006e76f80a90812006a008c0230e6201e439d808f000e0db4035885d1e7e216476a801100660b4c11d809d0b4e18ec7e5864100761a4434686c3007a173c0fa809b0dc24e1c2dd803f0152487404985650ff60f1c266816502c600dc723403f8e6201e48e28345007e00e2019cfe3006200cc01e403b8022008c39880790c76001c11d803b0152471498383450072026c01fc95f012500ee39880790e76023c035885910b6217490e8093013a12e476a8f7b06da1594205851d007617c4199803d0b9e026c019938680771bcc03485cf01350046011873100f21cec047863b00d6217440686eb0c82020c05b800700da166c30f809d0d7e00fc049828905a608ec938866b0de216b4156847903be0ebc1d8803b232609bc9b482d9080a0d2405490c7016608e411b81d302c6004201fc06d013a1afc30f90dd272d00ee01e80630d823e141374023805e009c0118025004600fc01780270076010450c8533064a3d2c51985150df2029419680c48083001c1a780028077018c003834f005e009c0118003004b1cc412f4023804600bc013800706da009401d803d0112227403080390aca14348ee8a2e807700ec36480230c9a001c1b68a150d760b1c02080510a664d6c51786d306ee00e2020c5cf12ca0cdc522403b80461934003836d08960d3c310806b0b56217442c82331f9620343a1867908f64dec3468097142218ec2f185cf1da207d42f08a130b8a4e1c2dd927103ca07e45d082ad08f2478c13880a100b6209401d4023800e00940258023140a01ac42c874308f627ea011c00700960db4012834f004600f404482c30d7a22747b280390da224bc522402380960094003834f0d920b1c029837700721b4c01182d30b524cd492182c480471be41e884c30d921064011804080a7012c012802f004e001c1a780b9243a0b4c2d486210819014631080b0809700bc0138007069e012c5048d430e623d2c067404b800e1c64025825f1dba49a402c800300aa1a943598095064a18ec060923080971c6493f8a18807f0344017c03f005e01ba01fc007037248ec01f86210cd2001c1a781a305a608ec02580ad00d6150c42c87430cf227c431a85cf068a27cc06d80568097001c0d182d30ada00fc334807d06f200fc37c83510cd215b405a8007007202641be80a306da3aa201fc56d017900d605a802f8bb600540038025005e00f4025872f00f200d401f85d305a6078404d403f8cb20adc11d9110806b009400380150e76009c3978079009600bc031803f015200f4161836d06020a8c00282d3007215740bf40058dc61be48ee8f450dae0c34002830b006900fe01e8559026600fa017c72f0e7600ba025c72f0e7600bc0654025802a1cec397802500c6033400a873b004e018c00e80870ba615c419282c70d92496c4c1896d1546088c18d40258bb6005439d872f000e00bc013803d007e0dac012403f85460b4a017c0cd00570de405e40259efa189429f8a10802b013c00380590013073c364800d1e960b1c192800908e9001e0618027005627949a4802b13ca030c0138731013e009402889d313c200543218d43000e165c250849d08f2045c01e8359194100ae06180270056013c4f0402b809601444e9802b0072027c2b386d30c9a030c0138c830c4200540448007007a0b1c4ea86bb0a6642cc4ec83490df2479c7228f2b007e0bb4017404b813e012c4f08089064a00f2025c0c3004e027c00f8b748057027c641802a804b320c04f8025007200ae02580d2804b030c01380250e62279439d89e100d621643a1885d0dd6027c044803d058e00ac4ef85cf13ba19e41a486e30f3247ba015c0c3004e1cc44f2805112be274a012c0c3004e072c01282c71e961434289802b00be03dc112405180a601447a5802480a7014c06180270e32279404f873b13c2022401e82c701a61064371918f014a0314795405380a2030c01380d50b1d014602880d50186009c04f89d50a6627648f39269082e06c404681a70b2606d43718c7c80a3030c013871913ca035404f80d913c214342c78089007a0b1c1bc81cb0392014401d80710692014a06ac0c3004e027c2478b74818715b406140d398fe2762068c959004d01be29f8a1480c3228442c835320323f1c769405580aa286200bc22900c1001e4e880d1160a101c00b806f000e14fc58340178ada005c4e840d180de14ec4e840cf80c6000a066c00d016900ae01581cb1e0500ae635858700be03344cb908d0bc600ac6158d18819b31ac846858701e603348e983850a4202e2066c385165a0bfa051c16f00f1006e00d80a280ab006c02a405980360162022c01b0089011e00d80468197006c49240c980363552063c01b021d031600d895c8187006c64240c1803634fa05fc01b262902f600d87968177006c8c040b980361eb205bc01b112902d600d873c815f006c58940ab803630da054c01b1461029e00d8a24813f006c4f1409d8036285a04dc01b148d024e00d8a068123006c4fb408f8036292a041c01b1131020600d8b3080f3006c52740758036312a039c01b168501be00d8b0c80db006c52040658036) (ReplayFast.packedGroup 5 0xd4401980908047005400880230ada005a011c645002a008c013802500d60abc1b7885d10c23cfc3a58399059e0c7401785f1050e07e4679402f804e0094035933b10b900a601e8089002a0044012801680470d247ba80148007005c001400d92b24a04006401580ee0012006c0150009001e00680068043013c003401f81b2001a00ecd6f000d006e3348c94802f19a405a40138cfe001a008c7230e623a0405e400f80221102003c007001e2852003c0070a76004c022800f06f2057a009c045001e005c5f6800f000e4a044ac8013024d005e3878017016a1c3c0039281002a008a00bc00f1786001c37c92811642227456c82c7064a3d2c18688b71a0e2f82009c32900ee00ba007c0070a66153402292f321560012005c02b00ed001e003801d011d001e00384bd0df201fc0474007800e01d400589590155001e00380ab0017023c2a08064800f1c3c2b680c7011d000600083491db20012000c0011c3a06040c983911bca36f488b8e7e800300040a481a11b790006000800706923cec03b89591d92005412d800b0042019c925400b80ee339c00540079a9a003c0cb818b1c3a474c6f240018692004c000800700ee003c178826c800f000400983490036005a000c01306920e1c70e814f01ae07340038349000200244ac8ec9000a02fc1a680151d5202042b280af003e01cc15788a90115007e24b8029041d001e03b803d00ee0d2c1a48ed9000d004e0098e7e803b011429a853b00c9005e00b8004803748a400240158ada01dc1bc80c68023262c063400986260d6c002c011001200d41c08007002a008c00280a900121cbc0478011004e35640498557090248ec1698ea5055e418c7304005800e001400ac36906d604c2002c0150072002400d8379007a1c9c37182e510ea007410f800480371c74004401580460024008872f23a2023c01380930902156c6a1923b05a6027415784ff1cde3ad48e08688801341a400380590022009c0118079000e0db400a86d30aba1c5c42e8f3f101a0024047801b0126007c01882d2803f008c0268078803712042ae87d912be187c04d85cf00d90056008802b007100460118015003e023c00d807900d621744068f3f0dd6004400380590c8218ec00f808f1e96144c28a809d00620b4c11d80ef006e01b42f181f500be028413840378c3e1afc37885ad0cd6077c1d784791a322a8a018c031243207e430f896500d9006e00880071a86006a00ac011004600dc03c8719002a011a01bc02301220044003803b01521be404e804f00b2023c035885d0dd63ccc01b403b804600ce298809c80373d2c02c40118046001c398873b00f2)) (q (ReplayFast.packedGroup 4 0x1dc0158006800b03049aa400380ee3eac00189590ada031c0958077058e0c947a091bb001e496c0f58110800701dc002800d064a000c00b838103a1000e7a58385061a42dc655819b0005003603b8325058e001c6cc925b003a260a002c077000a180c0068013053500360028603001a3f0c00b400d853601da002c14903aa05040024009802e066482f400580ee001400490c1002d002603b8f3b20ea35c403d82730c2e0a6a002c0770fd6017403b82c71e620df400e83168003001494080090152000401080ba8013001411f9279001205dc0134009804200060028375000a004400480790c8201ac42e880d001a000406492190cda256c169400d802a00240538023015200140088079047e024c205818e800300540028011001201e431d8423014e008c0548563097601ac430874b10b61f9c42e880d1f9608fc36986fb001a112c790835101360b4c10c82af06de0f142f5800109ce0a941ce40239f4a0012004c0051f4a00140049229007a322c42487f9011200941229277002a00140088a33144e1bec0114025800a0b4c39092290079008e29b89f900860d4487d840b141100360068fb5000900564c58004801b0054008802900f2008c1698017001a01ac05488591ef6009404985650126102c04e84b90be9009600680a90df6) (q (ReplayFast.packedGroup 2 0xb1c001856d12b2031c095850d003e0c948dd86e90092496c4c183f7003600b40428ac50031000e001898b06ea01dc00384428007001c03b800320ea002c6588f4a80070024003800300ee0b1c19280048013001c03b800922723d2a004c00700ee3d2c09b830c800f001c03b801707020c94004835c800f) (ReplayFast.packedGroup 0 0x80770d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30482 : (runProg 6 (evenMask 217) (s30482,get4 s30482 0) p30482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h116 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30482 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z945 91),(R Z4852 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5798,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2738 117),(R Z7433 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4021 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1143,(R Z5273 u106 106),Z1143,Z1143⟩,⟨Z2038,(R Z6230 u64 64),Z2038,Z2038⟩,⟨Z2901,Z7707,Z2901,Z2901⟩⟩,⟨⟨Z440,(R Z4476 u106 106),Z440,Z440⟩,⟨Z1340,Z5521,Z1340,Z1340⟩,⟨Z2247,(R Z6662 u111 111),Z2247,Z2247⟩,Z3197⟩,⟨⟨Z655,Z4674,Z655,Z655⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5700,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2472,Z7058,Z2472,Z2472⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4871 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z5830,Z1919,Z1919⟩,⟨(R u53 Z2755 53),Z7474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 Z270 86),Z4190,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1176,Z5297,Z1176,Z1176⟩,⟨Z2071,Z6328,Z2071,Z2071⟩,⟨(R u121 Z2931 121),Z7771,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4528,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1406 32),(R Z5547 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6739,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u46 Z671 46),(R Z4768 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u1 Z1668 1),Z5725,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7109,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4892 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1972 u110 110),Z5858,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2808 53),(R Z7536 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4266,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5359,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6454,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z574 68),(R Z4582 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,Z5579,Z1496,Z1496⟩,⟨(R u46 Z2361 46),(R Z6828 u64 64),(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3325⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4789 u78 78) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1765,(R Z5756 u106 106),Z1765,Z1765⟩,⟨Z2639,Z7152,Z2639,Z2639⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),Z5228,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2007,(R Z6100 u64 64),Z2007,Z2007⟩,⟨(R u117 Z2846 117),(R Z7657 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4384 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,Z5383,Z1300,Z1300⟩,⟨Z2200,Z6570,Z2200,Z2200⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨Z609,Z4623,Z609,Z609⟩,⟨Z1533,Z5672,Z1533,Z1533⟩,⟨Z2412,(R Z6970 u64 64),Z2412,Z2412⟩,Z3378⟩,⟨⟨Z873,(R Z4822 u78 78),Z873,Z873⟩,⟨Z1817,(R Z5775 u106 106),Z1817,Z1817⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z7361 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R Z4858 u78 78),Z956,Z956⟩,⟨(R u53 Z1879 53),Z5806,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z7441 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4026 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,Z5278,Z1153,Z1153⟩,⟨Z2052,Z6262,Z2052,Z2052⟩,⟨Z2905,(R Z7738 u111 111),Z2905,Z2905⟩⟩,⟨⟨Z464,Z4486,Z464,Z464⟩,⟨(R u91 Z1375 91),Z5526,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2268 u60 60),(R Z6678 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u46 Z659 46),Z4688,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1611 32),(R Z5708 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2499,Z7070,Z2499,Z2499⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4876 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R Z7482 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4214 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1180,Z5306,Z1180,Z1180⟩,⟨Z2077,(R Z6346 u64 64),Z2077,Z2077⟩,⟨(R u121 Z2939 121),(R (R Z7795 u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4546,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5552,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u46 Z2349 46),Z6769,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z734 79),(R (R Z4774 u78 78) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1698 65),Z5733,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,(R Z7117 u64 64),Z2579,Z2579⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4897 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),Z5868,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7577 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4282,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5366,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),Z6474,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u68 Z583 68),Z4590,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u46 Z2365 46),Z6848,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3337⟩,⟨⟨(R u79 Z791 79),(R Z4794 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1782,(R Z5761 u106 106),Z1782,Z1782⟩,⟨Z2658,Z7250,Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3986 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),Z5250,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨Z2859,(R Z7666 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z4394,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,Z5393,Z1311,Z1311⟩,⟨Z2215,Z6602,Z2215,Z2215⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨(R Z622 u15 15),Z4642,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨(R Z2423 u15 15),(R Z7006 u111 111),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3386⟩,⟨⟨(R u86 Z891 86),(R (R Z4839 u78 78) u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1827 4),(R Z5782 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2715 116),(R (R Z7396 u64 64) u111 111),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4862 u78 78) u106 106),Z970,Z970⟩,⟨(R u117 Z1903 117),Z5817,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z7448,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4034 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,Z5285,Z1161,Z1161⟩,⟨Z2059,Z6294,Z2059,Z2059⟩,⟨(R u57 Z2917 57),(R Z7751 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4510,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),Z5535,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u124 Z2278 124),(R (R Z6708 u64 64) u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3230⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R u32 Z1618 32),(R Z5715 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2503 u110 110) u111 111),Z7074,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4881 u78 78),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u46 Z1942 46),Z5843,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2784 117),(R Z7511 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4230,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1202 32),(R Z5330 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2081,Z6370,Z2081,Z2081⟩,⟨(R u121 Z2943 121),(R Z7822 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4554 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,Z5564,Z1464,Z1464⟩,⟨(R u46 Z2353 46),Z6783,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z742 79),(R Z4778 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1720,Z5741,Z1720,Z1720⟩,⟨Z2585,Z7128,Z2585,Z2585⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),Z5194,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z7611 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4298,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5374 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z590 68),Z4600,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,(R Z5663 u106 106),Z1506,Z1506⟩,⟨(R u46 Z2370 46),Z6863,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3352⟩,⟨⟨(R u1 Z814 1),(R Z4814 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5766 u106 106),Z1802,Z1802⟩,⟨(R u116 Z2696 116),Z7295,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4004 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),Z5260,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2026,Z6150,Z2026,Z2026⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7681 u64 64),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨Z2230,(R Z6626 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z639 79),Z4650,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,Z5685,Z1568,Z1568⟩,⟨(R u46 Z2456 46),(R Z7015 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3417⟩,⟨⟨(R u86 Z901 86),(R Z4843 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1848 68),Z5789,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z7403,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4867 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z5822,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7456,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,(R Z4043 u78 78),Z250,Z250⟩,⟨Z1169,Z5292,Z1169,Z1169⟩,⟨Z2065,Z6314,Z2065,Z2065⟩,⟨(R u57 Z2922 57),(R Z7760 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4520,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5543 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,(R Z3235 u64 64)⟩,⟨⟨(R u46 Z667 46),Z4718,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5719,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2507,Z7087,Z2507,Z2507⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4885 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,Z5849,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7530 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨Z1218,Z5352,Z1218,Z1218⟩,⟨(R u57 Z2089 57),(R Z6400 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R (R Z7841 u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4564 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z5568,Z1472,Z1472⟩,⟨(R u46 Z2357 46),Z6797,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3304⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4783 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1760 u106 106),Z5748,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z7139,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1113 86),Z5207,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1998,(R Z6028 u64 64),Z1998,Z1998⟩,⟨(R u117 Z2836 117),(R Z7642 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4312,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R Z5378 u106 106),Z1288,Z1288⟩,⟨Z2194,Z6538,Z2194,Z2194⟩,(R u124 Z3091 124)⟩,⟨⟨Z605,Z4618,Z605,Z605⟩,⟨(R u32 Z1513 32),(R Z5667 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2404,(R Z6916 u64 64),Z2404,Z2404⟩,Z3372⟩,⟨⟨(R u65 Z845 65),(R Z4818 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z5770 u106 106),Z1813,Z1813⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7304 u111 111),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4013 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5267,Z1129,Z1129⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u116 Z2892 116),(R Z7696 u64 64),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5406,Z1336,Z1336⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6642 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z645,Z4666,Z645,Z645⟩,⟨(R u79 Z1593 79),Z5692,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2463,(R (R Z7035 u64 64) u111 111),Z2463,Z2463⟩,Z3424⟩,⟨⟨Z917,(R Z4848 u78 78),Z917,Z917⟩,⟨(R u68 Z1857 68),Z5794,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z7423,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),(R Z4854 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5800,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2739 117),Z7434,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4022 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5275 u106 106),Z1146,Z1146⟩,⟨Z2042,(R Z6232 u64 64),Z2042,Z2042⟩,⟨(R u116 Z2902 116),(R Z7711 u64 64),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨(R u91 Z1368 91),(R Z5522 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2249,(R Z6664 u111 111),Z2249,Z2249⟩,Z3199⟩,⟨⟨(R u46 Z656 46),Z4676,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1607 32),Z5703,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2479 u64 64),(R Z7065 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4872 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5831,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z7476 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4198,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,Z5302,Z1177,Z1177⟩,⟨Z2072,Z6330,Z2072,Z2072⟩,⟨(R u121 Z2932 121),(R Z7779 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4532,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5549 u106 106),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6745 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u46 Z672 46),(R Z4770 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u65 Z1689 65),Z5728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4893 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z5862,Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z7538 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4273 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5361,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z577 68),(R Z4584 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1497,Z5582,Z1497,Z1497⟩,⟨(R u46 Z2362 46),Z6839,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3331⟩,⟨⟨Z758,(R Z4790 u78 78),Z758,Z758⟩,⟨Z1771,(R Z5757 u106 106),Z1771,Z1771⟩,⟨(R u116 Z2645 116),(R Z7157 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3967,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),Z5233,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2009,Z6110,Z2009,Z2009⟩,⟨(R u117 Z2847 117),(R Z7659 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z384,Z4388,Z384,Z384⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨(R u86 Z1535 86),Z5673,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2413,(R Z6981 u64 64),Z2413,Z2413⟩,Z3382⟩,⟨⟨Z879,(R Z4824 u78 78),Z879,Z879⟩,⟨Z1818,(R Z5778 u106 106),Z1818,Z1818⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z7367 u111 111),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R (R Z4859 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),Z5809,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z7443 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4028 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,Z5280,Z1154,Z1154⟩,⟨Z2055,Z6272,Z2055,Z2055⟩,⟨Z2909,(R Z7740 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z487 u78 78),Z4490,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1378 91),Z5527,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2273,(R Z6680 u111 111),Z2273,Z2273⟩,(R Z3208 u110 110)⟩,⟨⟨Z660,Z4690,Z660,Z660⟩,⟨(R u32 Z1612 32),(R Z5709 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2500,Z7071,Z2500,Z2500⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4877 u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u46 Z1935 46),Z5838,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2781 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z309 79),Z4218,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1181,Z5308,Z1181,Z1181⟩,⟨Z2078,(R Z6348 u64 64),Z2078,Z2078⟩,⟨(R u121 Z2940 121),Z7797,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4548,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u124 Z1435 124),Z5557,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2350 46),Z6779,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3292⟩,⟨⟨(R u79 Z736 79),(R Z4775 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z5734,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2580,Z7119,Z2580,Z2580⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4899 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R Z7587 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4286,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5369,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2147 46),(R Z6490 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z586 68),Z4592,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1501 32),Z5656,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2366 46),(R Z6853 u111 111),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3339⟩,⟨⟨(R u79 Z793 79),(R Z4795 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1787,(R Z5762 u106 106),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z7252,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3988 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1122 86),Z5251,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2022,Z6130,Z2022,Z2022⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7672 u64 64),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4395,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z5395,Z1313,Z1313⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,Z3105⟩,⟨⟨(R Z623 u15 15),Z4644,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u32 Z1555 32),Z5679,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2425 u15 15),Z7009,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3390⟩,⟨⟨(R u86 Z895 86),(R Z4840 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1831 4),(R Z5784 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z7400,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z4863 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z5818,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7450 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,(R Z4036 u78 78),Z225,Z225⟩,⟨Z1162,Z5288,Z1162,Z1162⟩,⟨Z2060,Z6302,Z2060,Z2060⟩,⟨(R u57 Z2918 57),(R Z7753 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4514 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5540,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u124 Z2285 124),Z6723,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3232 u64 64)⟩,⟨⟨Z664,Z4706,Z664,Z664⟩,⟨(R u32 Z1620 32),(R Z5716 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7079 u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4882 u78 78),Z1023,Z1023⟩,⟨Z1951,Z5845,Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z7513,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4234,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u86 Z1209 86),Z5333,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2082,Z6377,Z2082,Z2082⟩,⟨(R u121 Z2944 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4556 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z5565,Z1469,Z1469⟩,⟨(R u46 Z2354 46),Z6784,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3298⟩,⟨⟨(R u79 Z743 79),(R Z4779 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1729,Z5742,Z1729,Z1729⟩,⟨(R u116 Z2600 116),Z7129,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),(R Z5198 u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1986,Z5994,Z1986,Z1986⟩,⟨(R u117 Z2833 117),Z7634,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5375 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 Z2154 46),Z6514,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z592 68),Z4604,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R Z5664 u106 106),Z1507,Z1507⟩,⟨(R u46 Z2372 46),(R Z6871 u111 111),(R u46 Z2372 46),(R u46 Z2372 46)⟩,Z3353⟩,⟨⟨(R u1 Z817 1),(R Z4815 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z5767 u106 106),Z1803,Z1803⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7296,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4008 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),Z5261,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2027 u111 111),(R Z6166 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7686 u64 64) u111 111),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,Z5399,Z1330,Z1330⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6628 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z640 79),Z4652,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u91 Z1590 91),Z5686,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2458 46),(R Z7021 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3418⟩,⟨⟨(R u86 Z903 86),(R Z4844 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1851 68),Z5790,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z7408 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4868 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z5824,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R Z7458 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4044 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1173,Z5293,Z1173,Z1173⟩,⟨Z2066,Z6318,Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R Z7762 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4522,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5544 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u46 Z2299 46),Z6736,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3237⟩,⟨⟨(R u46 Z668 46),Z4720,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5721,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7090,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4887 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1966,Z5852,Z1966,Z1966⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7531,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4250,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1221 86),(R Z5353 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R (R Z7847 u64 64) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4566 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z5570,Z1473,Z1473⟩,⟨(R u46 Z2358 46),(R Z6805 u64 64),(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4785 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1761,Z5752,Z1761,Z1761⟩,⟨(R Z2634 u52 52),(R Z7142 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1114 86),Z5224,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u117 Z2843 117),(R Z7649 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1290,(R Z5380 u106 106),Z1290,Z1290⟩,⟨Z2195,(R Z6565 u64 64),Z2195,Z2195⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨Z606,Z4620,Z606,Z606⟩,⟨(R u32 Z1516 32),(R Z5668 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2406,Z6938,Z2406,Z2406⟩,Z3373⟩,⟨⟨(R u65 Z849 65),(R Z4819 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5772 u106 106),Z1814,Z1814⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z7306 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4014 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z5268 u106 106),Z1135,Z1135⟩,⟨Z2032,Z6212,Z2032,Z2032⟩,⟨Z2893,Z7697,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z430 65),Z4420,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5410,Z1337,Z1337⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6650 u64 64),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z650 u78 78),Z4668,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1595 79),Z5693,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2465 46),Z7053,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3425⟩,⟨⟨Z924,(R (R Z4849 u78 78) u106 106),Z924,Z924⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z7424,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R Z4855 u78 78),Z950,Z950⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z7435,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4023 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1150,(R Z5276 u106 106),Z1150,Z1150⟩,⟨Z2044,Z6234,Z2044,Z2044⟩,⟨(R u116 Z2903 116),(R (R Z7731 u64 64) u111 111),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z461,Z4482,Z461,Z461⟩,⟨(R u91 Z1370 91),Z5524,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2264,(R Z6670 u64 64),Z2264,Z2264⟩,(R Z3205 u110 110)⟩,⟨⟨Z657,Z4678,Z657,Z657⟩,⟨(R u32 Z1608 32),Z5704,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2497,(R Z7067 u64 64),Z2497,Z2497⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4874 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1925,Z5833,Z1925,Z1925⟩,⟨(R u53 Z2758 53),(R Z7478 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4206,Z281,Z281⟩,⟨Z1178,Z5303,Z1178,Z1178⟩,⟨Z2073,(R Z6338 u111 111),Z2073,Z2073⟩,⟨(R u121 Z2933 121),(R Z7784 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4536,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5550 u106 106),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R Z2346 u110 110),(R Z6747 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u79 Z732 79),(R Z4772 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7112,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4894 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),Z5864,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),(R Z7545 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4274 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),Z5362,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u68 Z580 68),(R Z4586 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,Z5586,Z1498,Z1498⟩,⟨(R u46 Z2363 46),Z6842,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3333⟩,⟨⟨(R u32 Z774 32),(R Z4791 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1773,(R Z5759 u106 106),Z1773,Z1773⟩,⟨(R u116 Z2646 116),(R (R Z7171 u64 64) u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3982 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),(R Z5248 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2010,Z6114,Z2010,Z2010⟩,⟨(R u117 Z2848 117),Z7660,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,Z4390,Z387,Z387⟩,⟨Z1305,Z5389,Z1305,Z1305⟩,⟨Z2210,(R Z6598 u64 64),Z2210,Z2210⟩,(R u124 Z3097 124)⟩,⟨⟨Z619,Z4628,Z619,Z619⟩,⟨(R u86 Z1544 86),Z5675,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2415,(R Z6991 u64 64),Z2415,Z2415⟩,Z3384⟩,⟨⟨(R Z885 u22 22),(R Z4825 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),(R Z5779 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z7369 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R (R Z4860 u78 78) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1887 53),Z5812,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),Z7444,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4030 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5281,Z1158,Z1158⟩,⟨Z2056,(R Z6290 u64 64),Z2056,Z2056⟩,⟨(R u57 Z2914 57),(R Z7747 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4498,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1379 91),Z5530,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u124 Z2274 124),(R Z6686 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u46 Z661 46),Z4692,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1614 32),(R Z5710 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7072,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4878 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z7492,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4220,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1182,Z5309,Z1182,Z1182⟩,⟨Z2079,Z6358,Z2079,Z2079⟩,⟨(R u121 Z2941 121),(R Z7800 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4550,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),Z5558,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2351 46),Z6781,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3293⟩,⟨⟨(R u79 Z737 79),(R Z4776 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),Z7120,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),(R Z4900 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1981,Z5958,Z1981,Z1981⟩,⟨(R u53 Z2820 53),(R Z7596 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2148 46),(R Z6492 u64 64),(R u46 Z2148 46),(R u46 Z2148 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z587 68),Z4594,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1503 32),Z5661,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u46 Z2367 46),(R Z6855 u64 64),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3341⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4797 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1796,(R Z5763 u106 106),Z1796,Z1796⟩,⟨(R u116 Z2693 116),(R Z7254 u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3994 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1123 86),Z5256,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2024 u111 111),Z6134,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7677 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4398,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z637 79),Z4646,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1557 32),Z5680,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,Z3412⟩,⟨⟨(R u86 Z897 86),(R Z4841 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1833 4),(R Z5785 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z7401,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z4864 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5819,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R Z7452 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,(R Z4041 u78 78),Z228,Z228⟩,⟨Z1163,Z5290,Z1163,Z1163⟩,⟨Z2061,Z6306,Z2061,Z2061⟩,⟨(R u57 Z2920 57),(R Z7756 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4516 u106 106),Z493,Z493⟩,⟨(R (R u91 Z1390 91) u123 123),Z5541,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u124 Z2287 124),Z6725,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u46 Z665 46),Z4708,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 Z1623 32),Z5717,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2505 u111 111),(R Z7081 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3831,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4883 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5846,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7514,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4238,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u86 Z1211 86),Z5334,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2083,Z6379,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7834 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4558 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z5566,Z1470,Z1470⟩,⟨(R u46 Z2355 46),(R Z6790 u111 111),(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z745 79),(R Z4780 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨(R u116 Z2602 116),(R Z7136 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),Z5201,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨(R u117 Z2834 117),Z7637,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4308,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5376 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6530 u64 64),Z2189,Z2189⟩,(R u57 Z3013 57)⟩,⟨⟨Z595,Z4614,Z595,Z595⟩,⟨Z1510,(R Z5665 u106 106),Z1510,Z1510⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,Z3355⟩,⟨⟨(R u65 Z840 65),(R (R Z4816 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5768 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2699 116),Z7297,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4010 u78 78) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),Z5264,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2028 u111 111),(R Z6168 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u116 Z2890 116),Z7688,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨(R (R Z2238 u111 111) u123 123),Z6630,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z641 79),Z4656,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5687,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2459,(R Z7026 u64 64),Z2459,Z2459⟩,Z3420⟩,⟨⟨(R u86 Z908 86),(R Z4845 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1853 68),Z5791,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z7410 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4869 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z7460 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z257 86),(R Z4046 u78 78),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1174,Z5294,Z1174,Z1174⟩,⟨Z2067,Z6319,Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R (R Z7767 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4524,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1394,(R Z5545 u106 106),Z1394,Z1394⟩,⟨Z2321,Z6737,Z2321,Z2321⟩,Z3246⟩,⟨⟨Z669,Z4730,Z669,Z669⟩,⟨(R (R u32 Z1630 32) u64 64),Z5723,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4888 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨Z2806,Z7533,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z4252,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1224 86),Z5355,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2121 121),(R Z6448 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z564 4),(R Z4570 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨(R u46 Z2359 46),Z6821,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4787 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5753 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2635 u52 52),(R Z7144 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3884,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1115 86),(R Z5225 u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2002,Z6078,Z2002,Z2002⟩,⟨(R u117 Z2844 117),(R Z7651 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4380,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,(R Z5381 u106 106),Z1296,Z1296⟩,⟨Z2196,(R Z6566 u64 64),Z2196,Z2196⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨Z607,Z4621,Z607,Z607⟩,⟨Z1519,(R Z5670 u106 106),Z1519,Z1519⟩,⟨Z2407,Z6953,Z2407,Z2407⟩,Z3375⟩,⟨⟨Z859,(R Z4820 u78 78),Z859,Z859⟩,⟨Z1815,(R Z5773 u106 106),Z1815,Z1815⟩,⟨(R u116 Z2704 116),Z7308,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3689⟩⟩,⟨⟨⟨Z175,(R Z4016 u78 78),Z175,Z175⟩,⟨Z1137,(R Z5269 u106 106),Z1137,Z1137⟩,⟨Z2033,Z6214,Z2033,Z2033⟩,⟨Z2895,(R Z7702 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5414,Z1338,Z1338⟩,⟨Z2242,(R Z6652 u64 64),Z2242,Z2242⟩,Z3158⟩,⟨⟨Z653,Z4670,Z653,Z653⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5696,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u46 Z2467 46),Z7056,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3427⟩,⟨⟨(R Z938 u27 27),(R Z4850 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5796,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R Z4857 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),Z5805,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z7436,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4024 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,Z5277,Z1151,Z1151⟩,⟨Z2046,Z6246,Z2046,Z2046⟩,⟨(R u116 Z2904 116),Z7735,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z462,Z4484,Z462,Z462⟩,⟨(R u91 Z1373 91),Z5525,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2267 u60 60),(R Z6672 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3206⟩,⟨⟨Z658,Z4686,Z658,Z658⟩,⟨(R u32 Z1609 32),Z5707,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2498,Z7068,Z2498,Z2498⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4875 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1929 46),Z5834,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2759 53),(R Z7480 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4210,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1179,Z5305,Z1179,Z1179⟩,⟨Z2076,(R Z6340 u111 111),Z2076,Z2076⟩,⟨(R u121 Z2934 121),(R Z7788 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4538,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5551,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R Z2347 u111 111),Z6764,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u79 Z733 79),(R Z4773 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1694 65),Z5731,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7113,Z2560,Z2560⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4896 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u110 110),Z5865,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R Z7558 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4275 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5363 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2131 u106 106),Z6472,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z581 68),(R Z4588 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R Z5653 u106 106),Z1499,Z1499⟩,⟨(R u46 Z2364 46),(R Z6847 u64 64),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3335⟩,⟨⟨(R Z780 u15 15),(R Z4792 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1777,(R Z5760 u106 106),Z1777,Z1777⟩,⟨(R u116 Z2649 116),(R Z7237 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3984 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1120 86),Z5249,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2013,Z6122,Z2013,Z2013⟩,⟨Z2857,Z7661,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),Z4393,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z5390,Z1310,Z1310⟩,⟨Z2212,(R Z6600 u64 64),Z2212,Z2212⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R Z621 u15 15),Z4634,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5676,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2418,(R Z7000 u64 64),Z2418,Z2418⟩,Z3385⟩,⟨⟨Z888,(R Z4838 u78 78),Z888,Z888⟩,⟨(R u4 Z1825 4),(R Z5781 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z7382 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R (R Z4861 u78 78) u106 106),Z966,Z966⟩,⟨(R u117 Z1900 117),Z5816,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z7447,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4032 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,Z5283,Z1160,Z1160⟩,⟨Z2058,(R Z6292 u64 64),Z2058,Z2058⟩,⟨(R u57 Z2916 57),Z7749,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4506,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1381 91),(R Z5532 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u124 Z2276 124),(R Z6688 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3211⟩,⟨⟨(R u46 Z662 46),Z4702,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 Z1617 32),(R Z5713 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7073,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4879 u78 78),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u46 Z1939 46),Z5842,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7504,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4222,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1191 32),Z5312,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2080,Z6362,Z2080,Z2080⟩,⟨(R u121 Z2942 121),(R Z7805 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨(R u46 Z2352 46),Z6782,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z739 79),(R Z4777 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z7123,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),(R Z4903 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1982,Z5966,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7597,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4294,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5373 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u46 Z2149 46),Z6494,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z589 68),Z4596,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1504 32),Z5662,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2368 46),(R Z6860 u111 111),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3351⟩,⟨⟨Z811,(R Z4798 u78 78),Z811,Z811⟩,⟨Z1797,(R Z5764 u106 106),Z1797,Z1797⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z7256 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3996 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),(R Z5258 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2025 u111 111),Z6138,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2883 u64 64),(R Z7679 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4400,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5397,Z1326,Z1326⟩,⟨Z2224,(R Z6618 u111 111),Z2224,Z2224⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z638 79),Z4648,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1562 32),Z5681,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2455 46),(R Z7013 u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3413⟩,⟨⟨Z899,(R Z4842 u78 78),Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z5788 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7402,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z4866 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),Z5821,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),Z7453,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4042 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1165,Z5291,Z1165,Z1165⟩,⟨Z2064,Z6310,Z2064,Z2064⟩,⟨(R u57 Z2921 57),(R Z7758 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4518,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5542 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2290 u106 106),Z6732,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z666,Z4714,Z666,Z666⟩,⟨(R u32 Z1627 32),Z5718,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2506 u110 110),Z7086,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4884 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,Z5848,Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z7522,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,Z4246,Z330,Z330⟩,⟨(R u86 Z1212 86),Z5338,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2086 57),(R Z6398 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R Z7836 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R Z4562 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,Z5567,Z1471,Z1471⟩,⟨(R u46 Z2356 46),(R Z6792 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z748 79),(R Z4782 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1744,Z5746,Z1744,Z1744⟩,⟨Z2611,Z7137,Z2611,Z2611⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1110 86),Z5206,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨(R u117 Z2835 117),(R Z7640 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5377 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,(R Z6532 u64 64),Z2190,Z2190⟩,(R u124 Z3090 124)⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R u32 Z1512 32),(R Z5666 u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2403,(R Z6900 u64 64),Z2403,Z2403⟩,Z3359⟩,⟨⟨(R u65 Z843 65),(R Z4817 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5769 u106 106),Z1808,Z1808⟩,⟨(R u124 (R u116 Z2700 116) 124),Z7298,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4012 u78 78) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),Z5266,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2029 u111 111),Z6202,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u116 Z2891 116),(R Z7694 u111 111),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z5402,Z1335,Z1335⟩,⟨(R Z2239 u123 123),Z6634,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z644,Z4658,Z644,Z644⟩,⟨(R u91 Z1592 91),Z5691,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2461,(R Z7030 u64 64),Z2461,Z2461⟩,Z3422⟩,⟨⟨Z914,(R Z4847 u78 78),Z914,Z914⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5792,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2729 53),Z7414,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4870 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z5827,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),(R Z7473 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4048 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1175,Z5296,Z1175,Z1175⟩,⟨Z2070,Z6326,Z2070,Z2070⟩,⟨(R u57 Z2929 57),Z7770,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z523,Z4526,Z523,Z523⟩,⟨(R u32 Z1405 32),(R Z5546 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6738,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u46 Z670 46),Z4732,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),Z5724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7107,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4890 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1971 u110 110),Z5856,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2807 53),Z7534,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4258,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),Z5356,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),Z6450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z566 4),(R Z4574 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,Z5575,Z1495,Z1495⟩,⟨(R u46 Z2360 46),Z6823,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3317⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4788 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1764 u106 106),(R Z5754 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2636 u52 52),(R Z7151 u64 64),(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),Z5227,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2003,Z6080,Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z7652,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4382 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z5382,Z1299,Z1299⟩,⟨Z2198,(R Z6568 u64 64),Z2198,Z2198⟩,(R u124 Z3094 124)⟩,⟨⟨Z608,Z4622,Z608,Z608⟩,⟨(R u86 Z1531 86),(R Z5671 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2409,(R Z6958 u64 64),Z2409,Z2409⟩,Z3376⟩,⟨⟨Z864,(R Z4821 u78 78),Z864,Z864⟩,⟨Z1816,(R Z5774 u106 106),Z1816,Z1816⟩,⟨(R u116 Z2705 116),(R Z7342 u64 64),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4020 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1141,(R Z5270 u106 106),Z1141,Z1141⟩,⟨Z2035,(R Z6222 u111 111),Z2035,Z2035⟩,⟨(R u116 Z2896 116),(R Z7704 u64 64),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z436,(R Z4474 u106 106),Z436,Z436⟩,⟨Z1339,Z5417,Z1339,Z1339⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,(R Z3180 u64 64)⟩,⟨⟨Z654,Z4671,Z654,Z654⟩,⟨(R u91 Z1597 91),Z5697,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2469 46),Z7057,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3428⟩,⟨⟨(R Z941 u27 27),(R Z4851 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),Z5797,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z7431 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30482 ok30482)
