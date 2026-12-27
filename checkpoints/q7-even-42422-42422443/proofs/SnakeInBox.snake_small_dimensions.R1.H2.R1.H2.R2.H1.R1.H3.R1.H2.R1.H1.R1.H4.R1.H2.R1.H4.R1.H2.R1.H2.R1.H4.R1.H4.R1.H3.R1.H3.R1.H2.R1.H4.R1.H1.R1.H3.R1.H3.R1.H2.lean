import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s15896 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15033368628) (lf 155659) (lf 155659)) (node (lf 1515697) (lf 140749300023344) (lf 1515697) (lf 1515697)) (lf 1941707) (lf 8926494764)) (node (node (lf 1433743) (lf 112156897607756) (lf 1433743) (lf 1433743)) (lf 51132727140421) (lf 2023543) (lf 8926462036)) (node (node (lf 1269901) (lf 9371981935014948159574) (lf 1269901) (lf 1269901)) (lf 52232775720983) (lf 3293461) (lf 6711361580)) (node (node (lf 11745452171) (lf 7969732107153134878732) (lf 11745452171) (lf 11745452171)) (lf 1827035) (lf 3391835) (lf 8486421103894734667822))) (node (node (node (lf 1351813) (lf 123158993141818) (lf 1351813) (lf 1351813)) (node (lf 97926090784102505085681668) (lf 1153049061244076102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523751535) (lf 1144009971790233646)) (node (node (lf 1543675923) (lf 1035951073288568908) (lf 1543675923) (lf 1543675923)) (lf 14966988999) (lf 13872496543863466033208) (lf 123159933132890)) (node (node (lf 14899396750) (lf 1080983765658763354) (lf 14899396750) (lf 14899396750)) (lf 66526426882133) (lf 3162407) (lf 139646433132588)) (node (node (lf 1071952929991475342) (lf 1153029266276384782) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1153045214430691536) (lf 3408231) (lf 9371909855430677545006))) (node (node (node (lf 1253511) (lf 117654455763002) (lf 1253511) (lf 1253511)) (lf 4899528773) (lf 13577312605488510992432) (lf 117656670355514)) (node (node (lf 14429642899) (lf 117656066375764) (lf 14429642899) (lf 14429642899)) (lf 15101206729) (lf 14093884496544365527102) (lf 8926462052)) (node (node (lf 55528894341157) (lf 1144046255204073572) (lf 55528894341157) (lf 55528894341157)) (lf 52232909840411) (lf 3391803) (lf 8053882924)) (node (node (lf 3557187619) (lf 1153018271696814102) (lf 3557187619) (lf 3557187619)) (lf 128108608413863) (lf 3252619) (lf 1144009971320455214))) (node (node (node (lf 9597722763) (lf 15033401402) (lf 9597722763) (lf 9597722763)) (lf 15638012101) (lf 679987) (lf 1035940073407561804)) (node (node (lf 14564139161) (lf 131949717749844) (lf 14564139161) (lf 14564139161)) (lf 14430134419) (lf 3383707) (lf 139646903238780)) (node (node (lf 3825606697) (lf 990876587061379098) (lf 3825606697) (lf 3825606697)) (lf 123709890977997) (lf 3260743) (lf 95665833541678)) (node (node (lf 135251876954262) (lf 7674728330355460833316) (lf 135251876954262) (lf 135251876954262)) (lf 66528037642281) (lf 3408255) (lf 15033073716)))) (node (node (node (node (lf 1204363) (lf 139646433263668) (lf 1204363) (lf 1204363)) (node (lf 17181376688) (lf 1153030368069730352) (lf 17181376688) (lf 17181376688)) (lf 7584194661) (lf 95666437521454)) (node (node (lf 5435957263) (lf 1144026463994544204) (lf 5435957263) (lf 5435957263)) (lf 100344827939109294114947140) (lf 8523800679) (lf 139646433132549)) (node (node (lf 14832279693) (lf 1144031961552978006) (lf 14832279693) (lf 14832279693)) (lf 103367511432038939215151126) (lf 3277079) (lf 8321974316)) (node (node (lf 11068532857727317475340) (lf 7674638245168773726220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 123710025212121) (lf 3539291) (lf 9371864819434403758126))) (node (node (node (lf 319495) (lf 112158508154938) (lf 319495) (lf 319495)) (lf 112163609419908) (lf 17114734831) (lf 8926167092)) (node (node (lf 10134659219) (lf 1035940072803582028) (lf 10134659219) (lf 10134659219)) (lf 14966907023) (lf 1007707) (lf 1144034160575987717)) (node (node (lf 19327623192) (lf 1144034160576266330) (lf 19327623192) (lf 19327623192)) (lf 12691760790363645214744) (lf 3440941) (lf 117656066375724)) (node (node (lf 62125695672361) (lf 1153049057485979662) (lf 62125695672361) (lf 62125695672361)) (lf 811043) (lf 3391851) (lf 8855419035764380090414))) (node (node (node (lf 1646725) (lf 117656066375738) (lf 1646725) (lf 1646725)) (lf 5436416069) (lf 9445818464107210014928) (lf 126452763508794)) (node (node (lf 2214797335) (lf 1080983764853276756) (lf 2214797335) (lf 2214797335)) (lf 16174948497) (lf 1153061709118554334) (lf 126452763656294)) (node (node (lf 10846892702916925472774) (lf 1080990362728530022) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 104576584816600607743361050) (lf 3522875) (lf 131949449314348)) (node (node (lf 31339638579221) (lf 1153018271965249562) (lf 31339638579221) (lf 31339638579221)) (lf 9076843046387410583718) (lf 3449251) (lf 8053538868))) (node (node (node (lf 1155085) (lf 1080990361923141690) (lf 1155085) (lf 1155085)) (lf 1663051) (lf 1728691) (lf 1144026464464650316)) (node (node (lf 1270046982567772170) (lf 1008926177660452950) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 46734814781461) (lf 3260681) (lf 963865983540641836)) (node (node (lf 11879653543) (lf 118753900298272) (lf 11879653543) (lf 11879653543)) (lf 1826911) (lf 3178833) (lf 963865983540740142)) (node (node (lf 1405154423310975000) (lf 8560172045895129923620) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 909421) (lf 3539327) (lf 8322187316)))) (node (node (node (node (lf 7158066364012550996100) (lf 131949717749812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 13356277955) (lf 1153042462697816112) (lf 13356277955) (lf 13356277955)) (lf 8389501029) (lf 963865983540641797)) (node (node (lf 3288604689) (lf 963882478497087564) (lf 3288604689) (lf 3288604689)) (lf 114912724033677) (lf 2089207) (lf 123159664697430)) (node (node (lf 10403111055) (lf 123159933026394) (lf 10403111055) (lf 10403111055)) (lf 119311441649815) (lf 3244315) (lf 1080976068271767596)) (node (node (lf 34637770711055) (lf 1153030365653811212) (lf 34637770711055) (lf 34637770711055)) (lf 123709890961617) (lf 3342687) (lf 95665833803822))) (node (node (node (lf 1368199) (lf 15033073722) (lf 1368199) (lf 1368199)) (lf 14430052551) (lf 16040911023) (lf 8053489671)) (node (node (lf 10182981044251920580612) (lf 9372026965513663807564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1071978771065127054) (lf 14020088513050675347548) (lf 15033475192)) (node (node (lf 2617548835) (lf 126458870595686) (lf 2617548835) (lf 2617548835)) (lf 123159866687688) (lf 3309873) (lf 1080983764853276716)) (node (node (lf 11879702697) (lf 8191093040436098662420) (lf 11879702697) (lf 11879702697)) (lf 107598678076773038304280644) (lf 3441009) (lf 123156980236334))) (node (node (node (lf 1384601) (lf 1035947767908483130) (lf 1384601) (lf 1384601)) (lf 7047094345) (lf 974965) (lf 8926494778)) (node (node (lf 3825410069) (lf 15033204820) (lf 3825410069) (lf 3825410069)) (lf 8855446076609772716176) (lf 17248952545) (lf 131950321827952)) (node (node (lf 11745419427) (lf 1144040757646032998) (lf 11745419427) (lf 11745419427)) (lf 9224371956933029609626) (lf 3350935) (lf 139646433460268)) (node (node (lf 11363716796102272647188) (lf 101159230963744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 66527500755045) (lf 3391869) (lf 963882476215304244))) (node (node (node (lf 918813498284261508) (lf 131949449314362) (lf 918813498284261508) (lf 918813498284261508)) (lf 14698520779) (lf 8121131093) (lf 119852807913477)) (node (node (lf 1269907) (lf 1035951073959657558) (lf 1269907) (lf 1269907)) (lf 51132995510293) (lf 3244301) (lf 95665565057068)) (node (node (lf 12416589993) (lf 972874283179769904) (lf 12416589993) (lf 12416589993)) (lf 15101321435) (lf 3424597) (lf 1035923578652409902)) (node (node (lf 34638576050203) (lf 8191291207615796346916) (lf 34638576050203) (lf 34638576050203)) (lf 909411) (lf 112159112134700) (lf 117656066375732)))) (node (node (node (node (lf 303109) (lf 139646433460276) (lf 303109) (lf 303109)) (node (lf 55531042021443) (lf 999917870841004094) (lf 55531042021443) (lf 55531042021443)) (lf 8389500973) (lf 95666437914670)) (node (node (lf 11879456911) (lf 981896877006602316) (lf 11879456911) (lf 11879456911)) (lf 8117504253868195217548) (lf 66528440295481) (lf 1080981567239487574)) (node (node (lf 10335993998) (lf 1035947769116541018) (lf 10335993998) (lf 10335993998)) (lf 9076798002144061571222) (lf 3244321) (lf 119852807913516)) (node (node (lf 97318524477583) (lf 140747018076174) (lf 97318524477583) (lf 97318524477583)) (lf 1013431976714764496) (lf 3424613) (lf 963865984480493614))) (node (node (node (lf 335879) (lf 8322187322) (lf 335879) (lf 335879)) (lf 127008023044291) (lf 1974385) (lf 139646903238708)) (node (node (lf 10256777027746147745798) (lf 981902372551442516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1513254010118275088) (lf 14020088513050675347548) (lf 139653010145285)) (node (node (lf 11208532131) (lf 139653010145400) (lf 11208532131) (lf 11208532131)) (lf 1008925627905540248) (lf 3227961) (lf 15033401388)) (node (node (lf 16174686353) (lf 1153035863748902932) (lf 16174686353) (lf 16174686353)) (lf 57731273252903) (lf 3391859) (lf 1080959576134516782))) (node (node (node (lf 1006739467) (lf 1144034160575987770) (lf 1006739467) (lf 1006739467)) (lf 14564270279) (lf 974931) (lf 963882479369502796)) (node (node (lf 5973155865) (lf 139653010145364) (lf 5973155865) (lf 5973155865)) (lf 6107619411) (lf 3260675) (lf 8926494840)) (node (node (lf 1384489) (lf 139646433460344) (lf 1384489) (lf 1384489)) (lf 51133398294605) (lf 3227973) (lf 123156979679278)) (node (node (lf 101167016493206) (lf 140751447654432) (lf 101167016493206) (lf 101167016493206)) (lf 62129454227529) (lf 3506557) (lf 112158239719476))) (node (node (node (lf 11745239183) (lf 139646433427514) (lf 11745239183) (lf 11745239183)) (lf 14698504387) (lf 8389566517) (lf 15033073671)) (node (node (lf 14698111115) (lf 1035945568885309526) (lf 14698111115) (lf 14698111115)) (lf 1761367) (lf 3244303) (lf 6711312428)) (node (node (lf 3154485291) (lf 6051198665889813790732) (lf 3154485291) (lf 3154485291)) (lf 1843423) (lf 3178841) (lf 1144009971319914542)) (node (node (lf 94905178124557991190806554) (lf 1153018272770555942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811051) (lf 9060515884) (lf 119854821228596))))) (node (node (node (node (node (lf 548875) (lf 15033401396) (lf 548875) (lf 548875)) (node (lf 2105529) (lf 7674728336952530599984) (lf 2105529) (lf 2105529)) (lf 1958091) (lf 139646432804869)) (node (node (lf 1187857) (lf 1080976068271833164) (lf 1187857) (lf 1187857)) (lf 44535388872717) (lf 8523817079) (lf 8322187269)) (node (node (lf 14832328845) (lf 1080981566635507798) (lf 14832328845) (lf 14832328845)) (lf 48934106488855) (lf 3162391) (lf 126450682773548)) (node (node (lf 24741897609229) (lf 8117306059743079727116) (lf 24741897609229) (lf 24741897609229)) (lf 17114587351) (lf 3440987) (lf 8855355985369596788782))) (node (node (node (lf 1613957) (lf 1035940071326974010) (lf 1613957) (lf 1613957)) (node (lf 97926681079912863791333380) (lf 1153049061915164752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584210991) (lf 1144009971319816199)) (node (node (lf 1812111379) (lf 123158993535052) (lf 1812111379) (lf 1812111379)) (lf 14027382927) (lf 13872496542763149099064) (lf 119855693725786)) (node (node (lf 122056126677134) (lf 9372026973210245202010) (lf 122056126677134) (lf 122056126677134)) (lf 66526426882073) (lf 3227943) (lf 117654455762988)) (node (node (lf 1450033) (lf 1153030365788028942) (lf 1450033) (lf 1450033)) (lf 827491) (lf 3424615) (lf 1008926174976098350))) (node (node (node (lf 1187973) (lf 1035945568885194810) (lf 1187973) (lf 1187973)) (lf 5436416071) (lf 111225344864161882050265136) (lf 119855693643834)) (node (node (lf 14429642899) (lf 1144031961552699476) (lf 14429642899) (lf 14429642899)) (lf 16174948553) (lf 115457101795695841518534718) (lf 8926494820)) (node (node (lf 88253503491431971867082756) (lf 8322482276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 50033349713947) (lf 3440955) (lf 8322318380)) (node (node (lf 3959840787) (lf 1153029266813255702) (lf 3959840787) (lf 3959840787)) (lf 9076870068535266394310) (lf 3375481) (lf 117653516009524))) (node (node (node (lf 10403029131) (lf 139653010145338) (lf 10403029131) (lf 10403029131)) (lf 14564335817) (lf 111830139851395718072385586) (lf 112159112495180)) (node (node (lf 1269787) (lf 1144046255204073556) (lf 1269787) (lf 1269787)) (lf 14698569923) (lf 3178761) (lf 139646433460231)) (node (node (lf 7046832169) (lf 140747823931418) (lf 7046832169) (lf 7046832169)) (lf 15101305051) (lf 3342663) (lf 1144009971319865390)) (node (node (lf 1515577) (lf 7969876235535350530084) (lf 1515577) (lf 1515577)) (lf 128108541313192) (lf 3441023) (lf 6711574580)))) (node (node (node (node (lf 1335443) (lf 126452159529012) (lf 1335443) (lf 1335443)) (node (lf 1597507) (lf 8117504237917893689392) (lf 1597507) (lf 1597507)) (lf 8389533805) (lf 95666437570606)) (node (node (lf 2214731789) (lf 1008923977966075980) (lf 2214731789) (lf 2214731789)) (lf 100344827939109294114947084) (lf 8523800663) (lf 139646903238740)) (node (node (lf 1810581) (lf 1144031961553010774) (lf 1810581) (lf 1810581)) (lf 103367511405016791359471638) (lf 3326231) (lf 139646432919596)) (node (node (lf 1433647) (lf 8117360102938608271372) (lf 1433647) (lf 1433647)) (lf 123710025212113) (lf 3162463) (lf 963865983540953134))) (node (node (node (lf 581639) (lf 1144026463994478650) (lf 581639) (lf 581639)) (lf 1630279) (lf 1974511) (lf 126452763508788)) (node (node (lf 46732801122323) (lf 9371981929517390020684) (lf 46732801122323) (lf 46732801122323)) (lf 1071978771065159878) (lf 1007675) (lf 1144034161046044762)) (node (node (lf 19327623184) (lf 126458870415460) (lf 19327623184) (lf 19327623184)) (lf 12691900403601495359512) (lf 3457325) (lf 1144031961552699436)) (node (node (lf 62125695672337) (lf 7231862348601457147924) (lf 62125695672337) (lf 62125695672337)) (lf 1892579) (lf 3457387) (lf 981880384332185646))) (node (node (node (lf 1253521) (lf 1144031961552699450) (lf 1253521) (lf 1253521)) (lf 5973286981) (lf 9445818464107209818288) (lf 126452897726522)) (node (node (lf 3825410071) (lf 119854821228628) (lf 3825410071) (lf 3825410071)) (lf 132506252353741) (lf 1148555360443678942) (lf 126452763689062)) (node (node (lf 10847144907794660253702) (lf 9372026979807314968678) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 104576584825607806998102042) (lf 3162431) (lf 1144046255204073516)) (node (node (lf 31339638464533) (lf 972862187813453850) (lf 31339638464533) (lf 31339638464533)) (lf 9076870067985174806694) (lf 3187075) (lf 8321974324))) (node (node (node (lf 42334217707533) (lf 126451891093562) (lf 42334217707533) (lf 42334217707533)) (lf 6107537483) (lf 1126035161941164210) (lf 1144026463994478599)) (node (node (lf 1270064574753816586) (lf 981902374564741206) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 51133264076869) (lf 3293449) (lf 95664222879788)) (node (node (lf 12416524455) (lf 120952923586592) (lf 12416524455) (lf 12416524455)) (lf 69825364451415) (lf 3244369) (lf 981880382318657582)) (node (node (lf 1405189058262794264) (lf 1153029267752779812) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 893027) (lf 95666437472263) (lf 139646433132596)))) (node (node (node (node (lf 1089541) (lf 1144046255204073524) (lf 1089541) (lf 1089541)) (node (lf 14161584323) (lf 1153043562209460272) (lf 14161584323) (lf 14161584323)) (lf 7315693645) (lf 963865986695086126)) (node (node (lf 5436088337) (lf 963882478765523020) (lf 5436088337) (lf 5436088337)) (lf 121510062301325) (lf 16577781975) (lf 123159664312327)) (node (node (lf 14966546583) (lf 123159933059162) (lf 14966546583) (lf 14966546583)) (lf 118211661586583) (lf 3277083) (lf 112158239719468)) (node (node (lf 91277957943850287122169894) (lf 1153035863212032012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 141302345474265) (lf 3514795) (lf 1144009971320127534))) (node (node (node (lf 1630343) (lf 126450682986554) (lf 1630343) (lf 1630343)) (lf 15503794375) (lf 2089199) (lf 8321925125)) (node (node (lf 83572884127876) (lf 112158508515404) (lf 83572884127876) (lf 83572884127876)) (lf 1071978770662473870) (lf 1711436586065756268) (lf 15033368583)) (node (node (lf 2885984291) (lf 131956428701808) (lf 2885984291) (lf 2885984291)) (lf 1008925627905540248) (lf 3375413) (lf 1144034160575987756)) (node (node (lf 11879702673) (lf 1153018271562596372) (lf 11879702673) (lf 11879702673)) (lf 107598678076773038304280612) (lf 3457393) (lf 123156980269102))) (node (node (node (lf 1646745) (lf 1080983764853276730) (lf 1646745) (lf 1646745)) (lf 7047159881) (lf 958547) (lf 139646903238714)) (node (node (lf 5972893717) (lf 131956428636244) (lf 5972893717) (lf 5972893717)) (lf 1728595) (lf 141304291786976) (lf 1144046255204073477)) (node (node (lf 15503515811) (lf 131949717815408) (lf 15503515811) (lf 15503515811)) (lf 9224362949183415074970) (lf 3547567) (lf 95661404356654)) (node (node (lf 12416508055) (lf 118753161887776) (lf 12416508055) (lf 12416508055)) (lf 66528037642343) (lf 3416479) (lf 981896874993221684))) (node (node (node (lf 1171471) (lf 131949717749818) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 8121131061) (lf 119855693643860)) (node (node (lf 1269899) (lf 123159664590934) (lf 1269899) (lf 1269899)) (lf 102762974726248130400632900) (lf 3326221) (lf 95665833492524)) (node (node (lf 15637815465) (lf 990888681689284656) (lf 15637815465) (lf 15637815465)) (lf 15101321435) (lf 3473749) (lf 1080959575597203502)) (node (node (lf 11585104751532957909034) (lf 8117540260117842952228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 909387) (lf 8926167084) (lf 1144031961552699444)))) (node (node (node (node (lf 565253) (lf 112155823800378) (lf 565253) (lf 565253)) (node (lf 46734412161093) (lf 140751984590910) (lf 46734412161093) (lf 46734412161093)) (lf 7315497005) (lf 1080959577006932014)) (node (node (lf 14026940559) (lf 981896877275037772) (lf 14026940559) (lf 14026940559)) (lf 8707800064226900869260) (lf 66527500640313) (lf 117656066375685)) (node (node (lf 122056126677134) (lf 1035947769384976474) (lf 122056126677134) (lf 122056126677134)) (lf 9076798002144061472918) (lf 3277089) (lf 15033073708)) (node (node (lf 792729753094504590) (lf 1153012773601722382) (lf 792729753094504590) (lf 792729753094504590)) (lf 1153045214564942040) (lf 3457381) (lf 8855401021365870575662))) (node (node (node (lf 204817) (lf 139646433132602) (lf 204817) (lf 204817)) (lf 15503909063) (lf 62129856913489) (lf 139646432870407)) (node (node (lf 1252047977019793414) (lf 1035945568885194836) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 1513271052884049936) (lf 14093884496544902529118) (lf 139653010202750)) (node (node (lf 29140078338083) (lf 139653010145404) (lf 29140078338083) (lf 29140078338083)) (lf 123159866572952) (lf 3277113) (lf 139653010145324)) (node (node (lf 1080961229026295952) (lf 1153042460818767892) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 108203214782563847118798918) (lf 3424627) (lf 1080959576402952238))) (node (node (node (lf 1812045835) (lf 15033204794) (lf 1812045835) (lf 1812045835)) (lf 15638012103) (lf 974899) (lf 963882479503720524)) (node (node (lf 10268893333) (lf 139646433263700) (lf 10268893333) (lf 10268893333)) (lf 5839151171) (lf 3326211) (lf 139646903238776)) (node (node (lf 3288670247) (lf 140752723230734) (lf 3288670247) (lf 3288670247)) (lf 68725718605909) (lf 3162439) (lf 1035923578652360750)) (node (node (lf 135252279705766) (lf 140752253059104) (lf 135252279705766) (lf 135252279705766)) (lf 62129454227497) (lf 3539325) (lf 112158508154932))) (node (node (node (lf 1187983) (lf 139646433460282) (lf 1187983) (lf 1187983)) (lf 14698504331) (lf 7852564565) (lf 8926298196)) (node (node (lf 10403094669) (lf 117655798054998) (lf 10403094669) (lf 10403094669)) (lf 48934106587207) (lf 3260687) (lf 8321925164)) (node (node (lf 3959791659) (lf 1153002877862707212) (lf 3959791659) (lf 3959791659)) (lf 17114603743) (lf 3227993) (lf 7896125293534955274286)) (node (node (lf 69823216705583) (lf 1153030367398641702) (lf 69823216705583) (lf 69823216705583)) (lf 614443) (lf 126452763508780) (lf 119855089664052))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139653010145332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2105521) (lf 8117450194722365145136) (lf 2105521) (lf 2105521)) (lf 1958059) (lf 139646903238700)) (node (node (lf 1140973581) (lf 112158239785036) (lf 1140973581) (lf 1140973581)) (lf 51132727140365) (lf 8121147495) (lf 8926494804)) (node (node (lf 1810587) (lf 9372026971011221946454) (lf 1810587) (lf 1810587)) (lf 52232641372183) (lf 3211543) (lf 131948912001068)) (node (node (lf 11068532859376786292772) (lf 8191093036038052151308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1827031) (lf 3473755) (lf 918829989548884014))) (node (node (node (lf 122887) (lf 1080976068271767610) (lf 122887) (lf 122887)) (lf 918844288368394372) (lf 8523735143) (lf 8925954100)) (node (node (lf 3422724115) (lf 1144037464345657420) (lf 3422724115) (lf 3422724115)) (lf 14966988943) (lf 1024123) (lf 1035947769988956250)) (node (node (lf 158331889188880) (lf 119855089909850) (lf 158331889188880) (lf 158331889188880)) (lf 66526426865737) (lf 3309863) (lf 1080981565829988396)) (node (node (lf 62125695688749) (lf 1153035863346249742) (lf 62125695688749) (lf 62125695688749)) (lf 843875) (lf 3457383) (lf 981880382990008366))) (node (node (node (lf 1253509) (lf 1080981565829988410) (lf 1253509) (lf 1253509)) (lf 5973286983) (lf 13577312605488510795824) (lf 15033475130)) (node (node (lf 1761431) (lf 119853479051348) (lf 1761431) (lf 1761431)) (lf 16175079633) (lf 1153061709118619886) (lf 139646903238756)) (node (node (lf 92370051022980) (lf 139646433427556) (lf 92370051022980) (lf 92370051022980)) (lf 104576584825608357357961290) (lf 3473723) (lf 139646433263660)) (node (node (lf 1466531) (lf 1153035863883120662) (lf 1466531) (lf 1466531)) (lf 9076870068535266394278) (lf 3408249) (lf 15032860724))) (node (node (node (lf 13624254603) (lf 126450683117626) (lf 13624254603) (lf 13624254603)) (lf 15638077641) (lf 2023635) (lf 112159112527948)) (node (node (lf 50031738707987) (lf 139646433427540) (lf 50031738707987) (lf 50031738707987)) (lf 14698569875) (lf 3211529) (lf 95661404307500)) (node (node (lf 7046897705) (lf 96763667415072) (lf 7046897705) (lf 7046897705)) (lf 14832853197) (lf 3457357) (lf 918829986595946542)) (node (node (lf 66524279119913) (lf 8117450188125295378468) (lf 66524279119913) (lf 66524279119913)) (lf 1080992019110232232) (lf 3473791) (lf 131948912214068)))) (node (node (node (node (lf 1597587) (lf 1144040757645852724) (lf 1597587) (lf 1597587)) (node (lf 4765294659) (lf 1153035865627951152) (lf 4765294659) (lf 4765294659)) (lf 7584194637) (lf 918829990421299246)) (node (node (lf 3288473613) (lf 8486466156383682871372) (lf 3288473613) (lf 3288473613)) (lf 100344827939107644646129676) (lf 7986798679) (lf 139646433132551)) (node (node (lf 1810573) (lf 123159932862554) (lf 1810573) (lf 1810573)) (lf 103367511432038389123694614) (lf 3162395) (lf 112155823800364)) (node (node (lf 26941189349415) (lf 1153018271025725452) (lf 26941189349415) (lf 26941189349415)) (lf 141302345490653) (lf 3244383) (lf 981880382318870574))) (node (node (node (lf 1171591) (lf 117653516222522) (lf 1171591) (lf 1171591)) (lf 12027664485213765386246) (lf 16175194287) (lf 8053489669)) (node (node (lf 46732801155093) (lf 1080976068808933452) (lf 46732801155093) (lf 46732801155093)) (lf 999913480043151502) (lf 2089211) (lf 1144034160575987719)) (node (node (lf 158331889188880) (lf 15033368676) (lf 158331889188880) (lf 158331889188880)) (lf 123709622509769) (lf 3522861) (lf 123159932780588)) (node (node (lf 11215841098488869093392) (lf 7674584206371291693076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1859779) (lf 3285391) (lf 981880384600621102))) (node (node (node (lf 1384593) (lf 123159932780602) (lf 1384593) (lf 1384593)) (lf 7047028805) (lf 9445818464106941382832) (lf 131950321729594)) (node (node (lf 5972893719) (lf 119855089664084) (lf 5972893719) (lf 5972893719)) (lf 132506252353737) (lf 17249067249) (lf 1144040758115811430)) (node (node (lf 11342766243) (lf 126452159676518) (lf 11342766243) (lf 11342766243)) (lf 9224371956933029675210) (lf 3211583) (lf 8322482220)) (node (node (lf 11363716797751741530148) (lf 96761184387104) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1908841) (lf 3219847) (lf 139646432919604))) (node (node (node (lf 9887652990688889487364) (lf 126452159529018) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 6107521035) (lf 8389599349) (lf 117653516222469)) (node (node (lf 1270064576834265106) (lf 981902374833176662) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 51133264076821) (lf 3326217) (lf 1035923578652311596)) (node (node (lf 15637749927) (lf 17180680224) (lf 15637749927) (lf 15637749927)) (lf 192420910940246) (lf 3260753) (lf 123156979728430)) (node (node (lf 1515689) (lf 7969930278730879074340) (lf 1515689) (lf 1515689)) (lf 893003) (lf 95666437472300) (lf 123159664312372)))) (node (node (node (node (lf 106501) (lf 8322482228) (lf 106501) (lf 106501)) (node (lf 14161600707) (lf 1153049059767681072) (lf 14161600707) (lf 14161600707)) (lf 7315693613) (lf 963865983540641799)) (node (node (lf 5436219409) (lf 9371909871923351961676) (lf 5436219409) (lf 5436219409)) (lf 121509793800333) (lf 2023655) (lf 117656670470230)) (node (node (lf 14966546575) (lf 1144037465285181530) (lf 14966546575) (lf 14966546575)) (lf 135804116066455) (lf 3178785) (lf 112158508154924)) (node (node (lf 91277957880799342247591950) (lf 1153049057351761932) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141302345474257) (lf 3375461) (lf 8043744282121173909550))) (node (node (node (lf 139271) (lf 131948912214074) (lf 139271) (lf 139271)) (lf 14430036163) (lf 17114718383) (lf 8926494772)) (node (node (lf 1237015) (lf 1144026463994839116) (lf 1237015) (lf 1237015)) (lf 1712209) (lf 1711436586065756252) (lf 15033491576)) (node (node (lf 3422871587) (lf 131956428734576) (lf 3422871587) (lf 3422871587)) (lf 123159866687640) (lf 3424565) (lf 15033204780)) (node (node (lf 16174686383) (lf 972858889278570516) (lf 16174686383) (lf 16174686383)) (lf 107598678076771388835266596) (lf 3482023) (lf 95665833934894))) (node (node (node (lf 1646761) (lf 119854821228602) (lf 1646761) (lf 1646761)) (lf 13490512069) (lf 958515) (lf 139646432919559)) (node (node (lf 3825475609) (lf 15033368660) (lf 3825475609) (lf 3825475609)) (lf 5839167571) (lf 3195139) (lf 1144046255673950320)) (node (node (lf 15503581351) (lf 1144046255204139120) (lf 15503581351) (lf 15503581351)) (lf 9224371956382669815962) (lf 3490115) (lf 918829986595897390)) (node (node (lf 12013854871) (lf 17180377120) (lf 12013854871) (lf 12013854871)) (lf 62129454243881) (lf 3441021) (lf 123158993141812))) (node (node (node (lf 1215980696489771014) (lf 1144046255204073530) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1794251) (lf 8389566565) (lf 119852807913479)) (node (node (lf 1794203) (lf 123159664623702) (lf 1794203) (lf 1794203)) (lf 102762974726248130400632852) (lf 3162383) (lf 1144009971319816236)) (node (node (lf 15637881001) (lf 118753900298302) (lf 15637881001) (lf 15637881001)) (lf 15101321431) (lf 3490133) (lf 95665565155374)) (node (node (lf 11585104751532957843482) (lf 8191327236412815376420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 909355) (lf 6711246853) (lf 123159932780596)))) (node (node (node (node (lf 1155205) (lf 963882476215304250) (lf 1155205) (lf 1155205)) (node (lf 55531042054213) (lf 1153049061109858372) (lf 55531042054213) (lf 55531042054213)) (lf 16175177933) (lf 95666438078510)) (node (node (lf 14026940557) (lf 9371927886321861476428) (lf 14026940557) (lf 14026940557)) (lf 8707854109071898132620) (lf 13872496543863466164312) (lf 117656066375687)) (node (node (lf 14899429526) (lf 9371981937213971415130) (lf 14899429526) (lf 14899429526)) (lf 9076798001593970114710) (lf 3359011) (lf 6711574572)) (node (node (lf 1071953480082866318) (lf 1153018271159943182) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1153045214564942032) (lf 3506533) (lf 963865985822670894))) (node (node (node (lf 598033) (lf 981902372551442490) (lf 598033) (lf 598033)) (lf 8486466154191170060422) (lf 62129454063665) (lf 112159112134714)) (node (node (lf 1253527) (lf 1080981565829988436) (lf 1253527) (lf 1253527)) (lf 15101206733) (lf 14093884496544902529086) (lf 139653010145287)) (node (node (lf 29140078370853) (lf 126452159529060) (lf 29140078370853) (lf 29140078370853)) (lf 1794139) (lf 3309881) (lf 126450683117612)) (node (node (lf 1466419) (lf 1153049057888632852) (lf 1466419) (lf 1466419)) (lf 108203214782563847118798886) (lf 3473779) (lf 95665834098734))) (node (node (node (lf 2885787659) (lf 126458870415418) (lf 2885787659) (lf 2885787659)) (lf 14027399365) (lf 811091) (lf 981896877879017548)) (node (node (lf 14563877015) (lf 126452159529044) (lf 14563877015) (lf 14563877015)) (lf 14698602707) (lf 3416479) (lf 139646433427463)) (node (node (lf 3825541159) (lf 140754333843470) (lf 3825541159) (lf 3825541159)) (lf 68725718605901) (lf 3211591) (lf 1080959575597154350)) (node (node (lf 135252279705750) (lf 140753058463776) (lf 135252279705750) (lf 135252279705750)) (lf 66527500738633) (lf 3359103) (lf 1144026463994478644))) (node (node (node (lf 11745222795) (lf 963882476215369804) (lf 11745222795) (lf 11745222795)) (lf 1679437) (lf 7852564533) (lf 126452763508820)) (node (node (lf 1269909) (lf 1035945570093285462) (lf 1269909) (lf 1269909)) (lf 52232775721031) (lf 3195157) (lf 139646432870444)) (node (node (lf 3959808043) (lf 140746883858444) (lf 3959808043) (lf 3959808043)) (lf 14967070935) (lf 3277145) (lf 8043699246124900122670)) (node (node (lf 174826577149998) (lf 1153049059096592422) (lf 174826577149998) (lf 174826577149998)) (lf 109412288176133264657432618) (lf 131950321729580) (lf 1144034160575987764))))) (node (node (node (node (node (lf 1597573) (lf 8053882932) (lf 1597573) (lf 1597573)) (node (lf 17248493745) (lf 1153029268558086192) (lf 17248493745) (lf 17248493745)) (lf 1663147) (lf 139646432804871)) (node (node (lf 2214731791) (lf 112158508220492) (lf 2214731791) (lf 2214731791)) (lf 51132458639373) (lf 8121147479) (lf 8322187271)) (node (node (lf 1220749) (lf 117656066654294) (lf 1220749) (lf 1220749)) (lf 103367511432038939215151174) (lf 3227927) (lf 8053538860)) (node (node (lf 11068532859376786292748) (lf 7231916387398939181068) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 2089183) (lf 3490139) (lf 918829989817319470))) (node (node (node (lf 188423) (lf 112158239719482) (lf 188423) (lf 188423)) (lf 109964384813188) (lf 8523735087) (lf 112159112134708)) (node (node (lf 1812127763) (lf 1144026463994675276) (lf 1812127763) (lf 1812127763)) (lf 13624729743) (lf 1040507) (lf 1080983766262743130)) (node (node (lf 158331889188880) (lf 1144034160576233562) (lf 158331889188880) (lf 158331889188880)) (lf 66526426865689) (lf 3375405) (lf 117655797940268)) (node (node (lf 62125695688745) (lf 1153040261392826382) (lf 62125695688745) (lf 62125695688745)) (lf 811075) (lf 3359083) (lf 8486484154289517969454))) (node (node (node (lf 1384581) (lf 117655797940282) (lf 1384581) (lf 1384581)) (lf 7047028807) (lf 132506789224625) (lf 8926298170)) (node (node (lf 1677910037) (lf 1035947767908483156) (lf 1677910037) (lf 1677910037)) (lf 15101206673) (lf 1153061709118619870) (lf 1080990363332509798)) (node (node (lf 1368103) (lf 139646433460324) (lf 1368103) (lf 1368103)) (lf 104576584825608357357961242) (lf 3506491) (lf 1144040757645852716)) (node (node (lf 1466515) (lf 1153042460952985622) (lf 1466515) (lf 1466515)) (lf 8781695141208057757862) (lf 3424633) (lf 131948912001076))) (node (node (node (lf 10403045515) (lf 8322318394) (lf 10403045515) (lf 10403045515)) (lf 15638143177) (lf 2023603) (lf 1144026463994478597)) (node (node (lf 50031738707979) (lf 139646433460308) (lf 50031738707979) (lf 50031738707979)) (lf 48933972369477) (lf 3227913) (lf 918829986595848236)) (node (node (lf 11342766245) (lf 6644285472) (lf 11342766245) (lf 11342766245)) (lf 15101305037) (lf 3490125) (lf 95663149236270)) (node (node (lf 66524279119897) (lf 8191237164420267802660) (lf 66524279119897) (lf 66524279119897)) (lf 131957033337000) (lf 3506559) (lf 8053751860)))) (node (node (node (node (lf 1597603) (lf 131949449314356) (lf 1597603) (lf 1597603)) (node (lf 97322144410151951708749891) (lf 1153040263674527792) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7584194605) (lf 95666437783598)) (node (node (lf 5435957261) (lf 8855401037858544992332) (lf 5435957261) (lf 5435957261)) (lf 114912724082829) (lf 17114783959) (lf 981902375437156438)) (node (node (lf 120956615032972) (lf 1035951074228093018) (lf 120956615032972) (lf 120956615032972)) (lf 122610110881991) (lf 3195163) (lf 112156897542188)) (node (node (lf 34637904994343) (lf 1153029266142167052) (lf 34637904994343) (lf 34637904994343)) (lf 123710025179345) (lf 3318163) (lf 1080959575597416494))) (node (node (node (lf 1237127) (lf 119852807913530) (lf 1237127) (lf 1237127)) (lf 12027736542807803314182) (lf 1958119) (lf 8926462004)) (node (node (lf 10182836929063844724740) (lf 1080976069077368908) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1071978771065159822) (lf 2056411) (lf 126458870415367)) (node (node (lf 158331889188880) (lf 126458870562918) (lf 158331889188880) (lf 158331889188880)) (lf 123709622509721) (lf 3457327) (lf 119853479051308)) (node (node (lf 11216124826914795094032) (lf 8117306064141126238228) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 57731139018789) (lf 3408241) (lf 9371927869829187059758))) (node (node (node (lf 1646737) (lf 119853479051322) (lf 1646737) (lf 1646737)) (lf 5973352521) (lf 9445818463007429755056) (lf 8926462010)) (node (node (lf 2214797333) (lf 1144034160575987796) (lf 2214797333) (lf 2214797333)) (lf 132506252353681) (lf 17249067233) (lf 1144040757645852679)) (node (node (lf 11745435815) (lf 1144040757646000230) (lf 11745435815) (lf 11745435815)) (lf 9224371956933029675162) (lf 3244351) (lf 139646433427500)) (node (node (lf 11363716797751741530132) (lf 140749299908640) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 62129454243941) (lf 3375485) (lf 112155823800372))) (node (node (node (lf 9887797105876965343236) (lf 1144040757645852730) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1679563) (lf 8121131109) (lf 117656670355540)) (node (node (lf 1270064576834265098) (lf 9371927891819419615318) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 48933972254741) (lf 3195149) (lf 1080959575597105196)) (node (node (lf 12416524453) (lf 972867686110003236) (lf 12416524453) (lf 12416524453)) (lf 192422991355990) (lf 3342673) (lf 95664222978094)) (node (node (lf 1515673) (lf 8117504231320823922724) (lf 1515673) (lf 1515673)) (lf 892971) (lf 8925954092) (lf 117655797940276)))) (node (node (node (node (lf 172037) (lf 139646433427508) (lf 172037) (lf 172037)) (node (lf 8338874188302428700867) (lf 990910671452045374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8389501005) (lf 981880385204600878)) (node (node (lf 9731956877) (lf 8855419052257054507084) (lf 9731956877) (lf 9731956877)) (lf 8707854109071898132676) (lf 2023639) (lf 1035945570965700694)) (node (node (lf 14966513807) (lf 1035947767908565082) (lf 14966513807) (lf 14966513807)) (lf 8191327264458147414166) (lf 3211553) (lf 1144026463994478636)) (node (node (lf 91277957943850287122169870) (lf 1153003977508569102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 141302345441489) (lf 3391845) (lf 1008923975952810030))) (node (node (node (lf 204807) (lf 8053751866) (lf 204807) (lf 204807)) (lf 15503777987) (lf 1958063) (lf 139646432870405)) (node (node (lf 1252013892092182534) (lf 1144026463994871884) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 62127843418129) (lf 1711436586065690716) (lf 15033475196)) (node (node (lf 87650737709102135901454371) (lf 15033401464) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 119311374549144) (lf 3473717) (lf 15033368620)) (node (node (lf 16174686377) (lf 1153029266679037972) (lf 16174686377) (lf 16174686377)) (lf 65427989127207) (lf 3359091) (lf 1035923580129165358))) (node (node (node (lf 7379454317793767374980) (lf 119855089664058) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 14027399367) (lf 974947) (lf 112155823800327)) (node (node (lf 5972959257) (lf 15033401428) (lf 5972959257) (lf 5972959257)) (lf 6107603027) (lf 3227907) (lf 1144046255204073479)) (node (node (lf 8486285992611741450374) (lf 1144046255204171888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1810525) (lf 3195205) (lf 963865983540690990)) (node (node (lf 16577257623) (lf 140750642249760) (lf 16577257623) (lf 16577257623)) (lf 66528037642341) (lf 3473789) (lf 1080976068271767604))) (node (node (node (lf 9961448974183116652550) (lf 8322482234) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1663115) (lf 8389566549) (lf 15033475156)) (node (node (lf 14698111123) (lf 1144037465016746070) (lf 14698111123) (lf 14698111123)) (lf 102762974726246480931749908) (lf 3211535) (lf 112155286732844)) (node (node (lf 1400875) (lf 140751984681048) (lf 1400875) (lf 1400875)) (lf 15101321431) (lf 3424599) (lf 95665833590830)) (node (node (lf 11585104749883086422042) (lf 8191345250811324891172) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 811083) (lf 6711246855) (lf 1080983764853276724)))) (node (node (node (node (lf 1220741) (lf 981896874993221690) (lf 1220741) (lf 1220741)) (node (lf 55531042086981) (lf 1153035867104346182) (lf 55531042086981) (lf 55531042086981)) (lf 7584211047) (lf 95666438111278)) (node (node (lf 14027202705) (lf 123158993338444) (lf 14027202705) (lf 14027202705)) (lf 8707854109071898083468) (lf 13872496543863466164280) (lf 1144031961552699399)) (node (node (lf 14899429518) (lf 1080983765390327898) (lf 14899429518) (lf 14899429518)) (lf 1777753) (lf 3227941) (lf 131948912214060)) (node (node (lf 1071953480082833550) (lf 1153022669206519822) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1153045214564909264) (lf 3359079) (lf 963865986091106350))) (node (node (node (lf 79791760605869320014184452) (lf 123159664312378) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1646665) (lf 13577312605488510992464) (lf 8926167098)) (node (node (lf 1237139) (lf 117655797940308) (lf 1237139) (lf 1237139)) (lf 16174948557) (lf 14093884496544902398014) (lf 126452763508836)) (node (node (lf 55528894308389) (lf 131949717749860) (lf 55528894308389) (lf 55528894308389)) (lf 52233044189211) (lf 3359035) (lf 131948912345132)) (node (node (lf 3959857203) (lf 990874387567869974) (lf 3959857203) (lf 3959857203)) (lf 108203214782563297027211302) (lf 3539315) (lf 1144009971320422446))) (node (node (node (lf 1812062219) (lf 15033368634) (lf 1812062219) (lf 1812062219)) (lf 14564270277) (lf 811059) (lf 123158993608780)) (node (node (lf 14563877013) (lf 1144040757645852756) (lf 14563877013) (lf 14563877013)) (lf 14430134467) (lf 3514795) (lf 139646433460229)) (node (node (lf 7046766629) (lf 972862188551864346) (lf 7046766629) (lf 7046766629)) (lf 68725718556749) (lf 3227975) (lf 95665565106222)) (node (node (lf 135252279607446) (lf 1153018272636338212) (lf 135252279607446) (lf 135252279607446)) (lf 66528037642313) (lf 3383707) (lf 119852807913524))) (node (node (node (lf 1171595) (lf 981896874993287244) (lf 1171595) (lf 1171595)) (lf 44535388921869) (lf 7852433461) (lf 131950321729620)) (node (node (lf 14832328853) (lf 1035945570361720918) (lf 14832328853) (lf 14832328853)) (lf 65427317923927) (lf 3277077) (lf 117653516009516)) (node (node (lf 11745452195) (lf 7231862344203410636812) (lf 11745452195) (lf 11745452195)) (lf 14967070935) (lf 3359067) (lf 1008918478394589230)) (node (node (lf 174830805049390) (lf 1153022671488221232) (lf 174830805049390) (lf 174830805049390)) (lf 1958125) (lf 8926461996) (lf 126458870415412))))))
set_option maxRecDepth 524288 in
private def p15896 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17260df81f88b8f0ec42e0c2f30aea16722dfc4170971123e20b835d091e12b652f84b8891f0b641ae826b06890e0e2478383095916f610f83b08b6f15dc18342ad88060ab22dac211047916ce190849c8b2309ac2c845ad894e296a2cfc4a514a112c625284b08b33125c5214597895628da277c02709dd164e2538a5c8b2312a453841f5895607d21d8c3a3076102be00b80ae87770e941dd41438032050a111c01b0445088600d822080db0054036406f802a01ba05cc027017102ee01380ba816f009c05b4077804a01da03ac02500e905260148148829700a40a540b1802e02c2117c02b045d08b6015822c897f129c25f43bd874a0ef22c7c5d30b2d138e2ef84e2826f177c09b456d8bbe167a26bc5ad09ad13ee2d684fa8ac316b42b6455f8b5a158226ac5c109a915662e085588a47170429145078b82141a2a9c5c10abd14b62a9852c841f164c10745758b2615d22b3c5930acd0ff62da83fc8b1716d42d945718b92171a29ac5c90a6915be2e485708ac717242cc45518aa216422abc5510add15562a885628a63163c29845258b1e1492265c5cd0995152e2e685568a1f173428745218b96162a28ec5cb0a9513b62e5852088c716fc23144eb8b7a118a271c5b708c5083e2aa820e826f147409b403f89da00fa26dc4eb007d1366271803e800b136c00244d789b2001226ac4d70009132e26a800483e712ac0f941f9895607e20fbc4ab03ed12e625284b8896f129425b44c7894a28b2261c4a709850d2e254834a868b12a41a2434789520d1a1a4c4a906910ece1d183b2876b0e8c1da44c5883a2afa054c01f0151055e0188156847b00cc11e44ad895a131a257c4ad09890f2e25684ca875b12b45124351895e0d421a7c4af069d0d562578354869b12bc1a64353895e0d4a10bc3ad042d0eae1d583ca80e3007403840b3803e02ca1e4c3ab07910f1e1d583c6878b0eac1e243c387560f0a0a2c021028908960118224844f008c1134229804608a251dc4a514752b062528ac0842b08f41d6821508d52b1616f82e100212b0e20a814103092b0625484a71251290e1bb8a42957f10ac15f844a952710ac54944e1894a138255ec475157705f455cc1fb084e12f625284bc8a77034429d4ab788ea10441d184a50b2a14cc2e783b503a20bc425c4ab588ea1044259c4a509652ace0e68185156314dc295c5b50a552abe21582c5056112d625284b4946f05f451b4a5d85b20dac1a344bd8966297425e453f86d612ea270c4e10a7d166e2cd85b50a6d2ab6056853a955716d42cd4aa986f20e7a27ac0250b9613d403a44e78b82139c01f45a58576169401f4aa78b3217242ea430f861e0c440904aa58af2140e2e585028b73174c2dc846289d313a401f4aa3824e2a6654c850689fb173427e44e5807e01b454a84e4825f146409744ef814202e2077c12501de13ba167c2cf00ad2a8623e85bb8b9216ec231457b8b8215ea54fc515153b172c27a4a9b824e15ec54cc5c10a312a5e1ac88b6952b17342774a938592112a274c4e9016216b427f4167807e059c2be45a589ce17042b5451f8b82147a0dcc09b00ad06de0dc81b700ad12c6515847707da12c22bbc5c90aed15262a98548899316d42d2437b86f613222eec081024112f62ee853f08b7129c25e845b03e52a46244842509752a3e13782968a1b172c2864a8d8a362a2e0b3803e8a73170429c453d8b1e14f2544c2d90611174621084ba8b5710b422543fd8b560ff226ec4dd0ba129be254826b082e29ba270c4e10b9e12ca543c4cf102d2a1604082ae95070af41cc457f8bbe15fa260c4a709812a0611d8a26866b11dc3f343318662014c19a431b892e03140f043178636119418b4a7f84ee09cc0084a7d894e12c45338a7b894e122421284bc877f0e941df4a79875610bc11d84930795169e27085a707f9161e1fe85cf0bbe169a26fc4df0b0d16062e9858094ef12ec523ca470b0115962da856494eb1104539c5d10ba616ba538c2d706b20d12537c5e109ba16042ee84e10b9e0d742588453068929b62108a6b894e12f2534c497018a0772533ca5d0bb92996234831c8b4717242d145a98b520ff252dc4c314b6064a531c3fd0b0a16d42d544bb894e12ea530c2b5087d297e2bf8a5d8bbe173a297c5b50a5d296e29785b50bc902a605480b28a7707ac01f853b02cf16b427441398042059c09c814494b3033c05180af0252295e27e80ef8b9a145a076c0ef000203b2513c495144d2776018816b00ad096e019825b00ad27364ee843d13b1081e10389cc8ab7172c2ad4a5584ca015a529c477094e122c16a8a5194a212e42e784e10a7e16dc0f983f908c529461f583ef08c607cc2dd85c90a8528f62578371147903e621b82b281ef03dc07c8010949f177c29f4a4d838a07b40a681da9497053c0d8819e949302f40904a4789ba1782522c081033928d61d1847d082a28d2521c0c5063128c625780f514612906062811c947f03d408f437d8102047a16ec4af05ba0df451ec275069928ee23c8419096528e62f085418ba6150251bc1bf03e528d60a083b49467129c2bf858109c213742e785e109620fa425d4a3184ea0b741aa4a2f87fa17842d4c5d30b5128b623684170965132625684cf099128ae25482d706b60d12514c5df0bb9289e1d5843102aa0f2a512c4910995) (q (ReplayFast.packedGroup 6 0x9ec008427985c609e41a642e1892a031411d8ac7063a13bc1708a7e96ef2c7c10a4b7182f22b0a167c2cf0b9e0fd45b84b758846109c4714b3b96761102296c179034a28ec561852d0bb50b3e52e8a6a859b0b341674b33837e2cca52bc3a514ad28be2538a2e9337033c4cd450181a214020f5c0d903d52d8e1298b62960b029c5824b5d89062d72110c08b04412d9e064812683af075c4264b2587e22c9252cc01714b12ce60668b669663022458a4075811201d229ec24d0a792cb60668b2c96130ddc59c44b186b612c209bc3a9026d2bb612f8336841f0e9c107428f84ea0a3a388c409166113be24a8b0884ab102c38840c788162bb201ac0c709dd0096012803483ab09540ea4b73886e02040d04a2f874a28bc53d4b71949e07ca266c27106ca0d42257c8d1082a1c6a214c429099a12442574b6f892a0eaa5b6c265088e05cc1f34b6b849e025426c4b6984c60cda5b3c303014e02e20f5c49b03d52d961c2831696c7059406c84e6880b101420382b296c30a445a9409f82e6027a27ac4f5024d29ce20b826b06ba0a220cfca730889066e0cf84050335065e21181968b4f0e9420f85a68bd317a42604b5f88161ce25aec46d089d152e124854a8afb2a2c2be832a810b0a1402c808500dd29d60938a750a2903be077806e96b7096402b4b598aae0ae2116c5090abe08b25abc20d04592d560708267066d2d4e108825504492d4612f8332969f023c141806e9653016c0374a97819e2a5a582c0c9154602e227bc08509ed2aa602c808500e92a5e050899a8a970834182822c89eb13d428a4221952a152c1438221000601ba52bc5b90b420efa52ac42f078926a60678b2880ef064403b44e9802e13a229ec20d077208ba26dca9712510a3e1c0834c80cb0274147806500e107a626d853d03d1269e00c80cd004e094c58249a38192029c55180b6933f0244546499b824e295c058409f813e29524ccc05f00ed265e06380a1016d01b602d806c92bb1594145495b81722a9419446b38116016c077806c8d27293c29945c7819202e2235c07b055d0f06209821f0b8d0c5612e82248627097404e829105a10a4e04e8292844f10cc1c383ac842b10842418a6a83af0dac41f4035804e00d44cb416782ce0ca20eac211044d00d601589a3006a04be06e83110073096419b4035933200a44cd802b134625744ad803506260c542354037825a145c27e80ae806b269c014899b0056268c01a803700721a4c0ea83c11352074c4cf849b03d614e409741d58052266c01589a312ba00bc0eb81d5042a095c5544693934e1a4c33c83210d6502a606d80a8966311bc5984b4d805e00b4091436184e20d841a84b4b843e2cd20a2c00b028913ee27d8512889f297425d444d889e0ffc2264b4994be0d225a3c4b9144a12722b6c56d0b9d2d162eb858b087d14fe245853e96870f5c24e4b4189a2082259fc385018a0c5a597cb2f09392cf653583f503e52cee24f85710b612ce6197839e89d70ff42754b37961629aa2c2caab0b092cd61d882890acf159c2ce426184c208a24f1c9e505da278a599c17b03e52a3e15e8a8e8b1f163c2d74b1f963e178a598c3d707612cbe2c785c48e7311e425945558e361cb41ad87388a1706440a4429f810e049214cc29f08020a62280c0af03d214f428042b18aaa142a156c2ad05610a4e14982d0853b0ffc201829c94eb017c27a4a65881629d2233c497018a299418d41df892a10c40aa83c483b3077c23381d8965b0c0c05c4061812e0182595c391066511ae0ea846a8a3f147c278806c9653028c0584001800201ba27bc05909ed2c9e0e3801089ef01d459384f68a23029c07580b90a0e1442593ca9500dd116e5148a4f08b52c9622b845f164729ac590ca3903e50d5613a838106a929d653a84b880c301840384b1f8ae2127a58ec36b14652c6e16c82d511992c661f48a6a8b87138c2e14b17814e02da58ac05f00e92c4e16c82d5119d2c4620c847709650c665628318961f11a418c4b0d82fa065a2dac2550b692c2e2b885e2961310bc0a983aa960f109c2614b0582be2a2a581c46d09692c0623b85cc95d7104c5754aff84d60a3257ec15503c116b621385ac892710bc249823b07852bee13383e695f3050423e83b294e30b5c2418a7095ef11dc25a4af583c60772579c4850b752bc60e2815695b3124456c4aef82820732388c4170e212bb620884190e7d0d1e16b834695d7087c1da4ae98972299c25f4ae7857a09bc563c42f158d2b961fb834495c711e42e6430986420c22570c32105e51c4620c871095bf0f341e24add89c6173a56dc25101262a36546812495b310cc25743cb88660f2a56bc23700212b561f684b895a705ec0df81f695a309c41b28352839315bc2b885bb05ea07242504a33890611b45194acf8bc22b3626e84b89597104423a84b895930b5c5384ac784760aaa109c213044928ce519834507da0fcc25c8a6709752afe23f85ba94e311dc1ad84b114660d142f083f30975297653384b294b715d42ec45738aca15ca528c267078515762ae854b0445290e2c08344946f15b42e14a2d8b721782512c4dd0b89177e2b885828a4b136c29281488a6314c426d41af89b614c40d745bd882616f22e9c5e10b0216422e6c419097112c62c084dd0961172e15e826f055506ce0d981b100ad) (ReplayFast.packedGroup 6 0x75c2528471059e19142cf82d5064203d405284cd06ca0fe459e85d50ade15c417a8b8703c604e407687c4827315c45c381e308e20c8416a856f05ea03d424184a503f61d64076c1c903960d544b7846908ca04e2052c1d704e2120c1a98331059e167c16a8645064203d419e84a508e2062c2aa8365014a07f43e288210a9a2cf428785d501da257c0e440a586420b5425284710d722cf42ea856f0ae2156417a82f3170e16cc068821b079a05940ef80a5037e0724579897712d21abc102899f12e102963ff8501014a2ec235cc2d5094a11c43ea81bf096a17542b88af30b662dac450459f8c8a11c441f81fb01ea1e5c25a85d50b9e15c45148bc109062a445da88f087f320840fd877e859f0d4c19882710906075c25284710d720b3c16a832112ea0fe41b480f51396274c08e80a9136a29640e485d50bc62c6425c42cf907e1fb42cf81bf082e0b3c59e46b983ae19161ab84cc8b3f20fc3f6888b037e03d456882d308c515560eb84cd81ea2f1a1fcc483094a11c450b897515d212fc1b284170bc607243ea41e788e20c9c0f384a084e3089c431822706a623dc243832105aa0cc413886b90d7a12942388805037e12d42eb85d50a5615bc2b885bb05ea0bcc5c385b307f21cb21bfc1650a010d4e0eb830986fe28c2138c22703ae0d5c1af88a504e2155447b880501ea13341a9836908d2119418485d514761cea184c2d50aee15c41848af5170d15560eb835705b90efe21283be87972924525805683af089c1e5855503ae218a2aac555079611c432282d70b3e120c519836906d61fb40df8bcf08c6038c0fd811f01021e5a3d1c17b08322ae22cfc2d70662129411384710d7a1ae447b8321090e20145e881bf096a167c2eb85d503e214ac2b785710b760bd41798b870b661cb61f5896901a2072c12681e50e76267c0c246458aaa0f2c252822708e2245447482d50fea06fc25a864514a515561e584a5044e11c41ad884d122a23a424182d50fea06fc2aa84630c8b17540fd8571091a1e8c48785b28797089c2388385018a047409080e3179a1cb45e8848315aa19143e2807b07960b5c0628497094a11c42ea85cf0afe2e0c1fb84e3039206f418f8a6903c22d940f7823113b92b5656a85e1179e02045e5875897a3218c5e7880495ab160426e8ad517052f3e0df84b50b9e15fc5278adf17051cb6238884d0fea06fc25a85cf149e07dc0bd872c979b0d6c42687f5037e15545e685ce8aab28ec2aa4bcd949e07dc0bd8554979707ec5bd4af5816a2bd256ec1bf15ba1ce25e4c40907f905a60b481ba967b0d7c2df4b27838a2c9a478cb3d11e12f1e13a838106a128be2128a2e978b17642df4bc38afe038c5c64a7794ee16425e0c36906f9118e253846294e30dac56441d783ae29c25bdc42714d52cf6563879688c72c9423185bb0a92178c59e4a7b94f62dec2f04b2587f22c92538c84d10c229c44314bbf84be0cea5dec41d0046007414d4b9f8a822e7a5ddc0f509992e5e1158a2712610a6e15f826f0535216e12e822887972184565885a870f0e1c1e5490f96d6243a2e1c4870b8616ca5a6c471043e1704276434f85aa2e5a171c36306e60d3c2328469175a2d3417181da97730b541844551893a0bac1d840058aa20012579c3a515e52ede1af835b11392ed62348354976703d41b18ba687ff0de41ff43c3885e0f0a5d8c477094a0b542464baf856a0e625d6c01d003e043a1a3c35b068d2e0e1ad8b82827304e40ed43ff857a0ffa5d5c0d105e92ea624e82e70e212dae1e681de875700c401983aa829304d40a48b6a9723107c5c843f381c62e821dec41f07a612141de428b856e022c22283f305152a7e54f812681df016c04580ee815f028c057456b814600de06780368ab3005c00d82f6844715ac2ac82228e070f4c242849e8dff1bfc24987028ad30dbc29085688ee31da42498770891b0e942464ba784ea0dc41a84ba584ea2a122c7c47b081a163c2de443b843e11ec1d1826b06b21034555856507fa16f421d828885c705441714ba3882a0ec22b3c56715ff0d6457f4ba186ee29025cfc0e303ed16ce23885b2973b071418d43c9892a0f225c3c471170d2b8616a8ae0839f11c40e74b7b88e22dea0e7c5350ae2073c17684a295bf0fec0fb44ed843e1c420a4c4ed029116ce24385b286c30dcc07a8360891b12342dd41938a5e162c0c98441028e2b7a5cdc12f05592e660a381e303b52dee1d2848516f5117e16b842302fa12ac2068b8d086a115c22f81f8972f0c8417a41f98956160c2c485bb0a920fe40fc4b9584be08925c6c3591719298e069857c886b0d641358a62875b10d41d6427f84fe1112184c4870611298e5318b8c97270c844854b9187a611024a6c3d712992e3e2c58444971b0b5c135834897130d645c4458f8b1e11025c5c4e30b290ffe1378a84852f0ffc2018296971311ec20483d705ae087c13583b10b0a0d225acc423088100fe5ac803e970f121c19084a0970b037c0594a51866e00e45284afd892a2bf25c1c2d706912e06017802d02412dfe19b80dd01c207625bec485083e0f4c1de8a37093d2dee25482d70b712de61bc837c950b10dc5424a438a7e0b641b58a430bc12b1e0aa849503be076c1e681e3093d0ece03d82ac869b104423a83b285c70dcc13dc36304f203dc1a7835105ca))) (q (q (ReplayFast.packedGroup 6 0x24da159c2d7157d09de13b807f056510461d18bc887d3023c53143cb874610442c38ab4836713840fb409f844e027c208892c813f06cc499893910be027c0fd87b107d224bc1e5845309650f2e244842510be07ec3d8842d036a175c2e78a2909760da41e5817714890f2e21283a510be07ec3d8842d09561ad435883fd04d22a1404082c305920f2a1f4c1df0e6e24b41e68ab51002175c0f9caab0865027e49c84bd084a24bc21387b110be07cc35881df150224b4479847509160fa4231836b037a027a25ec93910be11540bd8736836724e40d9873688ab12f446a8455164106ce0d985e109ba12fa0d9c85f02f6108420588d503f606cc3d848d594d6114425e41b391aa175c55581b3125e077c1e68801086624b20d9c4c910be108435a86b1074a2a441b488f104d22a1407c82a30456095c52483bf036623d246acb5f100112fe58888d488c3102c259409f813e2442229c47711a90fa652e84c1097e2a44213848b125e1ec454088f283e7118422983f507d213840f9409f892a10bc1d581550102160c57e819b017a027a1d8c21d07ba0ec21cfc4d1073d128e1938bab0945250e4a185bc91b3029446c43af940e0ebc4ef496989a225a2526c3d7084606945324a4b94c22a12512c35b159513b62768943954e1ae2474c42b055502360c4808d030916b60fd85ac8aa3104424183d1152217942f185e1155615c426e8551159516b60be85ac883b1084213878e87f7120c2db8b0b11d10b2e24980f683ab0de4137842b05961074155836703aa2a3a0c1c3fb03050a9e20382a7034123e60d1819c90df0f8c22642f785ae087c1ac82f690db0de4156486b858a160a2b3c21f0ace25da434c363073921962458a7090bb0e8c47885d71569065e0bc81a5032d21461af85bd154e12e2157c42f02a60abc155807f15ad210e0718833971a208e52f86b8846b08d418e464b944a1ae2324c6b90b9e2f0c5bc456d948e23e2258c48508160f4c5a3446588160ef42b684b88767120c58f85b6851f0f4c1e789428307060c14642798b2216144bb41af835e05840b1849e84eb09d407c414d8916174207bc86d10ba03dc145886e81ef0534421848b106603dc538885081ef20cc1b0882306be0d8c0a6884306e620cc16a86490c962e9c147827901ee11a42328a4d091e0ecc160839d0732134418f886910d62d3443243b3847a015c16383b2891f02f40f781dc88cf0dac24741c7879a10ca0b5c4c1096217820a6c0c5070a1924325814d08ce0c6c11a81c7038a294a0a6c0c5092e0e14324864b149605ac0a68a6908d2071c18e823514a70044091c07f01e6048a525ca47018a0e140ab81c514960c5c24b80c5038a077407083850c92192c090807b00ae0cb442e4a4b892e03140ee864b0c920e14118812100f607bc02b4a4781020e1451ec0c502411abe238840b06b61abc2d94a318b662c2c29f4a2b824e285e54c89968a2716f410f856689af135c28980e88f672b8c0a087b30ba9272e26f8bc4869b0d345538aca83d705940f549b586c628f24bbc47b15d50efe24483be8d7311dc59e429b883a0a6a2dec47b0b79160e1c08ba48867105457c41c988e607221f5c35b06be225a1bdc2d706b61ae425c83eb07da16ec2c18a2a851710cc1bd409181220a2a2b9c573051925c60158027061525be16b82d511dd03e604080f88707133c1c14969836e11324adc52106dd24c61ba8a82922b05f40f94913884210fa38ac40d0e29243e066895a91ef06943da436589a20d9247ac14703351176255842702fa0ff21a1c45d068623c6255817b081e0ff2474c46f1685228616285d386f20e72261c5d30985218e0da8b4086cb0b2c20e836490c30e6c5b4839c836f0ddc584839f065a06da426c36705960e7241fc0f5174d200e1ba8ae68fff038c5bc407d81e601f408f40c181e2030408e47f5893a10fc18f8bae8fdb10bc15547d586c60b72349c57108e20e8c34985ba8f8b04ac4b6464588e2087c32247b38a6a07321a7c471069d1e5e20584b88eff012c0dd4217846a085a3acc3a912ce04ae07280e702551cb61e8841507f11c461d383a912d204ae26b812a8d7317542e785bb0afe2b92095c51b025304a401d812a8d5f2b342e2469388e20f5c5d4464587ae2cbc38845c387a60eea2dbc4830ba1164e2c985ab948e14fa2cfc4210a7d160623882d50b85155651c8214878712541e1450f83c60822266c1fb04290fe60a08af90b3607421fbc1bf02f605040fb869303a10d960da85aa86ab06fc241835383f6109c0be8b22867b020421b8a85080e0672183c4a7074a109427542f5870a0472167c1f7149e16520e7cb990e05062e0f78208814b02940c58227127621840fd87b3039e09c607a838106f9073e052818b044e24ec43081fb0f66200c0df8483094e11c448982d7039e23d4190836b04e2178c2bb8af3172e0c1a138c36b0a7e2a442108931010224d40aa81d7836a066a0e7c0a5018a244c16b818b1006089c49d8483094e11c40df81fb0f66072c0eb85e30bc216ec579858107ee24c41a2815503be07641e681e3039d075e5488a811261072e1b485dc83170294430818b014a200c0df82271276120c23888f505aa118a0c5c0a5100606fc113893b090611c4184891305ae118a09cc5b70bc503b61b282dc814b0d4c19882710906) (ReplayFast.packedGroup 6 0x124431c402385b20d2200ec013003a10a4362401d885206bc00986050d16004c370801d0046011c07c41af802610a431c41ab88fa2bba024c2851405004e02480130c6a1b642418651035306fc1a940498026001c30f401383ae0124205801303522aec2f741a9800e17b4009c1d70092102c0038013053617ac307860b02f62c442eb85d5155614ac29a8609037e0b9c0d481ab0c3206bc0a0843307b2073455681d085cf001c56186188537075c02487a30c4a14b432341d788ee11d433d41a383f6068a024c049000e183c2f9867b11aa18fa0e5c4830941068e0be84548093068c00381d70092120c30e862f177a198c35c85cf149e072c32741d7803a008c2f0854109ba1ae414d80070c1a189c0e5863c809301240eb82e703f60074011829b0c79075e003801d0046075a173c007003a008c5bd81d785361832024c1d716f601220ebc1d700931ae42e7857f000e012430b8ac910ca2e341b4861301c629020ebc1fb03ae190c024c04906c61ac20ebc6b90b9e15fc4328b8d0d620fcc32041cb83f6165a0d1c4770bfa001c30d87a30c9905164118590809303d45d64047843e0d7c00f4045818a0762021c2b5122500862108440803f2b8c5538a34800f007c0d18145008a010c0238049000e0ba42eb85cf155628a454881cb0cf9007e0d181d7028a007c010846d008a010c00e8023008e012400382e90aa2175c2e78aab145216dc17383cd03be1b1c14d8661043e28d431542e7828a007c0108047008a010c024800709060ba42ea85710bae2aac0d1846d0aa20e8c0eb84a71746127417382eb0b7606f4563834c835f0ec42b8817b0906129c0df81411586079c349808d035d068e0a280450086011c024800705d2173c5148a9100420ba40d183cd0baa15c433d86bf0b662a0434a42e9803e075c20c802108da12ca0ebc145003e00842368483008a010c0238049000e075c17484210816113a174c0210be217f41b2858683af011c02280430092001c0a2801f0042105c5ae8421084a17f40eb85fa804317fc0228043008e0124003801f08321a0423b81450966175c2e78aab14522a4436481df079a18bc21986c0803f180436c80210cca194431a8145008a010c023804902f606fc00382e90bc215040fb80e3003e007408783670d6d0ba600e80230b6e0a6c36841cb83be0f342f984330c51008601086350c02050436140218db21a140228043008e012400381cb014a011c02280430092001c010802307c60ba400f802107ce0a1c4d782ef13e50f9e00f80210046278c4d543e3808e01140218049000e008401183e313ce0e344f543e387c6007c010828307ce0e2c4f682ef13590f9e00f802113ea0bbc4d843e38042008c1c4839113ce0a0c4f841cb808a007c00e8021004601244bc897f130a0bbc17889810396260a1e0c26b06ba290a1d6c995143a0a0c511434d8d9617ec315833b82820d320ebc1550102075a174c2e913ca27dc141838f13dd0ba60108023050e0a144f3838f13c109d61d18aa0847b102c25b41cb87120cea0a2c2270c0a089c34586db0ca618e40df86e1083212ac23880210046011c02486c50746050455b81cb047a1b341f187b9090a05144f4423d8d8a106436d8471008e01240ef83cd07ce21445de866883971cb41fc8b6b0d9902ce04080b28347077c35f414585d2138a07cc29b0cd1001e1b483ad028a015c07c868b01f2051402b81cb000e19cc1b5866e800f020400383690b0609d415a823d03be05541e68b73033605dc0d184470c7e18a42f9867f037e1084207867708862de45cf85ae854f11ec1e040f981f2072e06281ca833b11a457e40f9828a015c00e802306d20eb407c8405033a0a6c334836b0cbe21ac32e419d828a015c07c8405000e0da41d6819d0cd20dac32e8275054e08f20cec145033a015a202c659177a06760ce82a787ce077a0cec00706d209bc21640f9828a015c0038369075a0a9c11e86ab0d7610dc04080f9080a067413481a30d1e0dac35086a30d4a2abc212858f0d4d1a3e1b482ad056a1a3c34a869706b2087c209847b166a1a441e78aaf0d311aee1b4814500ae0a9c003823d04e91aae003823d06d21b3436286bb04ea1aaa35dc47b0826087c1b4835904d61aec04082ad058a0ad448f86d4854f0da40ef8431144e05541538081150a2db40cd464b8c9616ca496c21f146905160198031005a0da4059c437080a0682029c05500a605140594169813205a248fc3cf166924465858b86845b104c5a5403b807600f411680b8921f13f447ac517025123ce1238a8a89d3028c27448f1953e266246cc0a7121d235620a8abc8a230cfc1828510915b022c58248718652029419545c58b8a127242fc2f90069203e049812690030f441e784ba8e9325043a488128f731b341e886da8f6306fc0e6458f879e163a3a4c1410e951cde46c809e8d6b033c09241b984c606e2358c0a5013d161e052867685eb031417a44f585b22c72270c41708da0f4c5a285be896311b4258442d950a10b407c44bf80b213d225ec03316b512ee04f84bb0516255225dc09f09761ee425e83ff115912f604f84bb0f72254c438874902f62ecc48f835d101e06fc57185cf149e1ffc0fb44bb92a61d2420c887108c705ec0fd8455884e11520b8c1710375114e1ae85be885b095c11e409f813e)) (q (ReplayFast.packedGroup 6 0x7ec2f489148b5f06940cf45558c161c822a6c3cd09d203da1a5c2d9069513ee071845289d312541e18a55046e17da01fc08f007d0a76210829c830f103c0d28179030d130e0bd817d0ddd0ef61d285f4877728dc381429d89160dac2614299853a0a642da85ca825b125409643ab883e0f4c1de83bb028e08ac059412d875604b2259c48316f5127e0df85ae8893132c2a642db874e0b6c2dd433d877a063c5c842c387ae10ca0bfc12d02fd06d60da8081067a066c52482c2818f2ad42598419018d100e0fd855503e9100623c849e83e707ec0f9859680d301a44ae423d89be176411e41dd9702077218ac40108061122017c02f09d10afe15f831480bf017c27d8b14834f069c4cf460d88f206fc0d942c98126268a161c2c30591182e0d287928c1307bc0f680568b5703dc0d18780869710842d5834a8c0b0e8c25581bf171628d20aac4ab02a918060438a7488eb11d4227444b8802100c22545fd8bfa21ba2ffc41902f606ca2fec26704c611322fdc0c5029e07622fcc1ed041117a62a485e88bef054c00845838f1e0ae438f41dd8b0607722fac4a7091228b454842c98592015a235c46b08022a4a0f9ca390b0d05862eb816103e517ce43981fb0f75067e205819f047917c654c84b48bdf041408e40b995522672000c5150a2e140c54a80010171171e05385c68bdb069438544e989d2077225fc0cf097d11ae215846a8bd7032405d4573881e15ca0d8c2730361064e2118192894711c425144e18ac61a4a0dbc4d1036d12fe04584be861f107c27042e1870a0b82109c21316a60c72156c46d08c103ae18783850559017e02f80ea84df09bc14b82aa8a77005c29d45db86ce0cc21dcc3b914290dee23b837a877327e41dc8a08887b26cc4de843d1371171650889b305e2281a1d7c3af142916e62dc8ad88b8327344e7406380c601c22dcc4cf0661013e02a85b88097013c02583368b73014419b45af88e616e42e2459b802e033c546458f821e018408f457d8816103c38a453191ee031a289c40b168a2d7a147c28f129a24f2277c281113d0c0e18082a98606284c1548a088937044c4e4407580b201d21fcc9c9131a0fe450342438486288c1238a1e848709441218a20886300b404b8056875710c41d54339805623ca199c50310be0cca188c2590622037419c446381ba12f21e2c7c30fe607ec3ab42338d62234a0edc4ef0466054c02b83c502ea076a1a3c35b068e297c58042b98832118a003c02d000d094e1298165093615f2066c0a7049e236405280cc8447092411182b8896b02842e3449f894a2b7224ec0510efd10b61b58590805f00bc01881d8858f00c40b6805685830b1c1608056880f11ec23f8808835706ac2cd8a34804316c401041ad809e01540dd41858fd61c840c2883a818f1c043a187410e3a163c39a86f9085a1d1424184770bea17dc0d484b50dd6175c2ea858b0ae2079c289873f018e1084203849f14ca244c24e81e5012a06b412785308a2710b43a284830bf2218c0f181ed03de127c5c382cd079a144c391458f8e86163c397835b0e39163e39a87430b1e0d84387458f86be1c72216cad9099e1cd20fac17d03f607d2203c3cd07a6077c39e42fb890e168c2b88af307760bec24e427f843e17044bb4275971e17920ebc97d13ae0a0c4ec417f885a101c248815116e505560df8274825b05540bf40b7825a2a6405b41a1881a162c13f83fc819b03341958aa503ad03ae05380ea8303037c5a8417f885e2dbc11b8081034206040bf84e9002202fc57e458783f62c1a2c2c0e3003907a606c81e888a709ac229835d1691123e05e848f0b07048c274446b859211aa13bc495085e0eac53c823b018a054c13b84ad063915ce0d28b588aa311dc1ad855114b61e5a00dc01500360d64135840d0ae615422b3c2bd06ce0e722acc019003611f41da455185ae15620dcc1d115620622003c007037112f600384bc8a27001c4b442af800e0aba0dbc007036d13a60038b2684f7001c13d42e1800e0b82166c00705990c660038318895b001c5624491800e29fa12dc00713b9032e003825a8023001c0084057800e015a024c0cb0092282c1418a0480930a1c02440cb931626241408986816f032c05b437b894a0dea048c40d01210ace25482b288cb022c5b343cb894a0f2a1f7c46d1499060e1f7818288ab1084518444788f21eca221c4790f6111062388ae085ef11ec17b443b8826144a21ac4130acd09062368464833309045ab4169833205a210bc087133106c616f8216833706c40a7819a860f12241834429895210d21fbc47d07ed0b8e07a82e2884b12a421d440589062dda1fcc2830535035606b80d509410fb62c885850b790f9e00b899e87c72a6c438431b800e2c9c18d43b1860a2c121c3c08711e10d4e06f8bbe869b022c0498992866b076457881dc85df120c244891885d311b423b88ca85cf11b423c83348537022c594418591b610540c284330ac6175439c88e6830b236c20a88e70d1a1ce40b0c17b037e050423e84150bae17542e78aab0a5614d45278a35030a02343d881d103ee09340b080d109d1075e06680b8835f151c2a484df0bb60d241f684b681f303f408c401d88ee0d6c2568b82802706945b840078026089c00e86d50c0a03e400986e1000e188429686c481f3004c31c83870026) (ReplayFast.packedGroup 6 0x122c29f836b05b204e203ec7b50f761ef41fd87c080f70af45a9406788da2d1a01bc0dd025e0cdc47482670629001614583631582001403d89291242215c210836306ce226c466835700ce23b401b818d0f59019e1bb8a3d0b32031424b8ba10ff6019c1698469095a0c5c0f0892508fe06fc115814702a6120c52b891a806f07ec16a848b124a11c410a83210bca178c4e989750aca162c2b78091039216ec1a781c3006d01ee002807b11c20b5c1b388af04d621cc4ab8357026a01f45d088110be6038c25d847f037e0d2424181f8826b001403d88e110e60d9c457895712060dac216848b09be179c2c3818d0f7501ee0c6807b01b304145d0407b80f600141b3835701b204d44148787112622cc0fd836b064228641c68a1a826b09ac2068135053a1a7434d88490f3e241c0be8471042a28bc22f85e511fe0394073845d092a1c444b38325064e069c2178192826b1084521884903f61e7a06cc887118209ac20e407b800a0d8c560836710f6239c16b80d9121601ec40c895908b2121c247812d12a1036645b88e71742038c4ac8b89128d01ee3e08819037e239c23f890b02fa108c1b388b7081a09ac16b86e30dbe0d8c560895908b2121c275810512be03940738710800b01ec00283631246214c1b38897119203640c687a880fb0ddc03e859881b307ec25d82fb0d7101ee002807a80fb11a424b80c500fa067203dc36306ce0d5c03d80d908ee1e5c2eb85cf099228a409a8377147a166406284971742019c23484ad062e0784115814702a2054c1df82ef01ee1e9c0fd8a6c826b0d5c1b3836301b211dc3cb85cf145217542b88577029204d444c821503f606343be413586ae11dc3cb85cf145217542b8857706c6063409a88eb099a1e5209ac2d509160534536836903f61eac190864b07a62e1c1e681350f4d052640f883d05aa122c0a6836910aa0c8432583d3170e0f3407b813583c604d206cc40b10fe20bc06c88b906ee28f42cc80c5092e2e840338469095a07840d181510f1903663388675091603643c688cb029204b446340d983f62dec2f084dd05d21e5a03dc36306ce0d5c44e88cf08ee1ae42ea857100f60ddc51e8599018a125c5d0806708d212b40f08927039e054c48e407b86c60d9c44e88cf12de23bc35c85d50ae215dc1bc89270642121c3258b8707a60f340f18135123900161b38357000a01ec0ae8883104a0b5c06c888f06ee28f42cc80c5092e2e84033846903c2038c18c81af03ea05443c1415d82ba219441980e3174221140ee8b790f35077620b81a282bb077445e80d989ea12ea03dc8b1082e09ac47180d900f6241206cc585174101ee458841711c611dc16b86d30dae21d435c88330976175407280e70642121c325856f0ae21c441a784a108020dfa002c00501b2102c1ab836700f611dc25c85cf1452175c2648865031a102c0ae8377147a166406284971742019c23484ad062e0784115814702a60efc2d5415d8ef620740fd8215112101ee1bc888509ea21f451e85cb167e01ec118860881b300141ab842104d60f0406c883301c61ae42e78a290bae102c5d0815d056e2de412042b783f6117422b8a6c84831e74276879882bb211c276884081b310841e081dd02ba04b406c41dd8b322e84173843e81b3102c416878b117e07ec2368acf042900161b38357000a0364444837900fa22d40ee88950b32031424b8469033b12b40a881e081b3192420583570d120eec47284b90b9e15fc12088c301b21664062819d11bd090613587ff004500161ab8367081600144448789105605f41bc88b503ba22545d087dd01c618320eec40b08ee12e42ea85710aee0b5c1908487170e1abc25881e3079a22ac09ac3c3092a08ac11b830b016a0772002c35706c62b04120814510660da40718ba1023a047c05f81350d72175c41981450aa209ac20587a110961a7c211817d01ca039c1fe836f074e0ea400241358d721754419826b026a039407382b70ae215dc2b7855105ae0d3c1908487170e1abc4b8871102ca072428042b78f7e108c0be83cb128904d62a8847705ae09ac32a8879026a1abc03f854c848309ac1ab83631582102c41d879316ea05f41dd84b90bae104446d418d820a2de20aec66d117e036445d41358b7e17542b8856f0bae162c2e7841707a609042588af30e060c3c2d38b91094604d40ae8325056e0634292449f884616ba21fc2d309f50b2e1e683d3059509ce456898c82ff0de4139817e883b107452141e982fa172204ac571081611dc20f8b91048212c438183d302b600a4192843f012a07a20e7c1cf04810eee236847711c90c8e2b482ba85f7299c25940d988da1e5c2ea85710bae162c20584b104820c3c5c887030052056c15b80d882cf0eec0b3414988da1e5c2ea85710bae162c20584a5083e0f4c2588241061e2e4438182fb064605740a44167890a127a06cc0d902cd127e20f85c2891f0e941e9849e88f7077c07b445992b22e4c473434b86d60d2a228c4270b690afe15f844c87c711f430240b7819202da1a2c35d14de1744228826b08b2272c1a241db885e076a157c0d707c500c601882ae8083010424743e7819e0f9a13fc47b04fd17b62418b37094108d62f6877880230044256823486330c5c01983188bd3031424b81dc8b97125c0628b0f14d1059e12781668b6b)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c17e8a0716a6282202ac051020e26ca016c03d004a267408b8a13139e01444d980db005a000c000809b00ae08fc12b8a0905fa0aba01ec025133a045c50989cf01ae01444d980db0222272401680030106024c0458057141a263412b825d021228245038a1105fa0cfc175803d06d901464e781290a2e00944ce81111392273c27e89a900021ac2026c10d0b89009601289c901fa00944e489cf1366040425f898c804b00940718073140204640c889f903a6082201dc245055d00964e78217153a145404380250d6a26ca012c9cf042e2a7428a8087139e02a45b389c080330c0406640038a1e000a00bcaa30969000e0ac8051009a01544ff825b02de05d44fc8a15139e000c012803b00b2282400b827d00320a5450383af013900661dc8a0d0126277c00c89f90052000454680d7019e283c4d98353075e0a5c1e3892a802f28340498175004a05bc4ef8019009a0154028825b13f200a40ac8001002e284454680d7019e283c4d98353140e0ebc277401782b2040c4e48017019e04244d940178126006401484d9153a2cc400b405993fe05d4001802502de277c00c804d00aa014412d89f90052273c01d8a0d0126056454680010192035c02c403b93fe05bc0ba8003031a0ebc5038025139e2854026805500a2096c4fc800100760b4413e808514120276106855d0a7902164ff8175000606340b78055009a00044e7803b05a20a4c50883af004a277c00c805104b627e4014815905420a8c509899d010e2a345dd80cf121a26cc19f806381f6272201dc16f02ea281c01289df0032013402a805104b627e40148a1502b200042628063007601844e4899d162a13e42a984e70a7a032406b8a0900b327041888a0e804b28540008251049a091c5068a0714120c4c10882be800727fc4e7898d02de277c00c804d00aa014412d89f9026205d450a8159140201644ce80851382000c012809c800709441238002813b022c4fc8029151902160ac804d00aa014412d817502de277c4fc8131139e26345008059133a022c50a80c9010a283c4d3850901762c5c18089c9022a284a042c0c9131a022c0ba8a15009a0154028825b13f205bc0ac8001010a26cc0d78124810b277c00c802900020d4c503824d1516142458b807781fa272202cc08b13f2016403b84f90a46142a03dc1991411000e0e18a0c8003000c4e780011382009606780a91365000e00089c1000627244e78111133a0a7c28a8a9d155204044c64003939e00044e08025141e03740018601133a17e400340038006273c506880f0a2a2a74049839d0002270458a8117133900964e780030002270418f839b033a049c28c853900f626cc1d080db0226045c4e48a01133a00941c3898d032202744fc81d313fe07ac50a8265058d01ee18f8003142200044e082ed139e0e6c0ce899b0146126a001c003139d00ee0458087131a005e030899c80070d9c00089c1000604444e48a01021626cc00b80cf014604344c6808b00b61acc077856b024e266c20d851508fe143407481f1037e08240f18ab3027a04ec01d802903a627e201dc1270a2e2a34265823f0436082c1128a068007000c00080a91381000e4ce81051392021c4d980cf14e900060008003141a0e44507838b14260c044e7808501fe042413989c88007000c0008109131a000c4e780930192000409385150a2e140c54a807b169e01bc503827d16a628240588a13076200ea058c00101fe0e244e48b39141d01ee000805b007703fc4e44003939e024c0648a2b136500064e7800100760e3c0018a0f0172281a001c001139e0324508838f141e0bac001899d010e2a5c09389b30a2e073c4c680fb00bf268c4e44003854a00064e78a1114260e6c1ce80030002281c02f80fd1365017e064890f0161000602f899d00f60004042c1290be226ca03dc3050385000602f899d0192284406f80fb000e26340ac80150116119428d807b14120c1419c800102e6285202fc0c9053e145454e805f1552263202fc0c9053e1454281808701f626cc54b80350b8a0c145b08a088077273c0648a11141a0e7440785150a2e140c54a803b139204544ce8085131a03ec4cb89b28077273c1648a0c8007273c4e48a11071e284c19f80030762017c50482a31339000e05380c9010e26741518a09060a1444001803a817302e40c6898c804b284406b808b024e145c0e78a070a2a140c00a805b01de09f401289c1014e2cb40c9402581ae049c28a8a9d0a32280408b8025133a01dc4fc81d313fe2d8c1308a14839f092c17582208173035c04581270a2a2a7415280b883870a8c50441af866614520d3c093010e2834003899c833b024c0438a0d054a26720c9c2a114110636148885a819705d4065417384fa05cc0c68a07050e01844c6418d84fa0154114403d8b1a14842bd8515065200f409340b181420bc4058415d8baa15bc2eb856515560b5c1af841708ee087c4bb85bd05ee29cc57f82f302be09441f441518d62053641887e1095e19e446b87390e3605844684033878600cc27441499126222c1bc888b02920a2c44a865b103a22443e88483035206d43bd41499122223c445828b103a052444a840b0cb6068c3bd8b79150a03c40bf414991160a2c44a842108160ad43e881a30a261dec1e683d303be223209cc485091d04d62c987248123) (ReplayFast.packedGroup 6 0xd6410f841304d6006c02e847d0c06181c3a884b91066175c2ea8aab0aca15bc4bb828d14e602ec09f805b04a2023c272401b80360174036859508661c5a036c01b00da0174415888905ae10e423e83a3095206fc05284e280b3051c02c40a5916a121424388ab112a29e411d849302da2bec59f401b80da017423e83a3095209ac05382d70036087c1ac843b07da16f415385950b3a15fc2ba8b8d05ee016c05580a506420bf417f820f09c606fc0e086dd09ad0296053835900ba11f4135822d056a01b421c82d7054e0c7c1f68369015e005c05240af85ae0fb41ac82a708fa09ac116824f0b7a16742ba80bb0656256c2bc40a7814e0172036c05d00da025c053c8e706ba0cec390406d80da017445b835b06761c5a036c05d0b7a10ec2ca857f171a0d6416b82a704d611f4116824f011e029c03684f30aae0aea053c2d704d610ec1f6805d08fa0d6411685bd054e158c2ea808f15c6093c4ac8321064501763ee87eb04d60d6420382d7014e02e41b4805d087616f4153822d011e16542ce831f049e0ad42bf8575171a0bdc05d80af09fe158415d80b18872005a02ec7eb0fba01742eb80b680bb1fac2098359043e09ac555856512ee0a2457f815f011e0944063805d0306147c05840c78fd6087c209856515fe09ac1ac8289011e101c31b863b084a169440c80bb0ade175425c40bb85ae0d6410f82f701a60bca05cc7eb0b22137c2ec80b7944a2062058c1330306050a053c7eb014a0092051c2d702f606fc1fb81f70a8a151c55584df146a0bc41a440218906129c1eb84e100410066124801880f711c4239846f0fc50196005876c80c32e1c2ef842c8017002c26787790eee0184053876a80c3002c268837100f620fa005c379001501561ad84f48017028c3b4806100161dac1b582270ef1002e434805506c60e6c0058b8501ea0d44032810e80c301843bb40a781461da4432876680c31d9c030836706c61d940a2876a80c31d9c05188610736037c06e839d0dca018408780e301ea0d1c3b540618202046c15e806081471ddc3b687670eea029c24180a30ee6102c23682f90faa1dac1ad84b90baa173c2b8857f145208540628ba103fa1d4c071854f0a3a079c5c685070a2a1d9405d812906ce26fa053c3830ef1028e3b683750eda13443b782f90eea21343b3876512860f341e8877081430b641b583bc813b0e1413b409b879a00ca04bc887110a11b432b881b018e1f3c44081610e19024e1628379148e2de454280f100e5021e0a680870516233a043c087105d022e2688082810f021c466808b1192102c3ef81bf08f21c640bd87ff0365022e04388cd0fbe232c1b2887f098e175429a886303c6110c46281410e31021e466878d05721c62042c37504ed020e1c6807b872a0e4c00b4077933e2b6c222403d82fa183200bc03d002d01ce01e817e800b00f40024011807a0042034c03d0369018e01e81da80bf00f41604059807a0c6a02bc03d036d015601e827a80a700f41704051807a0b32026c03d092100fe02b803d82a20de45c0403b84ea085201ac2bd053100b61d585a30b6202040168b9102ee23e2016c3a5083e0f4c1d585a10b4616a42d882691495009640a8025005a1fe404f8373177626d41b180f50fb20b941cd87e7073a0d4420b835f170a1ae415a8269021e01a42eb402d805a027c3f388650fde0ddc01d80350fb100ee0128566806b1f9c432862d0c621ae40ae8806804b1f240128814805b089c40b4025813e13442678817004a12ec20581a316f21d7a012c0e3013e133c26888170976102c0d1875f004a0ffc3ec4025804a1fe441987e6804b027c543809f0f92205401287d9082e080c0d182e30ebd00961b0809e80330a0c01f4017800a0e62003c26b0695000e50b86b4800300944ce8017141a0a8c0018a0f005a2704012899d0032272408a8a130602273c003898d0116000401d8a08803300944ce8017141a273c003898d0116000c507802d1382032405382a314122a8c59640178006283c01689c1004a267400080171392033400c82a8802f000c507824f139e001c4c6808b005a2704012899d000204545098301055d001e00b89cf005a270406480350a0614540038025133a00d4284855f031a0a8c03d8a06806b00b44e089cf006a171c03189b2802f00b44e08003141e0094181899c800f203c5064003805a2704012899d0006005c506800701be26cc4cb89b3139e141428184fd0a2a00f4045898d031a04044e4804d135100f601689c116ce273a00bc9cf005a27040648093007a26cc00b802d138200f44d980a1139e024c05b89ff01c2014450980c900020c14504812704b206ba028c02d1382273c0498025133a045402f403d939e024c01689c1019200944ce8001007a284c08a8353024e145c54a810707f100f603b80df139e00b44e080c9000200f44c688ad01de0be41418181140d00f601689c1004a26744e78003012e10c425e825f1412281c182854b0562171a016c025133a273c00180511366036c01681a7000e28340858a11007a025c21884bd04be099c5048a07041a0a041118053075d00f6012899d0222272402889b3005a273c06d8003000e28340858a11131a0a1414d8a9511e900b6012899d022e284c08889c9139e000450780d7007a00b4506824f00aa263407782af04fa)) (q (ReplayFast.packedGroup 6 0x18c071858e80c7027412a847700c606fc30685ff07ea1cc409a874a80df027412a811d0bba038c261860d00c702743eb88330fed01565cd839880270544002801300b500fe1bb8a3d0bf6172c03c803e80270d8414583ff00c6173c02a801280c712ec581809c80ab12ec241809d1452293c5e586ef0f5201543ae80bb0f35016e04184bb0516027423b84a510ea120c02d836110a60b5c02a88451262200c18f80f70e0a0e942e685d503921f1a02dc4bb005e0a2c43a809d08ee2ecc42982d700aa114c1f98844800b05441bc8063000a02f42f740058976001404e837900b60c7c241847701b20cdc0828af70baa15c425081e304122de40d6406393b604a428a850300c6218417c80c50bd6271a031c0bd031607bc0ec89c702d2265c07c89ba800b2ecc14588750516204c0df809d097611dc252892305ae01cc1b380b900de001445888330d72038c2ea8ba1023a2bcc02580bf017a04bc4a58063009a1fb2039c4bb0516027403980e317422414243837b06d2218402d80dd023901ce145809d106601cc458409d926a02741ba809d09760a2c4ab80a71242291c13b85f3102221cc4a488e1037e29ea053c309013902861bc811c813b030c481809d014e24d204ec903091602743dd881110e6161c2f1893f02aa0b54470409d90e620440df822712ae031c09689490102240c050809d147e2482063c81108fe2382061c22712ad029e1b58bb31241027e42b87ad03521fea006c439001902761c0812d124202844a4409986ee0472045cb53092e0c5c12f821280af13040b58a6f012d011606a8ada802f00dc1bc8017093a06b419b80eb013205a40b88044806f022c102815106f2015c05788a1020a00dc08e408d88e6079409e8ab281170b140a8406980d202342538423034a00940458187013a07ec5998b250a8a031c29784f71619027643b8837013a010c432809f1766215204ec1a5084621dc51d85d70b9e28a4297808b030e129c0bc809d018a125c07b83a51522031c1b484f7147a03040ca80a7028e2e72045c5270a56022c2eb8a3b10ed0236113895900d20094296894480d3019411387bf0f7a05ec03485cf1452103c012860d01c6027c5d080430b3e2ecc3d540698f7a28ec0124043920e211c11389090e4e0ae43ce812d11fa23ec11389090912211c393890700d212ec21082b90f3a106455a885d100202342eb826906d2162c0218a8480d3241c39382271212211c15c879d11f62ad42eb85cf155628a406188fd15220da403440c383be071c012408b82fa07ec213845a804709ac1ae823d004500be045881f005e2094113882b01860da41b5814910420b1413b84d100ae02bc2fc85fc8187207c04b82d710520d6c113882b1466209a017c097044e20ac414802f0292219440f808b97662082017c82901160d5c1ad802e811720a423b82271056102c3cb85d70992162c410808501ee29f45238065067a209a017c2dd103d003604584d28013003400480c3005d009e01580270619032607b80851091031e0bc852b0342061a051c4ab074a122418383bd0b76028a00dc48507a6006a005c3cd07a611ec00540bb82f606fc1f981f6800302ec26880008177020c000403f865a0cbc01f40b98712001205bc1bf08e616ea057c39f002d02b60df82c302f60b3a053c07f002101b60368a84814b058c0ad89fc8147150c1a081f68027248c0098940811f0d6c1ae8096802b0054453408d882a11d2039c2bd0ba501be1c88004805300ac01489fa80431024010406d948e01ca031c1c5092a018a035c947002624a202ec4390009016e002839a808f2594102896c8077098c595401f83f6069401d401d951a035c0648a888037107c59d4013802a004c0ea87368027006c0098185003a21ec3bc887906b60fbc385401d802621d200dc01b0026061443d835b10ea1c2c19d83cd079e11ea00dc7cd0027061400a801310261bf440c835b00361d8c1ff880480370fbc0124013830a0b5c20383a3095206fc009874b0e921b5c20a817b12ae0d6c25c833b003e111c00d85d70baa08740b284e30a5614d424c808d0a760742009c05d002a10240df8185080e0e8c009875106b612e42ea85cf0566293c00e80e3008e2e843954047890e1d3a009c1bf05ae09f41d184a902f6016c52784e303ee038c0098ba11216121c4ac401388120d6c25c833b008e175c1e683cf0d9e14ac0ef80130c4501760c2840712761cec35e835b008d016e0bd8141081206fc2ca85270a662adc2ac8433011a074437183d907b602b4035401d95be0072023c4090972175429a85d70a562aac0df814102f60cec22382c3011a07441ec83db0a75006e0df8ab6802b006c02e847d074612a40c282d7002a19ac3338717105610540a081bf02f6016c0368ac3011a06240b1806b008e01bc05684f103a20fdc29185370a6603945558a4f09c60ed4599821909aa04dc0c7808e80db06fc0a082d708fa14a429a8155039a126445a406b82f606fc0a0841505ae11f427384f100d601b40c485290a6a05540e684990a75023e1db814a80db011c037406b82f606fc0a0841508fa0fdc0dc80e700dd016e1ee88b4808f016c13680a2802b061416b801b00ba11f410f835900da0504023892d086a09e413f859d002a01ac2ba80bb10f61b8c0df83e303560bfc129406d830a) (ReplayFast.packedGroup 6 0x2ac16d80e7006500660c38019093d008e0a8800b004500ce1d4844903fd003600581511766036c01c83ff16f2210c00a400b80e2173c51480670b3e004c02e83d307ae0f3400581df0ad9002e00980710b9e28a400584cd00ce167c02e83d3079a003437484930dd900360a880710b9e293c0098a290b6e002c266805d07a60f341b4800d01762e84060875b01e600ca006c01300e2173c51484cd00ce167c02e83e107be085452785d50ae2175c2c584830842102c081878b0c2218540df8ad306b6079c15980e300ee25b400680788017004c03881510b9e28a42db83690842102c2eb858b00ba002c1e680670b3e0f4c37f81a5088a0ad405880f7092a014c21783c314a208dc0204067802601741eb80710b9e28a410a81511766019c3d281fb109d019e009805d07a60f5c1e681511766077c48b405d802601c42e78a290b6e0da42ea85710bae162c241842102a211b420587f506ae004c03885cf145216dc1b485d50ae2175c2c5848308420544236840b00ce01743fa4071855a004a012c04d034a03aa009c02500e6035c021801301c20b6408380e5037e129420587390baa123406f8071025a01a206bca4700e601a4038407380e605445d980d70842102c021848b05ce00940d181bf0e721754227836b010e1eac5d8812d123101ce06b840b0346291c03940d782a2035c00a870707fe01a206bc83705ce11842e7857f0e0e01a4086885501ae0d12086c70704e201a206bc36910aa035c5c6405d863e0172085cbb3010d036606c821480bf089c02f4023844e008a084c2270aa90036113800c80d7089c035407d844e01f2083c2270775041611382348207089c1e24101844e2c4a07fc2270d5903f611386a881f7089c38540f9844e251a07ac2270d1903c6113884a81df089c48040eb844e1e82074c2270fe50396113887881c3089c49340df844e253a06ec2270ec5036e113885881ab089c3fe40cf844e1eba065c22711dd030e113891c817b089c47340a9844e2562053c22712150296113887a8133089c40c4097844e2032040c2270f9901d611386fc80e3089c3a74055844e1bd2027c2270e650136113872a8097089c3a34049844e1faa01dc2270e4100e6113883a806b089c4614031844e1e4a015c761034a1bea014c17b02fa1bca001c33106f2000c04085dd009e012c06e846316d221b2001c33106f2000c027804b014e08241c98397005201fc01580dd08c602a40888337021e097c137807080570cc4001804f0096029c1048393072e00a403f80cf06f20c7c05080f1020200ac0198335006a120400a864503b200540ab800f172a14c4024402b809e0cc41bc826701862dfc0a9804d006100a61bc80550241000e001802901060cc2014c00301c22d545b480d4800703845aa85b9012e00ec01c85db001a2bb400a802901fe040c0eb8129069a14542ad8a9d005626e44c980031552271408889a480570d341d6824300ea26444c7897b005608342cd83d5045d01d61418075136e26840018111138500a62dc8097001a2d54070803b005208042e040298b72025c00680e100720cc45aa803b071204740e980290152090c1008001087a02941f34097840603845b485d30661023e06582aa800f001c00a406d90ae14fc424405f8aa21a22011c40b07fe00541ae84b70b9e09ac252805f16f204b4523817701c6169c011890080bf0de402f8b7880c70ad415e808f033d017e2ee8b7301e201b40a780bd00bd00b61138063084600b43e04063802a089c49d802d00c62e84473887b0f8205f45d98929081a038c21483a5010a2542031c22712762ecc494890b05b20054473895908b2018c5a6894681270ea41d387c512c501e61d483a712c204ac4b5402d844e24ec11380150ffe2ecc494802d171a239a016c5890a9221ec40c8ad30ea100561138015005a229200ac28b005a2ecc00a889c808f06940234057840a2592017c09d00f100b60a88099005e00b406d8057037e11443c28bb309061df4564809680af054404980db005e02643aa802d03f6109c02b40db805a0b9c04c802f01b61d5415c86f681b700bc0df81511766026401680db0efa1b9c1b585ff07e6052206dc02d05720d54389409982a22de4040837901e2048403680bd0336017a049cbb30fa500b601688a280a30b640df8473016e07a416d8758805b01440a48bb311360dac017848b005a1e1c0f987da805b01440a4848b094e22cc096809306f210dc454857d005901460178a470f0e07ec3ed8051018a22cc04c84cd01c603662f0854103d10146062837700de020c0f781ed01320144082839c81af038c1be40d5800a01e2069c46d08e61f2a067c0690e9900de488859e800b00dc002406f80de0012049c093000901f621c807c819b112c00240c788d60012028c0510009030e21c83e4817310ac00240a7887206ea04ec2c50009020e268800480f31134002407380d21bc2037c0371681018e5db84da8013125c004405b895604e2002c005106a001403188e300b612ec2418a470fca06a43c7405b800a20d404e84bb08da018c119805b000a238c45e8467012e0ffc2c14063851608ca02dc005010e2ecc119401397660542002c151000a0a2c04e835b17660fac429892309761fdc1aa83ff0f5100160098151000a016c041828b17660de403780c50152))) (q (q (ReplayFast.packedGroup 5 0x21c3c881fb00a1006e00d8001025a237200ec0170039006e1d280170016120c0a88bb3094e000441c80871182167c16c85e3016e1fa200bc00303c605440008023007e1e42001c001002e000c46e807b0035000e0968002802f005c001800108e2006c0968a4711fd006e001800b07a62df40b383b3028e08ac1b480b2802f01ec0a88bb300022c6c001800b002e20e404387e9037e0dac1de83b316d6237200bc1511766000458d80030642005c42b87fb0033016c096891a800705445d980030032008c00f801b010d008e0a8800b00022e843f4883901c607ec06c401f8006007600088c08037002c2cf85e30ae217942c5801902a21084000801b01a61c240e5840f034a0c7c22282b506f202c200dc0010016167c2f1801b03f60b64241836b0aee009c2f2858b0a5e108431986fb0056103c00f8573032e0f7c1f08089003a274410389d48037120c1b581f28033000c0008790800705445d98001000601943d680170f3e2e843b080e30de602b43da4017806e002a001c4710016108400181fb0bda0c8400ac00b099a17842a081fb02a200042cb840307e61fc2001c01708e205440008709002a103c0d2801b01ee0de404282bd000602ba00ac4710016120c0a88421000200540308a7710920da4062808b0192048c0d8805916f9005e238800b02a22ecc210800110ae07ec20285ed07a60c8448d808511d9004e0fd87ac801b00041e6828f07ae077c298400b8002026405281bf095600b405480f907ae03e41d180bd00d6160407680a68003004c0a88bb300160ab42e78a4f0baa15c42eb858b08da102c252800101fe036c07e80d5009e06fc05d80cb090e021c0808bb10b66079c2dd80c3079a0f7c1f083f103be01dc02380ce800305440058013055a175c2c585d5094a006401c800d010203ec1ad82d7020a019424f8573056a0de400b82cb01620004078831f12e6121c0e440198016017c0a88013055a173c52785d50ae2175c2c5846d0816008c00c80f5006200ec0248109084605f42b981bf007a02ec222808d01c60d0c01a84870802011402b80928033008c009815100160ab42ea846d0816129416b83790032015403a81bf007a2bcc071804b05ea028408f804d017e01fc04d86ae803305441bc835b0046002c02f8013055a173c52785d70b16175400c802504ee02ec04a8096804b05441bc80230016004c15685d70b16102c07580e9004a108c2b9803d1722018c1e680e301de02c4050812f0785006616b835b0016004c15685cf149e17542b885770ade175c295846d0816129424386af064211041a78b8707c225c4068801901ba06fc5698b330802) (ReplayFast.packedGroup 3 0x26004801305ae11c400181e302a2002c000800f002200fc4248729037e103c0bd80a3025a23fa008c151001600043cf80650de6031424b83770bd206fc014840f05be028c18e82390f6d003e009800303c6002c000801510921c2453481a5037a008443340098006078c0a88001002e1fc4062849706ee17a40048123001e004200bc0010f96004c005848308421154190836b079a0f4c048880b0456077c1e48761028e00ac2d6401380021fa400e801702a22ecc00584210002006c00f85e3042a167c009806c803f006c00e800b02a22ecc00080230b3e17842a0801e8047042c0a8401f8906129c41c86870d06)) (q (ReplayFast.packedGroup 2 0xde4063808e80030004001874d0002000c0a88bb3124a002c0348a4716f20ffc02180e3000d000e0a880011766002442b80130006078c00584830ff6027c01f88ed06420b5400c40098026000c0f1800b09060004004845506420dac2cf83cd07ae178c2bb8bb9016a07640a38867001a0a3c2d681df00f9) (ReplayFast.packedGroup 0 0x40a88003000a020c017400382a2000404e80b901060014066806f0316)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15896 : (runProg 6 (evenMask 217) (s15896,get4 s15896 0) p15896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124) u126 126)
  have good : Claims4 f s15896 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5400 u48 48) u90 90) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z7659 u64 64) u95 95),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u117 Z2740 117),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z5666 u106 106) u114 114),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,Z1935,Z2999,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z5810,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,Z2196,Z3418,(R (R (R Z5109 u86 86) u93 93) u114 114)⟩,⟨⟨(R u117 Z1065 117),Z6801,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u103 (R u79 Z2442 79) 103),Z3735,Z5253⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5525 u48 48) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1734,(R Z7832 u64 64),Z1734,Z1734⟩,(R u53 Z2808 53),Z4250⟩,⟨⟨(R u1 Z389 1),(R Z5688 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u103 Z2008 103),(R Z3075 u64 64),(R Z4622 u48 48)⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z5833 u126 126),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,Z2245,Z3498,(R (R Z5156 u86 86) u106 106)⟩,⟨⟨(R Z1181 u95 95),(R Z7015 u64 64),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2506 u80 80),Z3786,Z5284⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5553 u93 93) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u4 Z1822 4),(R Z2881 u64 64),(R Z4386 u93 93)⟩,⟨⟨(R u79 Z532 79),(R (R Z5759 u106 106) u126 126),(R u79 Z532 79),(R u79 Z532 79)⟩,(R u103 Z2061 103),(R Z3235 u64 64),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z882,(R Z5859 u114 114),Z882,Z882⟩,Z2310,Z3591,(R (R (R Z5180 u86 86) u114 114) u124 124)⟩,⟨⟨(R u57 Z1244 57),(R Z7237 u64 64),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2649,Z3854,(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5570 u48 48) u93 93) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u68 Z1860 68),(R u57 Z2928 57),Z4494⟩,⟨⟨(R u68 Z592 68),(R (R Z5784 u106 106) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u121 Z2125 121),Z3341,(R Z4730 u126 126)⟩,⟨⟨(R u4 Z987 4),Z6277,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2376,Z3647,(R (R Z5206 u90 90) u126 126)⟩,⟨⟨(R (R u91 Z1393 91) u95 95),Z7540,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2684,Z3882,(R (R (R Z5375 u48 48) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5407 u90 90) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z7672 u64 64),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,(R u53 Z2754 53),(R Z4190 u90 90)⟩,⟨⟨(R u4 Z341 4),(R Z5671 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1945,(R u57 Z3010 57),(R Z4585 u106 106)⟩,⟨⟨(R u78 Z696 78),(R Z5815 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,Z2212,Z3427,(R (R (R Z5113 u86 86) u93 93) u126 126)⟩,⟨⟨(R Z1101 u30 30),Z6823,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2481,Z3741,Z5257⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5530 u93 93) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R Z1764 u106 106) u114 114),(R u117 Z2834 117),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u65 Z415 65),(R Z5700 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u103 Z2021 103),(R u57 (R u53 Z3122 53) 57),Z4645⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z5837 u126 126),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,(R Z2264 u48 48),Z3530,(R (R Z5163 u86 86) u126 126)⟩,⟨⟨Z1195,(R Z7036 u64 64),Z1195,Z1195⟩,(R u57 (R u53 Z2525 53) 57),Z3803,Z5288⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5557 u93 93) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u4 Z1831 4),Z2906,(R Z4402 u93 93)⟩,⟨⟨(R u4 Z551 4),(R Z5764 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u103 Z2066 103),(R Z3261 u95 95),(R Z4698 u124 124)⟩,⟨⟨(R Z938 u27 27),(R Z5864 u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2320,Z3596,(R (R Z5187 u86 86) u124 124)⟩,⟨⟨Z1291,(R Z7342 u64 64),Z1291,Z1291⟩,Z2663,Z3861,(R (R (R Z5337 u90 90) u93 93) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5577 u93 93),Z228,Z228⟩,Z1871,(R u121 Z2944 121),Z4510⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5789 u48 48),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z2145,Z3355,(R Z5064 u86 86)⟩,⟨⟨(R u68 Z1002 68),(R Z6329 u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2401,Z3689,(R Z5226 u93 93)⟩,⟨⟨(R (R Z1415 u27 27) u32 32),Z7544,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u53 Z2721 53),Z3886,(R (R (R Z5380 u90 90) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5413 u90 90) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1689 65),(R Z7684 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2758 53),Z4217⟩,⟨⟨(R u4 Z351 4),(R Z5677 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1963,(R u121 (R u91 Z3038 91) 121),(R Z4594 u48 48)⟩,⟨⟨(R u79 Z742 79),(R (R Z5820 u48 48) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2224,Z3445,(R Z5134 u86 86)⟩,⟨⟨Z1146,(R Z6868 u64 64),Z1146,Z1146⟩,Z2491,Z3757,(R (R Z5275 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5544 u48 48) u93 93) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u103 Z1796 103),(R u117 Z2845 117),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R Z462 u14 14),Z5704,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u103 Z2028 103),(R Z3179 u64 64),(R (R Z4662 u48 48) u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z5845 u48 48) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2289 u106 106) u124 124),Z3550,(R Z5168 u86 86)⟩,⟨⟨(R u96 Z1213 96),Z7092,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2581,Z3828,(R (R Z5295 u48 48) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5561 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u4 Z1837 4),(R u57 Z2914 57),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5768 u48 48) u106 106) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2082,(R u96 Z3310 96),(R Z4714 u126 126)⟩,⟨⟨(R u91 Z954 91),(R Z5868 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2345,Z3613,(R (R Z5192 u86 86) u126 126)⟩,⟨⟨(R Z1313 u30 30),(R (R Z7435 u80 80) u95 95),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2668,Z3874,(R Z5354 u90 90)⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R Z5581 u93 93) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,(R u117 Z1905 117),(R u57 Z2949 57),(R Z4557 u106 106)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5797 u48 48),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,Z2154,Z3375,(R (R Z5070 u86 86) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z6473,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u103 Z2429 103),Z3710,(R Z5230 u93 93)⟩,⟨⟨Z1461,Z7554,Z1461,Z1461⟩,(R u53 Z2726 53),(R Z4142 u86 86),(R (R Z5388 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5417 u90 90) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1720,(R Z7788 u95 95),Z1720,Z1720⟩,(R u53 Z2762 53),(R Z4230 u114 114)⟩,⟨⟨(R u68 Z366 68),(R Z5684 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1972,Z3061,Z4606⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R Z5829 u124 124),(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,Z2238,Z3471,(R (R Z5149 u86 86) u106 106)⟩,⟨⟨Z1161,(R (R Z6945 u64 64) u80 80),Z1161,Z1161⟩,(R Z2502 u80 80),Z3778,(R Z5279 u114 114)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1805,Z2859,(R Z4310 u90 90)⟩,⟨⟨(R Z515 u15 15),(R Z5753 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,(R (R Z2052 u39 39) u48 48),(R Z3183 u30 30),(R Z4669 u48 48)⟩,⟨⟨(R u65 Z840 65),(R (R Z5851 u48 48) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2293 u124 124),Z3583,(R (R (R Z5176 u48 48) u86 86) u126 126)⟩,⟨⟨(R u96 Z1228 96),(R Z7162 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2623,Z3835,(R Z5307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5565 u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u68 Z1853 68),(R u57 Z2921 57),Z4478⟩,⟨⟨(R u4 Z566 4),(R (R Z5773 u48 48) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u57 Z2095 57),Z3323,(R (R Z4722 u124 124) u126 126)⟩,⟨⟨Z970,(R (R Z5872 u124 124) u126 126),Z970,Z970⟩,Z2353,Z3635,(R (R Z5201 u48 48) u90 90)⟩,⟨⟨(R (R u91 Z1388 91) u95 95),(R (R Z7478 u64 64) u80 80),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2678,Z3878,(R (R Z5360 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u79 Z315 79),(R (R Z5585 u93 93) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,(R u117 Z1914 117),(R u57 Z2953 57),(R (R Z4563 u48 48) u106 106)⟩,⟨⟨(R u79 Z640 79),(R Z5802 u114 114),(R u79 Z640 79),(R u79 Z640 79)⟩,Z2189,Z3385,(R (R (R Z5082 u86 86) u90 90) u114 114)⟩,⟨⟨(R u53 Z1027 53),Z6734,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u103 (R u79 Z2436 79) 103),Z3725,(R Z5234 u93 93)⟩,⟨⟨Z1473,(R Z7577 u64 64),Z1473,Z1473⟩,(R u53 Z2732 53),(R (R Z4168 u86 86) u114 114),(R (R Z5394 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5401 u48 48) u90 90) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z7661,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,(R u117 Z2744 117),(R Z4185 u86 86)⟩,⟨⟨Z334,(R Z5668 u106 106),Z334,Z334⟩,Z1937,(R u57 Z3000 57),(R (R Z4581 u106 106) u126 126)⟩,⟨⟨(R u78 Z687 78),(R Z5812 u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,Z2198,Z3422,(R (R Z5110 u86 86) u93 93)⟩,⟨⟨Z1082,Z6802,Z1082,Z1082⟩,(R u103 Z2444 103),Z3737,Z5254⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5527 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1735,(R Z7842 u64 64),Z1735,Z1735⟩,(R u53 Z2810 53),Z4251⟩,⟨⟨(R u1 Z392 1),(R (R Z5691 u48 48) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u103 Z2010 103),(R Z3078 u64 64),(R Z4626 u114 114)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5834,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2252,Z3501,(R (R Z5159 u86 86) u114 114)⟩,⟨⟨Z1182,(R Z7021 u64 64),Z1182,Z1182⟩,(R u57 (R u53 Z2512 53) 57),Z3787,(R Z5285 u48 48)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5554 u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u4 Z1825 4),Z2882,(R Z4390 u93 93)⟩,⟨⟨(R u91 Z535 91),(R Z5760 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u103 Z2062 103),Z3237,(R (R Z4686 u114 114) u126 126)⟩,⟨⟨Z885,(R (R (R Z5860 u114 114) u124 124) u126 126),Z885,Z885⟩,Z2313,Z3593,(R (R (R Z5181 u86 86) u114 114) u126 126)⟩,⟨⟨(R u57 Z1254 57),(R Z7271 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2660,Z3858,(R (R Z5331 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5571 u48 48) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u68 Z1862 68),(R u57 Z2929 57),(R Z4502 u124 124)⟩,⟨⟨Z599,(R Z5785 u106 106),Z599,Z599⟩,(R u121 Z2126 121),Z3351,(R Z4731 u126 126)⟩,⟨⟨(R u4 Z989 4),(R Z6289 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u78 Z2378 78),Z3651,(R Z5207 u90 90)⟩,⟨⟨Z1394,Z7541,Z1394,Z1394⟩,(R (R Z2716 u114 114) u124 124),Z3883,(R (R (R Z5376 u90 90) u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5410 u90 90) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1659,Z7674,Z1659,Z1659⟩,(R u53 Z2755 53),(R Z4198 u93 93)⟩,⟨⟨(R u4 Z345 4),(R Z5673 u48 48),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1948,(R u57 Z3011 57),(R Z4586 u106 106)⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z5816 u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,Z2213,Z3430,(R (R Z5114 u86 86) u93 93)⟩,⟨⟨Z1129,Z6825,Z1129,Z1129⟩,Z2482,Z3750,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5531 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1765,(R u117 (R u103 Z2835 103) 117),(R Z4294 u90 90)⟩,⟨⟨Z450,Z5701,Z450,Z450⟩,(R u103 Z2024 103),(R u57 (R u53 Z3123 53) 57),Z4646⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z5838 u48 48) u114 114),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,(R Z2267 u48 48),Z3531,(R Z5164 u86 86)⟩,⟨⟨Z1198,Z7087,Z1198,Z1198⟩,(R u121 (R u117 Z2544 117) 121),Z3806,(R Z5289 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5558 u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u4 Z1833 4),Z2909,(R Z4404 u93 93)⟩,⟨⟨(R u4 Z554 4),(R (R Z5765 u106 106) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2070,(R Z3263 u95 95),(R Z4702 u126 126)⟩,⟨⟨(R Z942 u27 27),Z5865,(R Z942 u27 27),(R Z942 u27 27)⟩,Z2321,Z3606,(R Z5189 u86 86)⟩,⟨⟨Z1302,(R Z7365 u95 95),Z1302,Z1302⟩,Z2665,Z3866,(R (R (R Z5338 u90 90) u93 93) u126 126)⟩⟩,⟨⟨⟨Z244,(R (R Z5578 u93 93) u124 124),Z244,Z244⟩,(R u53 Z1879 53),(R (R u121 Z2945 121) u122 122),Z4511⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5793 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,Z2147,Z3357,(R (R Z5067 u86 86) u114 114)⟩,⟨⟨(R u68 Z1004 68),(R Z6333 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2413,Z3691,(R Z5227 u93 93)⟩,⟨⟨(R (R Z1419 u27 27) u32 32),(R Z7545 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u53 Z2722 53),Z3907,(R (R Z5381 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5414 u90 90),Z35,Z35⟩,⟨(R u65 Z1694 65),(R Z7686 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2759 53),Z4218⟩,⟨⟨(R u4 Z352 4),(R Z5678 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1965,(R u121 Z3039 121),(R Z4595 u48 48)⟩,⟨⟨(R u79 Z744 79),(R (R Z5821 u48 48) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2230,Z3446,(R (R Z5135 u86 86) u124 124)⟩,⟨⟨Z1151,(R Z6873 u64 64),Z1151,Z1151⟩,Z2492,Z3763,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5546 u93 93) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u103 Z1797 103),(R u117 (R u103 Z2846 103) 117),(R (R Z4305 u90 90) u126 126)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5705 u124 124) u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u103 Z2029 103),(R (R Z3180 u30 30) u64 64),(R (R Z4663 u48 48) u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z5847 u48 48) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2290 u106 106),Z3563,(R Z5171 u86 86)⟩,⟨⟨(R u96 Z1216 96),(R Z7117 u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2582,Z3829,(R (R Z5296 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5562 u93 93),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u4 Z1838 4),(R u57 Z2917 57),(R Z4418 u93 93)⟩,⟨⟨(R u4 Z561 4),(R (R Z5770 u48 48) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,Z2083,(R (R Z3311 u124 124) u126 126),Z4717⟩,⟨⟨(R u91 Z958 91),(R (R Z5869 u124 124) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2346,Z3620,(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R u91 Z1375 91),(R (R Z7456 u80 80) u95 95),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2671,Z3875,(R Z5355 u90 90)⟩⟩,⟨⟨⟨Z281,(R (R Z5582 u93 93) u126 126),Z281,Z281⟩,(R u117 (R u103 Z1909 103) 117),(R u57 Z2950 57),(R Z4558 u106 106)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5799 u48 48) u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,Z2157,Z3380,(R (R Z5071 u86 86) u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6477,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u79 Z2431 79),Z3712,(R Z5231 u93 93)⟩,⟨⟨(R Z1469 u30 30),Z7557,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2728 53),(R (R Z4150 u86 86) u106 106),(R Z5389 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5522 u93 93) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1723,(R (R Z7790 u64 64) u95 95),Z1723,Z1723⟩,(R u53 Z2763 53),Z4238⟩,⟨⟨(R u68 Z367 68),(R Z5685 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1973,Z3072,(R Z4613 u126 126)⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5830 u126 126),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,Z2240,Z3472,(R (R (R Z5150 u48 48) u86 86) u106 106)⟩,⟨⟨(R Z1176 u95 95),(R Z6970 u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z2503 u80 80),Z3780,Z5281⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5550 u93 93) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u103 Z1808 103),Z2865,(R Z4311 u90 90)⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5756 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,(R (R Z2055 u39 39) u48 48),(R Z3232 u64 64),(R Z4670 u48 48)⟩,⟨⟨Z869,(R (R Z5852 u48 48) u126 126),Z869,Z869⟩,(R (R Z2294 u106 106) u124 124),Z3585,(R (R Z5177 u48 48) u86 86)⟩,⟨⟨(R Z1231 u86 86),(R Z7169 u64 64),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2634,Z3837,(R Z5308 u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5566 u48 48) u93 93) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u68 Z1854 68),(R u57 Z2922 57),Z4480⟩,⟨⟨(R u68 Z574 68),(R (R Z5778 u106 106) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u57 Z2097 57),Z3327,(R Z4726 u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z6098 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2354,Z3642,(R Z5203 u90 90)⟩,⟨⟨(R (R u91 Z1389 91) u95 95),(R (R Z7485 u64 64) u80 80),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,Z2679,Z3879,(R (R Z5361 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z5586 u93 93) u126 126),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,(R u117 Z1917 117),(R u57 Z2954 57),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u78 Z683 78),(R (R Z5804 u114 114) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,Z2191,Z3386,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨(R u53 Z1032 53),(R Z6747 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u79 Z2437 79),Z3727,Z5249⟩,⟨⟨Z1568,(R Z7617 u64 64),Z1568,Z1568⟩,(R u53 Z2735 53),(R Z4170 u86 86),(R (R Z5395 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5402 u48 48) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z7663,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,(R u117 Z2745 117),(R Z4186 u86 86)⟩,⟨⟨(R u4 Z335 4),(R (R Z5669 u106 106) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1939,(R u57 Z3001 57),(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z5813,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,Z2207,Z3424,(R (R Z5111 u86 86) u93 93)⟩,⟨⟨(R Z1098 u30 30),Z6803,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u103 (R u79 Z2445 79) 103),Z3738,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5528 u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1760 u106 106),(R u53 Z2817 53),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u1 Z395 1),(R Z5692 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u103 Z2012 103),(R u57 (R u53 Z3110 53) 57),Z4630⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5835 u124 124) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z2256,Z3505,(R Z5161 u86 86)⟩,⟨⟨Z1186,(R Z7026 u64 64),Z1186,Z1186⟩,(R u57 (R u53 Z2518 53) 57),Z3789,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5555 u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u4 Z1827 4),(R Z2883 u64 64),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z5762 u106 106) u114 114),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,(R u103 Z2064 103),(R Z3259 u95 95),(R Z4690 u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5861 u114 114) u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2316,Z3594,(R (R Z5182 u86 86) u114 114)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z7282 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2661,Z3859,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5572 u93 93) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u68 Z1863 68),(R u121 Z2937 121),(R Z4506 u126 126)⟩,⟨⟨Z618,(R (R Z5787 u106 106) u124 124),Z618,Z618⟩,(R u121 Z2128 121),Z3352,(R (R Z5059 u86 86) u93 93)⟩,⟨⟨(R u4 Z990 4),(R Z6301 u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u78 Z2383 78),Z3675,(R Z5223 u93 93)⟩,⟨⟨Z1409,Z7542,Z1409,Z1409⟩,(R Z2717 u124 124),Z3884,(R (R Z5378 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5411 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z1663 1),(R Z7677 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2756 53),Z4206⟩,⟨⟨(R u4 Z346 4),Z5675,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1949,(R u57 Z3013 57),(R Z4587 u106 106)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5817 u48 48) u114 114),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,Z2215,Z3441,(R (R Z5128 u86 86) u106 106)⟩,⟨⟨Z1130,(R Z6828 u64 64),Z1130,Z1130⟩,Z2483,Z3753,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5542 u93 93) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1787 u39 39),(R u117 Z2836 117),(R (R Z4301 u90 90) u124 124)⟩,⟨⟨Z456,(R Z5702 u124 124),Z456,Z456⟩,(R u103 Z2025 103),(R u121 (R u117 Z3142 117) 121),Z4647⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z5840 u48 48) u114 114) u124 124),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,Z2273,Z3534,(R (R Z5165 u48 48) u86 86)⟩,⟨⟨(R Z1203 u32 32),Z7089,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3823,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5559 u48 48) u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u4 Z1834 4),Z2910,(R Z4406 u93 93)⟩,⟨⟨(R u4 Z555 4),(R (R Z5766 u106 106) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2073,(R u96 Z3299 96),Z4706⟩,⟨⟨(R u91 Z945 91),(R (R Z5866 u124 124) u126 126),(R u91 Z945 91),(R u91 Z945 91)⟩,Z2342,Z3608,(R (R (R Z5190 u86 86) u124 124) u126 126)⟩,⟨⟨(R Z1310 u30 30),(R (R Z7425 u80 80) u95 95),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2666,Z3868,(R (R Z5339 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5579 u93 93) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u53 Z1891 53),(R u57 Z2947 57),(R Z4553 u106 106)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5794 u126 126),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,Z2149,Z3359,(R Z5068 u86 86)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6345 u64 64) u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2423 u15 15) u39 39) u48 48),Z3692,(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R u96 (R u91 Z1425 91) 96),Z7552,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u53 Z2724 53),(R Z4122 u86 86),(R (R Z5383 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z1700 65),(R Z7687 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2760 53),Z4219⟩,⟨⟨(R u4 Z353 4),Z5679,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1968,(R u121 (R u91 Z3040 91) 121),(R Z4598 u114 114)⟩,⟨⟨(R u79 Z746 79),(R Z5822 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2235,Z3469,(R (R Z5136 u86 86) u126 126)⟩,⟨⟨Z1152,(R Z6883 u64 64),Z1152,Z1152⟩,Z2494,Z3775,Z5277⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5547 u93 93) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,(R u103 Z1802 103),(R u117 Z2847 117),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z493,(R Z5706 u124 124),Z493,Z493⟩,Z2030,(R (R Z3181 u30 30) u64 64),(R (R Z4664 u48 48) u124 124)⟩,⟨⟨(R u1 Z825 1),(R (R Z5848 u48 48) u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2291 u106 106) u124 124),Z3566,(R (R (R Z5172 u48 48) u86 86) u114 114)⟩,⟨⟨(R u96 Z1217 96),(R Z7140 u95 95),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2585,Z3830,(R (R Z5301 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5563 u93 93) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u68 Z1848 68),(R u57 Z2918 57),(R Z4419 u93 93)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5771 u48 48) u106 106) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u57 Z2086 57),Z3319,Z4718⟩,⟨⟨(R u91 Z961 91),(R Z5870 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2347,Z3629,(R Z5196 u90 90)⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z7460 u64 64) u80 80) u95 95),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2673,Z3876,(R (R Z5356 u48 48) u90 90)⟩⟩,⟨⟨⟨(R (R Z303 u15 15) u39 39),(R Z5583 u93 93),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z2951 57),(R Z4559 u106 106)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5800 u48 48) u126 126),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,Z2159,Z3382,(R Z5072 u86 86)⟩,⟨⟨(R u68 Z1016 68),(R Z6581 u95 95),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u103 Z2432 103),Z3713,(R (R Z5232 u93 93) u124 124)⟩,⟨⟨(R Z1471 u30 30),Z7558,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2729 53),(R (R Z4165 u86 86) u114 114),(R (R Z5390 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5523 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1726,(R Z7817 u64 64),Z1726,Z1726⟩,(R u117 Z2782 117),(R Z4242 u124 124)⟩,⟨⟨(R u68 Z373 68),Z5686,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1974,(R Z3073 u64 64),(R Z4615 u126 126)⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z5831,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,Z2241,Z3477,(R (R (R Z5151 u86 86) u106 106) u114 114)⟩,⟨⟨(R Z1179 u95 95),(R Z6981 u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R Z2504 u80 80),Z3782,(R Z5282 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5551 u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1815,Z2878,(R Z4374 u93 93)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5757 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,(R u103 Z2058 103),(R Z3233 u64 64),(R Z4671 u48 48)⟩,⟨⟨Z875,(R (R Z5855 u114 114) u126 126),Z875,Z875⟩,Z2295,Z3586,(R (R Z5178 u86 86) u114 114)⟩,⟨⟨Z1235,(R Z7172 u64 64),Z1235,Z1235⟩,Z2635,Z3839,(R (R Z5310 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5567 u48 48) u93 93),(R u1 Z181 1),(R u1 Z181 1)⟩,(R u68 Z1857 68),(R u57 Z2926 57),Z4482⟩,⟨⟨(R u68 Z581 68),(R (R Z5781 u106 106) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u121 Z2121 121),Z3331,(R Z4727 u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z6100 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2356,Z3644,(R Z5204 u90 90)⟩,⟨⟨(R (R u91 Z1390 91) u95 95),(R (R Z7488 u64 64) u80 80),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,Z2680,Z3880,(R Z5362 u90 90)⟩⟩,⟨⟨⟨(R u79 Z321 79),(R Z5663 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,Z1924,(R u57 Z2955 57),(R Z4570 u106 106)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5808 u124 124),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,Z2194,Z3413,(R (R Z5087 u86 86) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6792 u64 64) u80 80),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u103 Z2438 103),Z3729,Z5250⟩,⟨⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z7632 u64 64),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,(R u53 Z2736 53),(R Z4174 u86 86),(R Z5396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5405 u90 90) u114 114) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1650 96),(R Z7666 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u117 Z2751 117),(R Z4187 u86 86)⟩,⟨⟨(R u4 Z339 4),(R (R Z5670 u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1942,(R u57 Z3002 57),(R (R Z4583 u106 106) u126 126)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5814 u124 124) u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,Z2210,Z3425,(R (R (R Z5112 u86 86) u93 93) u124 124)⟩,⟨⟨(R Z1100 u30 30),Z6821,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u103 (R u79 Z2447 79) 103),Z3739,(R Z5256 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5529 u93 93) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1762 u106 106) u114 114),(R u53 Z2821 53),(R Z4266 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5697 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u103 Z2016 103),(R u57 (R u53 Z3116 53) 57),Z4634⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5836 u124 124),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,Z2258,Z3527,(R (R Z5162 u86 86) u124 124)⟩,⟨⟨Z1189,(R Z7030 u64 64),Z1189,Z1189⟩,(R u57 (R u53 Z2524 53) 57),Z3801,Z5287⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5556 u93 93) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u4 Z1828 4),Z2904,(R (R Z4398 u93 93) u114 114)⟩,⟨⟨(R u4 Z548 4),(R Z5763 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u103 Z2065 103),(R Z3260 u95 95),Z4694⟩,⟨⟨Z917,(R (R Z5862 u114 114) u126 126),Z917,Z917⟩,Z2318,Z3595,(R Z5186 u86 86)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R Z7289 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2662,Z3860,(R (R Z5336 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5575 u93 93) u114 114) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u68 Z1864 68),(R u121 Z2938 121),Z4509⟩,⟨⟨Z619,(R (R Z5788 u106 106) u126 126),Z619,Z619⟩,Z2138,Z3353,(R Z5061 u86 86)⟩,⟨⟨(R u68 Z999 68),(R (R Z6313 u80 80) u95 95),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u78 Z2389 78),Z3677,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z1410,Z7543,Z1410,Z1410⟩,(R (R Z2718 u114 114) u124 124),Z3885,(R (R (R Z5379 u90 90) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5412 u90 90) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1680,(R Z7681 u64 64),Z1680,Z1680⟩,(R u53 Z2757 53),(R Z4214 u106 106)⟩,⟨⟨(R u4 Z347 4),Z5676,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1954,(R u121 Z3037 121),Z4590⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5818 u48 48),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,Z2220,Z3443,(R (R Z5132 u86 86) u114 114)⟩,⟨⟨Z1134,(R Z6862 u64 64),Z1134,Z1134⟩,Z2485,Z3756,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5543 u93 93) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1788 u39 39),(R u117 (R u103 Z2844 103) 117),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R Z461 u14 14),(R Z5703 u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u103 Z2027 103),(R u121 (R u117 Z3148 117) 121),(R Z4655 u48 48)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5844 u48 48) u124 124),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,Z2275,Z3540,(R (R Z5166 u86 86) u114 114)⟩,⟨⟨(R Z1207 u32 32),Z7091,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2576,Z3827,Z5291⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5560 u93 93) u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u4 Z1836 4),Z2911,(R (R Z4410 u93 93) u124 124)⟩,⟨⟨(R u4 Z557 4),(R Z5767 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,Z2076,(R u96 Z3300 96),Z4707⟩,⟨⟨(R u91 Z948 91),(R Z5867 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,Z2344,Z3609,(R (R Z5191 u86 86) u124 124)⟩,⟨⟨(R Z1311 u30 30),(R (R Z7433 u64 64) u80 80),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2667,Z3873,(R (R Z5353 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5580 u93 93),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 Z2948 57),(R Z4554 u106 106)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5795,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,Z2151,Z3373,(R Z5069 u86 86)⟩,⟨⟨(R u68 Z1010 68),Z6381,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R Z2426 u15 15) u39 39) u48 48),Z3696,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨(R u96 (R u91 Z1426 91) 96),Z7553,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u53 Z2725 53),(R (R Z4134 u86 86) u93 93),(R (R Z5387 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5416 u90 90) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1706,(R Z7787 u95 95),Z1706,Z1706⟩,(R u53 Z2761 53),Z4222⟩,⟨⟨(R u68 Z361 68),Z5683,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1971,(R u121 (R u91 Z3041 91) 121),Z4602⟩,⟨⟨(R u79 Z749 79),(R Z5823 u114 114),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2237,Z3470,(R Z5137 u86 86)⟩,⟨⟨Z1153,(R Z6916 u64 64),Z1153,Z1153⟩,Z2497,Z3776,(R Z5278 u48 48)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5548 u93 93) u106 106) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,(R u103 Z1803 103),(R u117 (R u103 Z2848 103) 117),(R Z4309 u90 90)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5707 u126 126),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,Z2046,(R (R Z3182 u30 30) u64 64),(R (R Z4666 u48 48) u126 126)⟩,⟨⟨Z833,(R (R (R Z5850 u48 48) u124 124) u126 126),Z833,Z833⟩,(R (R Z2292 u106 106) u124 124),Z3568,(R (R (R Z5175 u48 48) u86 86) u124 124)⟩,⟨⟨(R u96 Z1226 96),(R Z7151 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2622,Z3833,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5564 u93 93) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u68 Z1851 68),(R u57 Z2920 57),(R Z4475 u106 106)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5772 u48 48) u106 106) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u57 Z2089 57),Z3321,Z4719⟩,⟨⟨Z966,(R Z5871 u126 126),Z966,Z966⟩,Z2348,Z3633,(R Z5199 u90 90)⟩,⟨⟨(R u91 Z1387 91),(R (R Z7467 u64 64) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2677,Z3877,(R Z5359 u90 90)⟩⟩,⟨⟨⟨(R Z304 u39 39),(R (R (R Z5584 u93 93) u124 124) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u117 (R u103 Z1913 103) 117),(R u57 Z2952 57),(R (R Z4562 u48 48) u106 106)⟩,⟨⟨(R u79 Z638 79),(R Z5801 u48 48),(R u79 Z638 79),(R u79 Z638 79)⟩,Z2161,Z3384,(R (R Z5076 u86 86) u90 90)⟩,⟨⟨Z1023,(R Z6685 u64 64),Z1023,Z1023⟩,(R u79 Z2434 79),Z3719,(R (R Z5233 u93 93) u126 126)⟩,⟨⟨(R Z1472 u30 30),Z7561,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u53 Z2731 53),(R (R Z4167 u86 86) u114 114),(R Z5393 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5524 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1729,(R Z7822 u64 64),Z1729,Z1729⟩,(R u53 Z2807 53),(R Z4246 u126 126)⟩,⟨⟨(R u68 Z379 68),(R (R Z5687 u48 48) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1976,(R Z3074 u64 64),Z4619⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z5832 u124 124),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,Z2242,Z3491,(R (R Z5153 u86 86) u106 106)⟩,⟨⟨(R Z1180 u95 95),(R Z6991 u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R Z2505 u80 80),Z3784,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5552 u48 48) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1818,(R Z2880 u64 64),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5758 u106 106) u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,(R u103 Z2059 103),(R Z3234 u64 64),(R Z4674 u114 114)⟩,⟨⟨Z879,(R (R Z5858 u114 114) u126 126),Z879,Z879⟩,Z2299,Z3589,(R (R Z5179 u86 86) u114 114)⟩,⟨⟨(R u57 Z1242 57),(R Z7198 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2639,Z3841,(R Z5311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5569 u48 48) u93 93) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u68 Z1859 68),(R u57 Z2927 57),(R Z4486 u48 48)⟩,⟨⟨(R u68 Z587 68),(R Z5782 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u121 Z2123 121),Z3337,(R Z4729 u126 126)⟩,⟨⟨(R u4 Z986 4),Z6273,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2365,Z3645,(R (R Z5205 u90 90) u124 124)⟩,⟨⟨(R (R u91 Z1392 91) u95 95),(R Z7511 u64 64),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2683,Z3881,(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u103 (R u79 Z322 79) 103),(R Z5664 u106 106),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,Z1928,(R u57 Z2956 57),(R Z4574 u106 106)⟩,⟨⟨(R u78 Z685 78),(R Z5809 u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,Z2195,Z3417,(R (R Z5106 u86 86) u93 93)⟩,⟨⟨(R u117 Z1062 117),Z6798,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u79 Z2440 79),Z3733,(R Z5251 u48 48)⟩,⟨⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z7642 u64 64),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,(R u117 Z2737 117),(R (R Z4178 u86 86) u124 124),(R (R Z5398 u48 48) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15896 ok15896)
