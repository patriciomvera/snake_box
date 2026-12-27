import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s21704 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580038639674) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 1144013269854765108) (lf 7046897705) (lf 7046897705)) (node (lf 1761433) (lf 137999849865254) (lf 1761433) (lf 1761433)) (node (lf 3162383) (lf 846761396502233114) (lf 3162383) (lf 3162383))) (node (node (lf 13624369291) (lf 1035953267681312868) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 8412724206189379584058) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 5682263784414951669772) (lf 15101304993) (lf 15101304993)) (node (lf 3440973) (lf 7674674288259443916838) (lf 3440973) (lf 3440973))) (node (node (lf 2214797333) (lf 1026933971449659420) (lf 2214797333) (lf 2214797333)) (node (lf 8486430125394151096454) (lf 9298185957018279116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 8560280119092047478796) (lf 7315693645) (lf 7315693645)) (lf 9060073500)) (node (node (lf 52231030431771) (lf 442412) (lf 52231030431771) (lf 52231030431771)) (node (lf 52232104501263) (lf 1044959918052671508) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007221) (lf 8191102047635353419796) (lf 2007221) (lf 2007221)) (lf 102258474074117))) (node (node (node (lf 1335443) (lf 1008918475643289676) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 68725718491165) (lf 1130512370469748792) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326231) (lf 8117306070738196004896) (lf 3326231) (lf 3326231))) (node (node (lf 113810124955787) (lf 1144050653854679160) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661785629) (lf 8412724216084984234060) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474179749) (lf 5903651734897633214476) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 936849882932035640) (lf 3375461) (lf 3375461))) (node (node (lf 10404098780955983101962) (lf 1035951066443415580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1646789) (lf 1022418279878557708) (lf 1646789) (lf 1646789)) (node (lf 8523735087) (lf 8117288046444081840142) (lf 8523735087) (lf 8523735087)) (lf 125353386082332)) (node (node (lf 8191075032088930599054) (lf 15301640236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1712209) (lf 1022438071759241238) (lf 1712209) (lf 1712209)) (node (lf 8121032761) (lf 1044916484390240276) (lf 8121032761) (lf 8121032761)) (lf 98964972421172))) (node (node (node (lf 581639) (lf 14362001413) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 1035940071326974006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825364353055) (lf 124807723647038) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522861) (lf 8560136014899087638560) (lf 3522861) (lf 3522861))) (node (node (lf 10403094675) (lf 3624255516) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 139651802185806) (lf 69823216672815) (lf 69823216672815)) (node (lf 13282196222757367775272) (lf 8191075021639542636556) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3285391) (lf 999906875724562494) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 1134993975837900830) (lf 33537051025421) (lf 33537051025421)) (node (lf 42336231399437) (lf 1022405085873045518) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 675621312126959636) (lf 811059) (lf 811059)) (lf 1134993976576671774)) (node (node (lf 15100813471) (lf 113254932594734) (lf 15100813471) (lf 15100813471)) (node (lf 1728659) (lf 1044959918455324698) (lf 1728659) (lf 1728659)) (node (lf 139104127525053) (lf 6125057705276382412822) (lf 139104127525053) (lf 139104127525053)) (lf 1035926879402246196))) (node (node (node (lf 1253509) (lf 16644104312) (lf 1253509) (lf 1253509)) (node (lf 34638307581975) (lf 1144040757645852726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1022438074980466758) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 747687702258040868) (lf 3473723) (lf 3473723))) (node (node (lf 84022336846697872777953286) (lf 442396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953940561512800755716) (lf 9371981935014948159574) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958125) (lf 7674674273965792755724) (lf 1958125) (lf 1958125)) (lf 3506557)) (node (node (lf 1302559) (lf 9298167906335885885470) (lf 1302559) (lf 1302559)) (node (lf 114912724033677) (lf 1130531059349127182) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 720657308400746516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125351036813317)) (node (node (lf 125356406513796) (lf 15033172014) (lf 125356406513796) (lf 125356406513796)) (node (lf 52232641372183) (lf 1022408385884373028) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817057) (lf 8191345243114743496726) (lf 8523817057) (lf 8523817057)) (lf 123154362794038)))) (node (node (node (node (lf 286739) (lf 1035930177802911802) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 8264979113515059462196) (lf 3959808043) (lf 3959808043)) (node (lf 1843401) (lf 1022431475763118118) (lf 1843401) (lf 1843401)) (node (lf 3326223) (lf 990876586591371290) (lf 3326223) (lf 3326223))) (node (node (lf 42334217805837) (lf 1135032459483644004) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126003273486450858) (lf 9371972912422530613306) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 827491) (lf 6936642381429482881036) (lf 827491) (lf 827491)) (node (lf 3408207) (lf 7305757421183091310630) (lf 3408207) (lf 3408207))) (node (node (lf 10805780631) (lf 1008923970718318620) (lf 10805780631) (lf 10805780631)) (node (lf 1646665) (lf 9372081021903331885156) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 5682272792713718054926) (lf 7315497005) (lf 7315497005)) (lf 3624108037)) (node (node (lf 52231030431759) (lf 12482723884) (lf 52231030431759) (lf 52231030431759)) (node (lf 122609573945543) (lf 1130491477466808342) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800679) (lf 7305739396888977145876) (lf 8523800679) (lf 8523800679)) (lf 1105966))) (node (node (node (lf 106501) (lf 1117004866834595916) (lf 106501) (lf 106501)) (node (lf 12550840499) (lf 9298167918430513791028) (lf 12550840499) (lf 12550840499)) (node (lf 16980353229) (lf 1044959920468590648) (lf 16980353229) (lf 16980353229)) (node (lf 3211553) (lf 7674593220167616217120) (lf 3211553) (lf 3211553))) (node (node (lf 113260302033030) (lf 86865042718748) (lf 113260302033030) (lf 113260302033030)) (node (lf 12685107381) (lf 9298185946023162839116) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 693631312589963276) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359079) (lf 8117504242315940200504) (lf 3359079) (lf 3359079))) (node (node (lf 837756402512576650) (lf 1135043453861691420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1908937) (lf 1022424876948422668) (lf 1908937) (lf 1908937)) (node (lf 1958095) (lf 846754799432466446) (lf 1958095) (lf 1958095)) (lf 138546786828293)) (node (node (lf 999886538786652302) (lf 1135030259721961516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 123709085573325) (lf 1130491477735243802) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712016057) (lf 8191345242015231868948) (lf 16712016057) (lf 16712016057)) (lf 918833289090400308))) (node (node (node (lf 1630343) (lf 1135024762163740677) (lf 1630343) (lf 1630343)) (node (lf 103916265447573) (lf 1117005965339246646) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025162911) (lf 138002668585022) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473717) (lf 999887084515213344) (lf 3473717) (lf 3473717))) (node (node (lf 12013723795) (lf 98959670804508) (lf 12013723795) (lf 12013723795)) (node (lf 1548473) (lf 9372081009808703979598) (lf 1548473) (lf 1548473)) (node (lf 15638257865) (lf 6936714439023520940044) (lf 15638257865) (lf 15638257865)) (node (lf 3473779) (lf 1044956066809086014) (lf 3473779) (lf 3473779))) (node (node (lf 33537319477269) (lf 9371783745845017919518) (lf 33537319477269) (lf 33537319477269)) (node (lf 51132727140365) (lf 1130494775464869902) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007267) (lf 8559964871516177481748) (lf 2007267) (lf 2007267)) (lf 98964972404780)) (node (node (lf 2617548835) (lf 136347495350318) (lf 2617548835) (lf 2617548835)) (node (lf 14832787605) (lf 1022420480244023328) (lf 14832787605) (lf 14832787605)) (node (lf 1139548160517701820) (lf 7305658333195195957270) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1135006071204577332))) (node (node (node (lf 1138699) (lf 17046757502) (lf 1138699) (lf 1138699)) (node (lf 11511025036863824265240) (lf 112162668904506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 1022438075651555408) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 828752495550857252) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 139646432886812) (lf 87421443301523) (lf 87421443301523)) (node (lf 125907840344261) (lf 138553498501216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 8117414146134136815628) (lf 1941675) (lf 1941675)) (lf 3408255)) (node (node (lf 52229017165851) (lf 9298275992726942973982) (lf 52229017165851) (lf 52229017165851)) (node (lf 130305886822541) (lf 1022407285298987028) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565)) (lf 136348368306220)) (node (node (lf 88859811120682653817520134) (lf 1135030259721961518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14967038103) (lf 124805576114212) (lf 14967038103) (lf 14967038103)) (node (lf 3416479) (lf 720660606935629850) (lf 3416479) (lf 3416479)) (lf 136348368306230)))) (node (node (node (node (lf 1335429) (lf 1135009369000722437) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 8486421107193269551156) (lf 33538124849165) (lf 33538124849165)) (node (lf 2039961) (lf 1022439172344627238) (lf 2039961) (lf 2039961)) (node (lf 3277077) (lf 8117459189826991996954) (lf 3277077) (lf 3277077))) (node (node (lf 112159649513604) (lf 1117019160351539302) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126002723126591642) (lf 113263388508236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859779) (lf 8117234002149041668108) (lf 1859779) (lf 1859779)) (node (lf 3178833) (lf 936839987327385638) (lf 3178833) (lf 3178833))) (node (node (lf 12416393365) (lf 1144031961552699420) (lf 12416393365) (lf 12416393365)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 8117243010447808053262) (lf 16980484325) (lf 16980484325)) (lf 112159246352412)) (node (node (lf 88521357582479) (lf 1135009369000722476) (lf 88521357582479) (lf 88521357582479)) (node (lf 122609439694991) (lf 1022418280549646358) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986798647) (lf 8560117993903508357140) (lf 7986798647) (lf 7986798647)) (lf 125353251864622))) (node (node (node (lf 1155205) (lf 1144026464464650316) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 9371981916323250487348) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 1022425979681292348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7305739403486046912544) (lf 3195173) (lf 3195173))) (node (node (lf 2214731789) (lf 1144001175226662940) (lf 2214731789) (lf 2214731789)) (node (lf 138551150198964) (lf 8486466157483194499150) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 8559982881516640485388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178857) (lf 990895278289043516) (lf 3178857) (lf 3178857))) (node (node (lf 102264984453258) (lf 86865042849822) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758980291) (lf 1130524462145044492) (lf 13758980291) (lf 13758980291)) (node (lf 1941737) (lf 8117459183229922230286) (lf 1941737) (lf 1941737)) (lf 139646903238684)) (node (node (lf 53328528777233) (lf 1135033558256893996) (lf 53328528777233) (lf 53328528777233)) (node (lf 123709085556937) (lf 137999044558874) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 693636810148102166) (lf 1007675) (lf 1007675)) (lf 12080701492))) (node (node (node (lf 204817) (lf 15033491552) (lf 204817) (lf 204817)) (node (lf 9002857885867424759972) (lf 16912449590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976598687) (lf 127558583386174) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178809) (lf 8117450185926272122912) (lf 3178809) (lf 3178809))) (node (node (lf 83417800140907063963435012) (lf 12080021532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12617973920) (lf 136353804124246) (lf 12617973920) (lf 12617973920)) (node (lf 16712016073) (lf 8191093036038052151308) (lf 16712016073) (lf 16712016073)) (node (lf 3449251) (lf 8191345275000580702288) (lf 3449251) (lf 3449251))) (node (node (lf 51131384602653) (lf 9371873817837565493278) (lf 51131384602653) (lf 51131384602653)) (node (lf 100344827939107644646129676) (lf 1022424877082640398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651)) (lf 102263507337260)) (node (node (lf 1351717) (lf 1116994970222805038) (lf 1351717) (lf 1351717)) (node (lf 2007237) (lf 1022424878290599968) (lf 2007237) (lf 2007237)) (node (lf 115457101795695841518534718) (lf 6936804516513626652694) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 102263507337270))) (node (node (node (lf 9597722763) (lf 1035951068523839584) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289616048152) (lf 9298122885732774887482) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321697) (lf 1044959922884509788) (lf 6510321697) (lf 6510321697)) (node (lf 3260741) (lf 936838887815757860) (lf 3260741) (lf 3260741))) (node (node (lf 7895918115861830975622) (lf 1026922976333217820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1630279) (lf 138553766936676) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 936825693676224524) (lf 1958059) (lf 1958059)) (lf 9059926021)) (node (node (lf 34636831121423) (lf 138546786975788) (lf 34636831121423) (lf 34636831121423)) (node (lf 8707800064226900869260) (lf 1130506870495608852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712114405) (lf 738671706910261268) (lf 16712114405) (lf 16712114405)) (lf 138547525812268)) (node (node (lf 126455045701766) (lf 1135043453861691438) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609976631447) (lf 1022425978070679588) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 6125057707475405668378) (lf 3227913) (lf 3227913)) (lf 138547525812278)))) (node (node (node (node (lf 1597575) (lf 1144016568994218042) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 8486466143189543338036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1810525) (lf 124806918291512) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8560280126788628873242) (lf 3211543) (lf 3211543))) (node (node (lf 43433863667727) (lf 1144040758250029158) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723570860085) (lf 125358016593996) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 6124994649384040972300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244383) (lf 846777889176649784) (lf 3244383) (lf 3244383))) (node (node (lf 1515673) (lf 16643981340) (lf 1515673) (lf 1515673)) (node (lf 14027399367) (lf 1022405085738827788) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 8559982882616152113166) (lf 8523735143) (lf 8523735143)) (lf 1105948)) (node (node (lf 122606218076311) (lf 14362001452) (lf 122606218076311) (lf 122606218076311)) (node (lf 8781587041621250719886) (lf 137998776123414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783975) (lf 882786895388983316) (lf 17114783975) (lf 17114783975)) (lf 138547391594542))) (node (node (node (lf 1105927) (lf 1008919575289135182) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 12482723894) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825498701855) (lf 1022438074309378108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 846764695037116448) (lf 3375405) (lf 3375405))) (node (node (lf 1543675923) (lf 123151745122332) (lf 1543675923) (lf 1543675923)) (node (lf 34638576082975) (lf 123159127523406) (lf 34638576082975) (lf 34638576082975)) (node (lf 8781695141208057757862) (lf 6936696424625011425292) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 8117504244514963456060) (lf 3391851) (lf 3391851))) (node (node (lf 51129505521691) (lf 10603642910) (lf 51129505521691) (lf 51129505521691)) (node (lf 927853687049044106) (lf 1022399588314824718) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 6051207677487115059220) (lf 958563) (lf 958563)) (lf 86870478733342)) (node (node (lf 10625756950164884652048) (lf 1144052852273938476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1008921229322191048) (lf 1022438072027676698) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2072701) (lf 6789122477532624715798) (lf 2072701) (lf 2072701)) (lf 1026919677798285317))) (node (node (node (lf 79791760605869320014184452) (lf 15435874309) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424645268) (lf 1144037459110920246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008928926440472734) (lf 1022438074846249028) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309881) (lf 8191345248612301635616) (lf 3309881) (lf 3309881))) (node (node (lf 12147957909) (lf 1135006070465789980) (lf 12147957909) (lf 12147957909)) (node (lf 14161600707) (lf 9371954913417183887446) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 8117315066942334484492) (lf 892971) (lf 892971)) (lf 3391869)) (node (node (lf 51131384569869) (lf 136350046027806) (lf 51131384569869) (lf 51131384569869)) (node (lf 121509793849541) (lf 1022438071222370318) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056371) (lf 8191048004439824875540) (lf 2056371) (lf 2056371)) (lf 1105964)) (node (node (lf 98967120789636) (lf 1135020364117164078) (lf 98967120789636) (lf 98967120789636)) (node (lf 14832672917) (lf 1130524463487221792) (lf 14832672917) (lf 14832672917)) (node (lf 140204511707358) (lf 846759197478977558) (lf 140204511707358) (lf 140204511707358)) (lf 1089590))) (node (node (node (lf 10403045515) (lf 1135030260460388448) (lf 10403045515) (lf 10403045515)) (node (lf 136351858458776) (lf 126456320278586) (lf 136351858458776) (lf 136351858458776)) (node (lf 15101321425) (lf 5903597691702104670220) (lf 15101321425) (lf 15101321425)) (node (lf 3260743) (lf 6936804525309719674918) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 13690830876) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 139653412798566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 8117459182130410602508) (lf 2056363) (lf 2056363)) (lf 86870344319004)) (node (node (lf 34636696870935) (lf 12080021548) (lf 34636696870935) (lf 34636696870935)) (node (lf 1695823) (lf 1022425976996937748) (lf 1695823) (lf 1695823)) (node (lf 2072821) (lf 747678906165018644) (lf 2072821) (lf 2072821)) (lf 98964972404782)) (node (node (lf 3825541159) (lf 963869282075590708) (lf 3825541159) (lf 3825541159)) (node (lf 9076798001593970114710) (lf 1044959919126413348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 8560036932408750424090) (lf 3178765) (lf 3178765)) (lf 927843786880041018))))) (node (node (node (node (node (lf 155653) (lf 1008908580172857402) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 7527109350565335220276) (lf 1400875) (lf 1400875)) (node (lf 15101255881) (lf 1022424878693253158) (lf 15101255881) (lf 15101255881)) (node (lf 3211535) (lf 8117414153830718210074) (lf 3211535) (lf 3211535))) (node (node (lf 7453250302387237781643) (lf 1117018060839911524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178115550791936065562) (lf 9298167921729048674362) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457357) (lf 8117396146029278461990) (lf 3457357) (lf 3457357))) (node (node (lf 3825410069) (lf 1035941170838618140) (lf 3825410069) (lf 3825410069)) (node (lf 8486466154191170060422) (lf 9371972933313251541088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 5903624714399380570126) (lf 7315693613) (lf 7315693613)) (lf 98964972404764)) (node (node (lf 34636696838159) (lf 123151745204268) (lf 34636696838159) (lf 34636696838159)) (node (lf 100949364644900102929465414) (lf 1022401787874983958) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523817079) (lf 6936804515414115024916) (lf 8523817079) (lf 8523817079)) (lf 102263507337262))) (node (node (node (lf 1597587) (lf 1026932874287022156) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 15101305037) (lf 1022431476971077688) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 6789149504627947126816) (lf 3162395) (lf 3162395))) (node (node (lf 86871016292486) (lf 1144052852273938437) (lf 86871016292486) (lf 86871016292486)) (node (lf 68723570810925) (lf 8486511192379956658252) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 6125012663782550487052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424613) (lf 990893079265787960) (lf 3424613) (lf 3424613))) (node (node (lf 10404224882845061103626) (lf 1117015860944044060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15638012101) (lf 1022420478901846028) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 8191075022739054264334) (lf 7449731119) (lf 7449731119)) (lf 126452763508764)) (node (node (lf 999887088878043286) (lf 16643981356) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 53331750412365) (lf 1022439171270885398) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164280) (lf 7305793440084505690132) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 98965106638900))) (node (node (node (lf 1171591) (lf 14362402902) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593222676) (lf 1117004865827602486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12913288357932668928030) (lf 124807857881150) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440943) (lf 882793492458749984) (lf 3440943) (lf 3440943))) (node (node (lf 12013707411) (lf 376860) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 9298167932724164952142) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282196222757233557544) (lf 8560009903114404757516) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3482023) (lf 999907975236206654) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 8264979101420431556638) (lf 51129237069837) (lf 51129237069837)) (node (lf 51132458688525) (lf 1130491476929937422) (lf 51132458688525) (lf 51132458688525)) (node (lf 111830139851395718072385586) (lf 7231799298206673846292) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144001175697211422)) (node (node (lf 15100813465) (lf 442414) (lf 15100813465) (lf 15100813465)) (node (lf 1810643) (lf 1022407286104293408) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 6936714444521079078934) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1116991672560844852))) (node (node (node (lf 1646725) (lf 16912523388) (lf 1646725) (lf 1646725)) (node (lf 93696104730989123407855654) (lf 1135043453861691446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690051153) (lf 1130524466037358662) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506491) (lf 8191102056431446442020) (lf 3506491) (lf 3506491))) (node (node (lf 84023517438318590189256710) (lf 123151745204252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 112713432342723) (lf 9372081014206750490710) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941731) (lf 8117396131735627300876) (lf 1941731) (lf 1941731)) (lf 3539325)) (node (node (lf 18144022454295) (lf 9371954882630858309662) (lf 18144022454295) (lf 18144022454295)) (node (lf 121510062301325) (lf 1022399588717477908) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389599349) (lf 7305631310497920057364) (lf 8389599349) (lf 8389599349)) (lf 125353251864620)) (node (node (lf 56628540203047) (lf 16643981358) (lf 56628540203047) (lf 56628540203047)) (node (lf 14967038163) (lf 1022418281489170468) (lf 14967038163) (lf 14967038163)) (node (lf 8389599329) (lf 6125039693076896153626) (lf 8389599329) (lf 8389599329)) (lf 125353251864630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930177937129530) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 9297996781644673400884) (lf 12550758563) (lf 12550758563)) (node (lf 2040033) (lf 1130517866820010022) (lf 2040033) (lf 2040033)) (node (lf 3178773) (lf 999883785980330010) (lf 3178773) (lf 3178773))) (node (node (lf 80999653353768227677749252) (lf 1144039658134208517) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1126003273486450842) (lf 9298276008120105762874) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 843875) (lf 666609714825691148) (lf 843875) (lf 843875)) (node (lf 3440975) (lf 8117414160427787976742) (lf 3440975) (lf 3440975))) (node (node (lf 12416393367) (lf 1035945568885194780) (lf 12416393367) (lf 12416393367)) (node (lf 4899528773) (lf 9372063008604333998182) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 5903633721598635327502) (lf 1941733) (lf 1941733)) (lf 8925921308)) (node (node (lf 88521357615255) (lf 1008908577555300396) (lf 88521357615255) (lf 88521357615255)) (node (lf 114912858267791) (lf 1022407285433204758) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800663) (lf 7674674278363839266836) (lf 8523800663) (lf 8523800663)) (lf 123154228576302))) (node (node (node (lf 172037) (lf 1135019264605519877) (lf 172037) (lf 172037)) (node (lf 12148170915) (lf 9371954894725486215220) (lf 12148170915) (lf 12148170915)) (node (lf 138553499295948) (lf 138001326260284) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244321) (lf 8117315077937450762272) (lf 3244321) (lf 3244321))) (node (node (lf 1140973581) (lf 837756396002066460) (lf 1140973581) (lf 1140973581)) (node (lf 16980091067) (lf 117661569302606) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 7674539165976971395084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408231) (lf 8560280143281303289912) (lf 3408231) (lf 3408231))) (node (node (lf 86871821664394) (lf 1144050653250650140) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 1022425976460066828) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 8117414147233648443406) (lf 17114718439) (lf 17114718439)) (lf 138547391594524)) (node (node (lf 1318945) (lf 1144037459110920236) (lf 1318945) (lf 1318945)) (node (lf 14027448525) (lf 1022420479841370138) (lf 14027448525) (lf 14027448525)) (node (lf 1121531563521933496) (lf 8560280123490093989908) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 963869285229969460))) (node (node (node (lf 139271) (lf 1135024762902249558) (lf 139271) (lf 139271)) (node (lf 101716973625493) (lf 14362001462) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862863) (lf 138003473989694) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522869) (lf 1044923081460006944) (lf 3522869) (lf 3522869))) (node (node (lf 14161207443) (lf 837768490630152220) (lf 14161207443) (lf 14161207443)) (node (lf 12685090977) (lf 123159664394326) (lf 12685090977) (lf 12685090977)) (node (lf 16712016101) (lf 738667308863750156) (lf 16712016101) (lf 16712016101)) (node (lf 3539315) (lf 1044957166320730174) (lf 3539315) (lf 3539315))) (node (node (lf 51129505521685) (lf 7896134291938117009438) (lf 51129505521685) (lf 51129505521685)) (node (lf 51132458639373) (lf 1022418280012775438) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007251) (lf 5903651739295679725588) (lf 2007251) (lf 2007251)) (lf 98965106622508)) (node (node (lf 11208532131) (lf 138546787041326) (lf 11208532131) (lf 11208532131)) (node (lf 1810629) (lf 1130506871300915232) (lf 1810629) (lf 1810629)) (node (lf 9335178535360133824700) (lf 7674593214670058078230) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1144013269854748677))) (node (node (node (lf 1006739467) (lf 1026943867054456837) (lf 1006739467) (lf 1006739467)) (node (lf 11511308765289750364184) (lf 9371864826031473524794) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510338081) (lf 1022439175163199568) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 8117396144929766834212) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 963872580610506780) (lf 118208171548823) (lf 118208171548823)) (node (lf 15369576645) (lf 139653010145376) (lf 15369576645) (lf 15369576645)) (node (lf 1958115) (lf 8191201122429109239820) (lf 1958115) (lf 1958115)) (lf 3441023)) (node (node (lf 18144022421519) (lf 9372062969021915398174) (lf 18144022421519) (lf 18144022421519)) (node (lf 130306960629901) (lf 1022408384810631188) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566517) (lf 8560009907512451268628) (lf 8389566517) (lf 8389566517)) (lf 136348502523948)) (node (node (lf 88859811120685952419553286) (lf 1144037459110920238) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036119) (lf 137999715647524) (lf 14430036119) (lf 14430036119)) (node (lf 3383707) (lf 7674566195271317061658) (lf 3383707) (lf 3383707)) (lf 136348502523958)))) (node (node (node (node (lf 1138823) (lf 1135009369605242938) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 7896134304032744914996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16711950537) (lf 1044959919260631078) (lf 16711950537) (lf 16711950537)) (node (lf 3293461) (lf 8117504225823265783834) (lf 3293461) (lf 3293461))) (node (node (lf 13691363460) (lf 1135033558861054054) (lf 13691363460) (lf 13691363460)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 8191020978444014092300) (lf 1859747) (lf 1859747)) (node (lf 3211601) (lf 990883183661137958) (lf 3211601) (lf 3211601))) (node (node (lf 1253525) (lf 15033171996) (lf 1253525) (lf 1253525)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 5903651735997144842254) (lf 15906676941) (lf 15906676941)) (lf 113258757996572)) (node (node (lf 122606352326807) (lf 1144016568389681196) (lf 122606352326807) (lf 122606352326807)) (node (lf 131406606491791) (lf 1130504671606538262) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114800375) (lf 846758097967349780) (lf 17114800375) (lf 17114800375)) (lf 125353386082350))) (node (node (node (lf 1220741) (lf 963883579015348302) (lf 1220741) (lf 1220741)) (node (lf 837768498751226002) (lf 9298276004821570879540) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690001951) (lf 1130512370738184252) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 7674674284960909033504) (lf 3162407) (lf 3162407))) (node (node (lf 5435957261) (lf 98959536521244) (lf 5435957261) (lf 5435957261)) (node (lf 34638576148527) (lf 9150548944137946316878) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 6051252709085342334988) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211625) (lf 999902477678002236) (lf 3211625) (lf 3211625))) (node (node (lf 18143888236565) (lf 6862999530218191224862) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758980235) (lf 1022439170599796748) (lf 13758980235) (lf 13758980235)) (node (lf 1941713) (lf 8117504219226196017166) (lf 1941713) (lf 1941713)) (lf 139647037456412)) (node (node (lf 10625473221738958618640) (lf 1144040757645852716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027432137) (lf 1022424877887946778) (lf 14027432137) (lf 14027432137)) (node (lf 2072827) (lf 7674539171474529533974) (lf 2072827) (lf 2072827)) (lf 1008905279020367877))) (node (node (node (lf 335889) (lf 15301640197) (lf 335889) (lf 335889)) (node (lf 9002857885867424759956) (lf 17046683702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202699579551) (lf 138004279394366) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211577) (lf 7674737335355692335136) (lf 3211577) (lf 3211577))) (node (node (lf 10182728842672787832836) (lf 1008905279020367900) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4765294659) (lf 138552827412566) (lf 4765294659) (lf 4765294659)) (node (lf 1117020816129425608) (lf 6936723446222775697420) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075)) (node (node (lf 33537050976269) (lf 117658348077086) (lf 33537050976269) (lf 33537050976269)) (node (lf 100344827939109294114897932) (lf 1022425976594284558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 693635710636474388) (lf 2023635) (lf 2023635)) (lf 102263641554988)) (node (node (lf 55528894341157) (lf 1144016568389681198) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613973) (lf 1022425977802244128) (lf 1613973) (lf 1613973)) (node (lf 1148555360443678942) (lf 828744798969462806) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 102263641554998))) (node (node (node (lf 10403029131) (lf 1035951068658057312) (lf 10403029131) (lf 10403029131)) (node (lf 12416622745) (lf 9371909862027747311674) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 1044959923018727518) (lf 6510223393) (lf 6510223393)) (node (lf 3342661) (lf 999889283538468900) (lf 3342661) (lf 3342661))) (node (node (lf 963853893275631750) (lf 1116994970222805020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630687948871) (lf 139653278580836) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 990868890009976844) (lf 1859787) (lf 1859787)) (lf 9060057093)) (node (node (lf 52229017165839) (lf 139646432821292) (lf 52229017165839) (lf 52229017165839)) (node (lf 8707854109071898132620) (lf 124804502372372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 8560027921910960783380) (lf 2040053) (lf 2040053)) (lf 139646432804869)) (node (node (lf 15436406918) (lf 1144050653250650158) (lf 15436406918) (lf 15436406918)) (node (lf 135804653068487) (lf 1130517866685792292) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 8117306067439661121562) (lf 3260681) (lf 3260681)) (lf 139646903238710)))) (node (node (node (node (lf 1204363) (lf 13690830853) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856010252) (lf 125356405981236) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 68725987057741) (lf 138001057824824) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227927) (lf 6125057710773940551712) (lf 3227927) (lf 3227927))) (node (node (lf 81605370651179753903570950) (lf 1135043454465704056) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33539064438813) (lf 136353133035596) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 6936651388628737638412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277151) (lf 8117414170323392626744) (lf 3277151) (lf 3277151))) (node (node (lf 1269787) (lf 16912449564) (lf 1269787) (lf 1269787)) (node (lf 1646791) (lf 1022407284762116108) (lf 1646791) (lf 1646791)) (node (lf 7449927759) (lf 6789122473134578204686) (lf 7449927759) (lf 7449927759)) (lf 123151744991237)) (node (node (lf 122606218076303) (lf 1135024762163740716) (lf 122606218076303) (lf 122606218076303)) (node (lf 8781650092566125297806) (lf 1022424877619511318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783959) (lf 936830091722735636) (lf 17114783959) (lf 17114783959)) (lf 138547525812270))) (node (node (node (lf 122887) (lf 1135020364117164037) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 1008908577555300406) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364418639) (lf 1130524465366270012) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440941) (lf 7674692299359418548256) (lf 3440941) (lf 3440941))) (node (node (lf 1812111379) (lf 138546786959388) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705583) (lf 126457662455886) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 720652910354235404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8191345264005464424508) (lf 3457387) (lf 3457387))) (node (node (lf 15944730714125) (lf 1008893184392478750) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 1130485979371716622) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 6124994653782087483412) (lf 958515) (lf 958515)) (lf 837756401035460638)) (node (node (lf 10625756950164884619280) (lf 918833285130780718) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1728595) (lf 1130524463084568602) (lf 1728595) (lf 1728595)) (node (lf 8389501021) (lf 720658407912374294) (lf 8389501021) (lf 8389501021)) (lf 1026919680013271092))) (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (node (lf 34638441930791) (lf 1035953265466703926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1144037465621446814) (lf 1022439174357893188) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359035) (lf 8560280130087163756576) (lf 3359035) (lf 3359035))) (node (node (lf 810731505810817156) (lf 1144013269854748700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8338874188302428700867) (lf 9298185951520720978006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 8560036924712169029644) (lf 811051) (lf 811051)) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 138549069316126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713566560397) (lf 1022439170734014478) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)) (lf 123151745122309)) (node (node (lf 125355399856260) (lf 14362001454) (lf 125355399856260) (lf 125355399856260)) (node (lf 1098999269451923604) (lf 1022439171941974048) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1148555360443678942) (lf 8117414151631694954518) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1105974))) (node (node (node (lf 11476787339) (lf 1144037459580928096) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 15101321377) (lf 6789041407241773760524) (lf 15101321377) (lf 15101321377)) (node (lf 3342663) (lf 828753595062485030) (lf 3342663) (lf 3342663))) (node (node (lf 1677910037) (lf 963883575726948380) (lf 1677910037) (lf 1677910037)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 8117504218126684389388) (lf 1663147) (lf 1663147)) (lf 86870478536732)) (node (node (lf 52228882915351) (lf 1008905279020367916) (lf 52228882915351) (lf 52228882915351)) (node (lf 52232238784583) (lf 1022431474555158548) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980549813) (lf 7231871355800711905300) (lf 16980549813) (lf 16980549813)) (lf 98965106622510)) (node (node (lf 7046766631) (lf 12080037940) (lf 7046766631) (lf 7046766631)) (node (lf 1843415) (lf 1022418281623388198) (lf 1843415) (lf 1843415)) (node (lf 3195149) (lf 6936804518712649908250) (lf 3195149) (lf 3195149)) (lf 12482723845))))) (node (node (node (node (node (lf 90119) (lf 1026922978548154426) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 7896044232040197341236) (lf 3154485291) (lf 3154485291)) (node (lf 16711950551) (lf 1022425978204897318) (lf 16711950551) (lf 16711950551)) (node (lf 3244303) (lf 8191201130125690634266) (lf 3244303) (lf 3244303))) (node (node (lf 1155085) (lf 1135032458745249797) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 9371954898024021098554) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101206689) (lf 6124985642184786214924) (lf 15101206689) (lf 15101206689)) (node (lf 3490125) (lf 8560118003799113007142) (lf 3490125) (lf 3490125))) (node (node (lf 3825475609) (lf 1117005965339246620) (lf 3825475609) (lf 3825475609)) (node (lf 8486466157489772093574) (lf 9372081019704308629600) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 6789068429939049660430) (lf 8389501005) (lf 8389501005)) (lf 98959536390151)) (node (node (lf 52228882882575) (lf 138546787041324) (lf 52228882882575) (lf 52228882882575)) (node (lf 122609573945547) (lf 1130488178931875862) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121147479) (lf 828743699457835028) (lf 8121147479) (lf 8121147479)) (lf 102263641554990))) (node (node (node (lf 1597603) (lf 1035940073541779532) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 8412724202890844700724) (lf 3959857203) (lf 3959857203)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 747685503234785312) (lf 3490077) (lf 3490077))) (node (node (lf 927828394254614662) (lf 1144052852743716988) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 68723570810909) (lf 9298167931624653324364) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 6789095450437302304780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457381) (lf 999900278654746680) (lf 3457381) (lf 3457381))) (node (node (lf 102815008776339) (lf 1135030259721961500) (lf 102815008776339) (lf 102815008776339)) (node (lf 1712329) (lf 76972458229772) (lf 1712329) (lf 1712329)) (node (lf 1958119) (lf 6936804512115580141582) (lf 1958119) (lf 1958119)) (lf 126452897726492)) (node (node (lf 999887088878043278) (lf 16912449580) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 101553310987325458780586000) (lf 1044959918186889238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130793) (lf 8560172037099036901396) (lf 16712130793) (lf 16712130793)) (lf 837768495663366196))) (node (node (node (lf 1237127) (lf 1008923973335646294) (lf 1237127) (lf 1237127)) (node (lf 101716973740181) (lf 1144026463994478646) (lf 101716973740181) (lf 101716973740181)) (node (lf 105785658228184424395685918) (lf 138001997414462) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457327) (lf 936836688792502304) (lf 3457327) (lf 3457327))) (node (node (lf 14161191059) (lf 123151745138716) (lf 14161191059) (lf 14161191059)) (node (lf 69823216607263) (lf 9298276019115222040654) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257893) (lf 6125057699778824273932) (lf 15638257893) (lf 15638257893)) (node (lf 3359091) (lf 990906273405468734) (lf 3359091) (lf 3359091))) (node (node (lf 51131384569883) (lf 9150422816960100646942) (lf 51131384569883) (lf 51131384569883)) (node (lf 51132727140421) (lf 1022407284896333838) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023669) (lf 7674521155976508391444) (lf 2023669) (lf 2023669)) (lf 8925855788)) (node (node (lf 123156108132504) (lf 123151745204270) (lf 123156108132504) (lf 123156108132504)) (node (lf 1728709) (lf 1022408385615937568) (lf 1728709) (lf 1728709)) (node (lf 1139548161054703804) (lf 738672806421889046) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135006070465789957))) (node (node (node (lf 1646745) (lf 16912539772) (lf 1646745) (lf 1646745)) (node (lf 1515577) (lf 1144050653250650166) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 1022439174492110918) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875))) (node (node (lf 84023517546404981246148614) (lf 126450682740764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13758931139) (lf 126458870415456) (lf 13758931139) (lf 13758931139)) (node (lf 2056429) (lf 846753699920838668) (lf 2056429) (lf 2056429)) (lf 3359103)) (node (node (lf 18144022454287) (lf 8486529181489698734110) (lf 18144022454287) (lf 18144022454287)) (node (lf 130306155323533) (lf 1022401787740766228) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131109) (lf 7674566191972782178324) (lf 8121131109) (lf 8121131109)) (lf 126452763508780)) (node (node (lf 88858040197222780681601030) (lf 16912449582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14967038151) (lf 1022420480512458788) (lf 14967038151) (lf 14967038151)) (node (lf 3195139) (lf 6789122479731647971354) (lf 3195139) (lf 3195139)) (lf 126452763508790)))) (node (node (node (node (lf 1138821) (lf 1116994971095728186) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 9371783757939645825076) (lf 12550758539) (lf 12550758539)) (node (lf 1843353) (lf 1022438072832983078) (lf 1843353) (lf 1843353)) (node (lf 3195157) (lf 1044919782925123610) (lf 3195157) (lf 3195157))) (node (node (lf 81000833945388945089052676) (lf 1144039658604183652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1126003273486385306) (lf 9372062984415078187066) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876195) (lf 7231790286609372577804) (lf 1876195) (lf 1876195)) (node (lf 3457359) (lf 882796790993633318) (lf 3457359) (lf 3457359))) (node (node (lf 1253527) (lf 1117010363385823260) (lf 1253527) (lf 1253527)) (node (lf 5436416071) (lf 9372081023002843512934) (lf 5436416071) (lf 5436416071)) (node (lf 2072813) (lf 675618013592076302) (lf 2072813) (lf 2072813)) (lf 9060139036)) (node (node (lf 88521357615247) (lf 1026922976333217836) (lf 88521357615247) (lf 88521357615247)) (node (lf 122609573945487) (lf 1022408384944848918) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 8117396136133673811988) (lf 8523800631) (lf 8523800631)) (lf 123154362794030))) (node (node (node (lf 303109) (lf 1135019265209892940) (lf 303109) (lf 303109)) (node (lf 12148170899) (lf 9298185932829023305780) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1022424880169648188) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8560036935707285307424) (lf 3277089) (lf 3277089))) (node (node (lf 2214731791) (lf 10603446300) (lf 2214731791) (lf 2214731791)) (node (lf 139100906021045) (lf 8265105228598277226574) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 8117261023746805940236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424615) (lf 891816085010497596) (lf 3424615) (lf 3424615))) (node (node (lf 102265185853586) (lf 1144052852273938460) (lf 102265185853586) (lf 102265185853586)) (node (lf 5302231115) (lf 1022431474018287628) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 990869989521604622) (lf 17114718415) (lf 17114718415)) (lf 138547525812252)) (node (node (lf 53328528793629) (lf 1135032458745249836) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027448521) (lf 1130506870898262042) (lf 14027448521) (lf 14027448521)) (node (lf 1024123) (lf 5903651740395191353366) (lf 1024123) (lf 1024123)) (lf 12080021509))) (node (node (node (lf 204805) (lf 1144031962157006934) (lf 204805) (lf 204805)) (node (lf 103915996881045) (lf 15033172022) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025097375) (lf 124809468690494) (lf 123710025097375) (lf 123710025097375)) (node (lf 3424567) (lf 7305793446681575456800) (lf 3424567) (lf 3424567))) (node (node (lf 7748434236364146507923) (lf 918833285130780700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548449) (lf 125358687682646) (lf 1548449) (lf 1548449)) (node (lf 15638241481) (lf 7231862344203410636812) (lf 15638241481) (lf 15638241481)) (node (lf 3252619) (lf 8117504250012521594950) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477261) (lf 113260301500446) (lf 33537319477261) (lf 33537319477261)) (node (lf 100344237589254090412032012) (lf 1130504671069667342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007219) (lf 6125012668180596998164) (lf 2007219) (lf 2007219)) (lf 8925921324)) (node (node (lf 11476967587) (lf 12482723886) (lf 11476967587) (lf 11476967587)) (node (lf 2007261) (lf 124805307678752) (lf 2007261) (lf 2007261)) (node (lf 2089087) (lf 8117315072439892623382) (lf 2089087) (lf 2089087)) (lf 1144013270325116980))) (node (node (node (lf 1812045835) (lf 1026943869269082208) (lf 1812045835) (lf 1812045835)) (node (lf 94300641405253634983526424) (lf 113262180548666) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321745) (lf 1044959922079203408) (lf 6510321745) (lf 6510321745)) (node (lf 3195205) (lf 846766894060372004) (lf 3195205) (lf 3195205))) (node (node (lf 118208171532435) (lf 12482723868) (lf 118208171532435) (lf 118208171532435)) (node (lf 15369609413) (lf 126459138850916) (lf 15369609413) (lf 15369609413)) (node (lf 2056431) (lf 8560136003903971360780) (lf 2056431) (lf 2056431)) (lf 3473791)) (node (node (lf 34636831121431) (lf 9372080983420424912926) (lf 34636831121431) (lf 34636831121431)) (node (lf 8707854109071898132676) (lf 1022418280415428628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 6125057704176870785044) (lf 7852564533) (lf 7852564533)) (lf 138546786959365)) (node (node (lf 11208507526) (lf 1035953265466703918) (lf 11208507526) (lf 11208507526)) (node (lf 16577650839) (lf 1022424878559035428) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 8117288053041151606810) (lf 3178761) (lf 3178761)) (lf 138546787041285)))) (node (node (node (node (lf 1204359) (lf 1135009369739460666) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 113261777895476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16711950489) (lf 1022420481854636088) (lf 16711950489) (lf 16711950489)) (node (lf 3326229) (lf 8191291202118238208026) (lf 3326229) (lf 3326229))) (node (node (lf 1171471) (lf 1135033558995271782) (lf 1171471) (lf 1171471)) (node (lf 33539064504365) (lf 9371909871923351961676) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 8559955859918876213260) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1044926379994890278) (lf 3244369) (lf 3244369))) (node (node (lf 12416458905) (lf 15301640220) (lf 12416458905) (lf 12416458905)) (node (lf 7047094345) (lf 1022401787203895308) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 693632412101591054) (lf 16980484301) (lf 16980484301)) (lf 229381)) (node (node (lf 122606352326799) (lf 13690830892) (lf 122606352326799) (lf 122606352326799)) (node (lf 8781650092566125297862) (lf 1130506870629826582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 8117414150532183326740) (lf 16712130791) (lf 16712130791)) (lf 136348368306222))) (node (node (node (lf 1351813) (lf 13825064965) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 69825498701903) (lf 1022431477239513148) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 8117396142730743578656) (lf 3211559) (lf 3211559))) (node (node (lf 5436088337) (lf 102258474057756) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148511) (lf 9298122896727891165262) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870068535266394310) (lf 6125039685380314759180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260777) (lf 1044938474622795836) (lf 3260777) (lf 3260777))) (node (node (lf 18143888236557) (lf 9371756724247253647390) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893198019) (lf 1044959917515800588) (lf 13893198019) (lf 13893198019)) (node (lf 1908945) (lf 8191345238716696985614) (lf 1908945) (lf 1908945)) (lf 86870344450078)) (node (node (lf 87046200935750735069642768) (lf 1135043453861691436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15101206733) (lf 1022425977399590938) (lf 15101206733) (lf 15101206733)) (node (lf 2089211) (lf 8117261029244364079126) (lf 2089211) (lf 2089211)) (lf 1008905281503756340))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 9002839869819446395028) (lf 1026943867054456886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202699514015) (lf 1022425980218163268) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227961) (lf 8117504229121800667168) (lf 3227961) (lf 3227961))) (node (node (lf 10182836929063844724740) (lf 1035926877187244060) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 747674508118507532) (lf 893027) (lf 893027)) (lf 3219847)) (node (node (lf 51129237020685) (lf 8265105202209998159902) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510062301387) (lf 1130512367651176462) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 7674539170375017906196) (lf 2023603) (lf 2023603)) (lf 360453)) (node (node (lf 88253503491431971867082756) (lf 1144026463994478638) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2007189) (lf 1022431475360464928) (lf 2007189) (lf 2007189)) (node (lf 140204511772910) (lf 7674674279463350894614) (lf 140204511772910) (lf 140204511772910)) (lf 112159112134710))) (node (node (node (lf 11476770955) (lf 1135030259721961477) (lf 11476770955) (lf 11476770955)) (node (lf 16711622837) (lf 123157785346106) (lf 16711622837) (lf 16711622837)) (node (lf 15101321437) (lf 1130531064717836382) (lf 15101321437) (lf 15101321437)) (node (lf 3162439) (lf 1044925280483262500) (lf 3162439) (lf 3162439))) (node (node (lf 963857191877664902) (lf 1135009369000722460) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 999876089398935564) (lf 1859755) (lf 1859755)) (lf 98965106622469)) (node (node (lf 52231030448159) (lf 837768490630152236) (lf 52231030448159) (lf 52231030448159)) (node (lf 8707854107422429315212) (lf 137998641905684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712114357) (lf 6789149498030877360148) (lf 16712114357) (lf 16712114357)) (lf 139646903238700)) (node (node (lf 126455045701766) (lf 1144052852273938478) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609976533143) (lf 1022438072698765348) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 747682204699901978) (lf 3293449) (lf 3293449)) (lf 139647037456438)))) (node (node (node (node (lf 1335435) (lf 13691297868) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 126455917625396) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332555702301) (lf 1022424879901212728) (lf 53332555702301) (lf 53332555702301)) (node (lf 3277079) (lf 738678303980027936) (lf 3277079) (lf 3277079))) (node (node (lf 81605370723237347941498886) (lf 1135043454599921784) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 68723570860077) (lf 138552156323916) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598382910851810972958756) (lf 675616914080448524) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3318163) (lf 8191201146618365050936) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 17046683676) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638012103) (lf 1130493675819008012) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 720654009865863182) (lf 7449927727) (lf 7449927727)) (lf 123154362794012)) (node (node (lf 122606218043535) (lf 1144031961552699436) (lf 122606218043535) (lf 122606218043535)) (node (lf 8781650092566125265038) (lf 1022425977131155478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 990873288056487956) (lf 16577781975) (lf 16577781975)) (lf 139646903238702))) (node (node (node (lf 188423) (lf 1135020364855738446) (lf 188423) (lf 188423)) (node (lf 33538661720085) (lf 1116994970222805046) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641437727) (lf 1044959920737026108) (lf 52232641437727) (lf 52232641437727)) (node (lf 3457325) (lf 8117414157129253093408) (lf 3457325) (lf 3457325))) (node (node (lf 1812127763) (lf 139646432804892) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705567) (lf 136353267253326) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 8560280145480326545468) (lf 3506539) (lf 3506539))) (node (node (lf 33537051025429) (lf 1026907583170396190) (lf 33537051025429) (lf 33537051025429)) (node (lf 51132727140427) (lf 1022401787338113038) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 6789077440436839301140) (lf 974947) (lf 974947)) (lf 837756401169678366)) (node (node (lf 10625756950164750401552) (lf 963869282075574318) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1761491) (lf 1022439171539320858) (lf 1761491) (lf 1761491)) (node (lf 8389369917) (lf 7674566193072293806102) (lf 8389369917) (lf 8389369917)) (lf 1026919680147488820))) (node (node (node (lf 1253511) (lf 16643981317) (lf 1253511) (lf 1253511)) (node (lf 34638441930775) (lf 1144039658134208566) (lf 34638441930775) (lf 34638441930775)) (node (lf 1144037465621381278) (lf 1044959921273897028) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 102258474139676) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 6936804511016068513804) (lf 614443) (lf 614443)) (lf 3441021)) (node (node (lf 85837127663780156267462668) (lf 139648580960286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 121509793849485) (lf 1130525561790906382) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 6789122476433113088020) (lf 1859763) (lf 1859763)) (lf 123154228576300)) (node (node (lf 1026919682161262724) (lf 1135024762163740718) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761367) (lf 1130525562998865952) (lf 1761367) (lf 1761367)) (node (lf 8523849849) (lf 936831191234363414) (lf 8523849849) (lf 8523849849)) (lf 123151745204229))) (node (node (node (lf 13624270987) (lf 1144037459715145824) (lf 13624270987) (lf 13624270987)) (node (lf 34638710399003) (lf 138550948364346) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025113761) (lf 7674485122781442850828) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 7231952430489609371686) (lf 3375437) (lf 3375437))) (node (node (lf 2214797335) (lf 13825064988) (lf 2214797335) (lf 2214797335)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 8191291194421656813580) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 8925839388)) (node (node (lf 34636696870927) (lf 1135006070465789996) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535523106831) (lf 1022438071625023508) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007269) (lf 7674593213570546450452) (lf 2007269) (lf 2007269)) (lf 8925921326)) (node (node (lf 3825541157) (lf 1008905279020384308) (lf 3825541157) (lf 3825541157)) (node (lf 1761481) (lf 1130506871703568422) (lf 1761481) (lf 1761481)) (node (lf 3244301) (lf 828746997992718362) (lf 3244301) (lf 3244301)) (lf 12483338298))))) (node (node (node (node (node (lf 155659) (lf 1026922978682372154) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 102266661453876) (lf 3959791659) (lf 3959791659)) (node (lf 15101255833) (lf 1130512369261789222) (lf 15101255833) (lf 15101255833)) (node (lf 3260687) (lf 936833390257618970) (lf 3260687) (lf 3260687))) (node (node (lf 42333143965709) (lf 1135032459349426276) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916399583387) (lf 9298185936127558189114) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976714698912) (lf 6789068428839538032652) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359055) (lf 846767993571999782) (lf 3359055) (lf 3359055))) (node (node (lf 10268893333) (lf 14362001436) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489704943750) (lf 9371981942711529554020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 8117234003248553295886) (lf 8389500973) (lf 8389500973)) (lf 98965106622492)) (node (node (lf 52231030431767) (lf 139646432886828) (lf 52231030431767) (lf 52231030431767)) (node (lf 114912858300559) (lf 1022405086409916438) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447)) (lf 1089582))) (node (node (node (lf 7158066364012550996100) (lf 1117004866700378188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 8486511179185817124916) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218701) (lf 1022438074040942648) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178785) (lf 7231871362397781671968) (lf 3178785) (lf 3178785))) (node (node (lf 113259295359110) (lf 1144052852877934716) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570745373) (lf 9371954907919625748556) (lf 68723570745373) (lf 68723570745373)) (node (lf 8707908163813707907236) (lf 6936669403027247153164) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3539301) (lf 1044936275599540280) (lf 3539301) (lf 3539301))) (node (node (lf 102815008776331) (lf 1144037459110920220) (lf 102815008776331) (lf 102815008776331)) (node (lf 15638077641) (lf 124803965501452) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 828740400922951694) (lf 2089199) (lf 2089199)) (lf 136348502523932)) (node (node (lf 999887088878010510) (lf 17046683692) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12396576851988690042896) (lf 1022405086678351898) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114409) (lf 8117504222524730900500) (lf 16712114409) (lf 16712114409)) (lf 837768495797583924))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 103915996995733) (lf 13825065014) (lf 103915996995733) (lf 103915996995733)) (node (lf 140202833862871) (lf 124808529051710) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424565) (lf 990879885126254624) (lf 3424565) (lf 3424565))) (node (node (lf 10403111059) (lf 139646432821276) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070832541726) (lf 9372062995410194464846) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 16712016103) (lf 6789140486433576091660) (lf 16712016103) (lf 16712016103)) (node (lf 3424627) (lf 999913472794427454) (lf 3424627) (lf 3424627))) (node (node (lf 18143888187405) (lf 9297996769550045495326) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 8117243013746342936596) (lf 2056437) (lf 2056437)) (lf 9060073516)) (node (node (lf 1335331) (lf 126450682740782) (lf 1335331) (lf 1335331)) (node (lf 1728661) (lf 1022418281220735008) (lf 1728661) (lf 1728661)) (node (lf 1139548161054572732) (lf 6936723451720333836310) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1135006071070359604))) (node (node (node (lf 109961364422788) (lf 17046741118) (lf 109961364422788) (lf 109961364422788)) (node (lf 66524279136309) (lf 1144052852273938486) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338129) (lf 1044959921408114758) (lf 6510338129) (lf 6510338129)) (node (lf 3309887) (lf 6936804524210208047140) (lf 3309887) (lf 3309887))) (node (node (lf 84023517546408279848181766) (lf 138546787041308) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13758963909) (lf 136354475212896) (lf 13758963909) (lf 13758963909)) (node (lf 1941707) (lf 7674692288364302270476) (lf 1941707) (lf 1941707)) (lf 3383707)) (node (node (lf 34636831121435) (lf 9371972897029367824414) (lf 34636831121435) (lf 34636831121435)) (node (lf 121509793800333) (lf 1022405086275698708) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121131061) (lf 8117288049742616723476) (lf 8121131061) (lf 8121131061)) (lf 126452897726508)) (node (node (lf 88859811084653856798556166) (lf 17046683694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16577716439) (lf 1130506871569350692) (lf 16577716439) (lf 16577716439)) (node (lf 3326211) (lf 6936696432321592819738) (lf 3326211) (lf 3326211)) (lf 126452897726518)))) (node (node (node (node (lf 1204357) (lf 1116994971229945914) (lf 1204357) (lf 1204357)) (node (lf 102266058326154) (lf 7896125296833490157620) (lf 102266058326154) (lf 102266058326154)) (node (lf 2040009) (lf 1130524463889874982) (lf 2040009) (lf 2040009)) (node (lf 3227925) (lf 8117450182627737239578) (lf 3227925) (lf 3227925))) (node (node (lf 9463480452) (lf 1144039658738401380) (lf 9463480452) (lf 9463480452)) (node (lf 9224218816401005428890) (lf 9372080998813587701818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 7674512144379207122956) (lf 1892579) (lf 1892579)) (node (lf 3490127) (lf 891803990382592038) (lf 3490127) (lf 3490127))) (node (node (lf 10805780629) (lf 1135024762163740700) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 1941709) (lf 7305586271203111387150) (lf 1941709) (lf 1941709)) (lf 102263641554972)) (node (node (lf 122606352326811) (lf 1116994970222805036) (lf 122606352326811) (lf 122606352326811)) (node (lf 131405666967695) (lf 1130494776001740822) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 8191183112428646236180) (lf 7986798679) (lf 7986798679)) (lf 125351036829701))) (node (node (node (lf 565253) (lf 1135019265344110668) (lf 565253) (lf 565253)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001999) (lf 1130511271226540092) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326241) (lf 828750296527601696) (lf 3326241) (lf 3326241))) (node (node (lf 5435957263) (lf 1116979577059786780) (lf 5435957263) (lf 5435957263)) (node (lf 16980091061) (lf 8412679181188222074958) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 8191048000041778364428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 936852081955291196) (lf 3457383) (lf 3457383))) (node (node (lf 102265185853578) (lf 1144001175226777630) (lf 102265185853578) (lf 102265185853578)) (node (lf 13893214411) (lf 1022438071088152588) (lf 13893214411) (lf 13893214411)) (node (lf 1958097) (lf 999877188910563342) (lf 1958097) (lf 1958097)) (lf 139646432673797)) (node (node (lf 53328528777241) (lf 1144039658134208556) (lf 53328528777241) (lf 53328528777241)) (node (lf 15101206735) (lf 124804905025562) (lf 15101206735) (lf 15101206735)) (node (lf 1040507) (lf 6125012669280108625942) (lf 1040507) (lf 1040507)) (lf 12080685108))) (node (node (node (lf 335877) (lf 15033171973) (lf 335877) (lf 335877)) (node (lf 6936804533563976614036) (lf 16643981366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202833862815) (lf 138003608223806) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473719) (lf 7674728328156437577760) (lf 3473719) (lf 3473719))) (node (node (lf 1220629) (lf 927840484519739420) (lf 1220629) (lf 1220629)) (node (lf 1515681) (lf 126458199326806) (lf 1515681) (lf 1515681)) (node (lf 136904835899593) (lf 8117306059743079727116) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375481) (lf 8191345269503022563398) (lf 3375481) (lf 3375481))) (node (node (lf 51129505521677) (lf 8265069173412979130398) (lf 51129505521677) (lf 51129505521677)) (node (lf 100344827939109294114947084) (lf 1130506870092955662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 6789095454835348815892) (lf 2056439) (lf 2056439)) (lf 9060139052)) (node (node (lf 11476983971) (lf 1008908577555300398) (lf 11476983971) (lf 11476983971)) (node (lf 1810581) (lf 137999447212064) (lf 1810581) (lf 1810581)) (node (lf 8523604031) (lf 8560036930209727168534) (lf 8523604031) (lf 8523604031)) (lf 1144013270459334708))) (node (node (node (lf 1812062219) (lf 1026943869403299936) (lf 1812062219) (lf 1812062219)) (node (lf 11511308765289750265880) (lf 117660227125306) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555735073) (lf 1022439175968505948) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227973) (lf 882795691482005540) (lf 3227973) (lf 3227973))) (node (node (lf 711652314142883974) (lf 1008908577555300380) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8412634141899923931268) (lf 136354743648356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958091) (lf 882782497342472204) (lf 1958091) (lf 1958091)) (lf 3539327)) (node (node (lf 52229017165847) (lf 136347495284780) (lf 52229017165847) (lf 52229017165847)) (node (lf 8117504253868195217548) (lf 1022420479438716948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980582645) (lf 6789140490831622602772) (lf 16980582645) (lf 16980582645)) (lf 138547391594540)) (node (node (lf 126455045701766) (lf 1144039658134208558) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609976631495) (lf 1130511269615927332) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 8191075029336124031002) (lf 3211529) (lf 3211529)) (lf 138547391594550)))) (node (node (node (node (lf 1335431) (lf 1144016568860000314) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 117659824472116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1117015867253129368) (lf 1130506872911527992) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3162391) (lf 8191345245313766752282) (lf 3162391) (lf 3162391))) (node (node (lf 43433863553039) (lf 1144040758115811430) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064504349) (lf 123158993305676) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139018789) (lf 5903633720499123699724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 8117504232420335550502) (lf 3342673) (lf 3342673))) (node (node (lf 1319065) (lf 15435874332) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 720652912837263372) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999)) (lf 1089564)) (node (node (lf 87421577519247) (lf 1144026463994478636) (lf 87421577519247) (lf 87421577519247)) (node (lf 8191291231262545068174) (lf 124804636590102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130775) (lf 8191201126827155750932) (lf 16712130775) (lf 16712130775)) (lf 138546786975749))) (node (node (node (lf 1613957) (lf 13825531982) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 9372080995515052818484) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332689936415) (lf 1130517868296405052) (lf 53332689936415) (lf 53332689936415)) (node (lf 3309863) (lf 8560118000500578123808) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 117653515894812) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 9371909873022863589454) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 6789122472035066576908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 8117459208518689669180) (lf 3359083) (lf 3359083))) (node (node (lf 33537319477275) (lf 837756396002263070) (lf 33537319477275) (lf 33537319477275)) (node (lf 13893197963) (lf 1022398488803180558) (lf 13893197963) (lf 13893197963)) (node (lf 130857723298000) (lf 5903633724897170210836) (lf 130857723298000) (lf 130857723298000)) (lf 810734803271188510)) (node (node (lf 10625756950164884652056) (lf 1144050653250650156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15101206729) (lf 1022431474957811738) (lf 15101206729) (lf 15101206729)) (node (lf 2056379) (lf 6125039690877872898070) (lf 2056379) (lf 2056379)) (lf 1008905281637974068))) (node (node (node (lf 598041) (lf 15301927012) (lf 598041) (lf 598041)) (node (lf 9002857884217955877012) (lf 1135030259721961526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1144037465621446862) (lf 1022431477776384068) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277113) (lf 8560226086891635212320) (lf 3277113) (lf 3277113))) (node (node (lf 10182836931263069331460) (lf 1116991671687872540) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 13624729795) (lf 9298167937122211463254) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 7674593209172499939340) (lf 893003) (lf 893003)) (lf 3375485)) (node (node (lf 51131384569877) (lf 123155906297886) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 8117261028144852451348) (lf 2056419) (lf 2056419)) (lf 1089580)) (node (node (lf 88255274414891845003001860) (lf 13825065006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16443482309) (lf 1022438072430329888) (lf 16443482309) (lf 16443482309)) (node (lf 140204511772894) (lf 8117396137233185439766) (lf 140204511772894) (lf 140204511772894)) (lf 113258757996598))) (node (node (node (lf 13624254603) (lf 1135030260326170720) (lf 13624254603) (lf 13624254603)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 5460875833932270125068) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227975) (lf 8560280132286187012132) (lf 3227975) (lf 3227975))) (node (node (lf 963857191810515078) (lf 1144016568389681180) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217785703672605851654) (lf 138553901154406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 1044912086343729164) (lf 2056395) (lf 2056395)) (lf 138547525812229)) (node (node (lf 17044242358287) (lf 963869282075574316) (lf 17044242358287) (lf 17044242358287)) (node (lf 8707854109071898083468) (lf 1022424877485293588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 6936723450620822208532) (lf 16980549861) (lf 16980549861)) (lf 139647037456428)) (node (node (lf 2751782949) (lf 918833285130797108) (lf 2751782949) (lf 2751782949)) (node (lf 135804653068439) (lf 1022439172210409508) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 8117315074638915878938) (lf 3326217) (lf 3326217)) (lf 918836587491065914)))) (node (node (node (node (lf 1597579) (lf 1008918473160097797) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 136351522422836) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 68725987057693) (lf 1022425979412856888) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293463) (lf 7674584212968361459744) (lf 3293463) (lf 3293463))) (node (node (lf 81605370723245044522893318) (lf 1144050653720461432) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 68723570860061) (lf 139651667968076) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076771388835266596) (lf 8117243009348296425484) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 882806686598283320) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14027399365) (lf 1022408384273760268) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 7674566188674247294990) (lf 8523735119) (lf 8523735119)) (lf 125351036682245)) (node (node (lf 720663361889681550) (lf 15033172012) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8781650092016033906830) (lf 1022431474689376278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 999880487445446676) (lf 2039929) (lf 2039929)) (lf 139647037456430))) (node (node (node (lf 319495) (lf 1144027564110495822) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337380) (lf 1008918473160097846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364418591) (lf 1130531062436134972) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506477) (lf 8191201133424225517600) (lf 3506477) (lf 3506477))) (node (node (lf 10134659219) (lf 98959536537628) (lf 10134659219) (lf 10134659219)) (node (lf 34638307647519) (lf 138552290541646) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500755045) (lf 8117288045344570212364) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 8560289152679581302844) (lf 3539307) (lf 3539307))) (node (node (lf 51129237069845) (lf 1116979577059983390) (lf 51129237069845) (lf 51129237069845)) (node (lf 51132458688581) (lf 1130488178395004942) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 6936651393026784149524) (lf 811091) (lf 811091)) (lf 10604306462)) (node (node (lf 10805829785) (lf 1144013269854748718) (lf 10805829785) (lf 10805829785)) (node (lf 1728707) (lf 1130525562596212762) (lf 1728707) (lf 1728707)) (node (lf 114852565098911132447113276) (lf 8117288050842128351254) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1035926879268028468))) (node (node (node (lf 1646727) (lf 16644087928) (lf 1646727) (lf 1646727)) (node (lf 31339772698647) (lf 1117019159478976566) (lf 31339772698647) (lf 31339772698647)) (node (lf 9371954918370892693662) (lf 1022431477910601798) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440955) (lf 6936723459416915230756) (lf 3440955) (lf 3440955))) (node (node (lf 47832447049751) (lf 117653515976732) (lf 47832447049751) (lf 47832447049751)) (node (lf 11953832472922519257092) (lf 9298194958719975735382) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 828739301411323916) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473789)) (node (node (lf 85837127663781805736230924) (lf 9150593953745941037086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121510062301381) (lf 1044959917650018318) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 6936696429023057936404) (lf 1728691) (lf 1728691)) (lf 123154362794028)) (node (node (lf 1026919682161262724) (lf 1144031961552699438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 52232641470487) (lf 1044959918857977888) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523849825) (lf 990874387568115734) (lf 8523849825) (lf 8523849825)) (lf 123154228576310))) (node (node (node (lf 11476885643) (lf 1035953267547095140) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 139650460008506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305041) (lf 8117206980551277395980) (lf 15101305041) (lf 15101305041)) (node (lf 3391821) (lf 7305739406784581795878) (lf 3391821) (lf 3391821))) (node (node (lf 3825410071) (lf 1008919572671741980) (lf 3825410071) (lf 3825410071)) (node (lf 7896134315035445444742) (lf 139654889193596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 8191345237617185357836) (lf 8389501029) (lf 8389501029)) (lf 8925855772)) (node (node (lf 52228882915343) (lf 1144013269854748716) (lf 52228882915343) (lf 52228882915343)) (node (lf 52232238784527) (lf 1022439171136667668) (lf 52232238784527) (lf 52232238784527)) (node (lf 16443547829) (lf 8117315071340380995604) (lf 16443547829) (lf 16443547829)) (lf 9060139054)) (node (node (lf 7046766629) (lf 1035926877187260468) (lf 7046766629) (lf 7046766629)) (node (lf 2040023) (lf 124805710331942) (lf 2040023) (lf 2040023)) (node (lf 3260685) (lf 8117396139432208695322) (lf 3260685) (lf 3260685)) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p21704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c2d48255163a20c42ef8820963b00c401a80370b6a222459f81d317e62fbc1a38b1c967f1dd42ef875c91131f342ef87b48c0300ec3698601013517c636685f100b118be34b81b50cd218ba3fccf3300b11e4e35186d10db9153e09782770a9e30fc3fc879311112cee5a18b5d167e0fd40b18b3a968705ac0b28b8507ea2efa41fcbdd17522d0c1fa81771711185e3698616822b045403347f9969e0b2402380450fb61fe45c98b8f04b62e623fcc4f7008613b402483990b6a16dc5a4883f0ff20adc5a6825f18352d360238c0096932e540238043169a097c605837d16912d36612837d16992e5602480471842097c6034b4f89ee010c27680490732011c02284950b5230bc61b8c17169e2ff46198b9504be31161be87d6985f005c2ac85b70a8e076c1288c2e987f14d413b4c2f985e1d4c15187a6985f0a6414e874a8c1b1b543064c2b92fe0a644c94c0f8c5606f25f5c3e1070220ca5f3c7e10bbe1fd25b8c0b901c52d8655c843b15952d5656a842f15812aae2188435155517ee77b85fa950f16242c88a66945b1b4432646c78d8e150a512c6d30c0126b6569843b157d263679486608a9f1e4c2da854f114e2226208806690170acc5334415882a019a2a7c7930a9e10543af48078daa17ea3afc86500cd153e2db8ae914fa219413b87930f7a14d43af854e8f7b045c033475f856e0aec4e5454f989211cc5e74277825e1e4c2ab854f09da16dc2a385370b56263413b875f00ce3bbc0248815096e225413a82c90f921ef414a87708ebf151c2a785ab0b6e204c13a82c90f8e201c14a876e84ef151c2a785ab0b6e09dc01a82750592201c3e0875f0f4a1d440e98bea900f00d401b8c3f17ce125c617475f8b6e1d7c3e0878305821f423e0c29d05321d223afc5b50b6e1dd414e881684ef151c2a785ab131a16d42ab84ed0b6e019c7778017009212dc13a82c9100e09dc3de87c10ebe1fd440c82b30f3d1d7e2de85b70bbe173c4058c0f08fe200c14e875e901701240218889095a318c5aa847f101522260218c7516c211e4405c21d0f191f066298c01095a311213bc80b11321f043f3876703a60a6415b8e6c825f1e4c2ab854f0a8e09dc09784cb094616ac252803700ce005c403c27503b11ef661f8bfd095a30ca097c12f0f2713b426883250a6d04be4d68277025e22242da85b70f7a3cd43c9888f057630aa3dec2750f7a1a0440282990f751ef640382990f7926b613b85470a9e16ac2688f389113221c444806684ef26342658276931b153c2a381190b5509de0978f3b135a09dc20a8117022616d42ac854704a6289403085b703c228b414c82a31319289651785df144928b62ac854704a6305c5e58b71186e2f9c239823b144926b609780610ab216dc2a38a8704ee044c1298a2d135a078414a8be7182e08ec5b84f3b84ee3cea097c4110a8e153c16485ab09a204bc79ccaf10b6a3ce44474f3b8a8e153c29a85aa9e73177c79c485790ae21540334f398822102c79bc86d10de019a3c9c7930f22019a79ac807100a019a799c5f10d9a1a52447c88d111e019a097c54f0a8e132c16485aa825b04bc00d812c9e6308c41178f0c9e5f16d42cc852b0ba93bfe2d98efe9e1f3c3c2ea468f8d3e1a3a796c11900cd199633586649e57193c794c6c30d5d3c9e2278ed29e0316c415b8f009e4b16c411382b504fd3c8e77586d68d0f1b9c3434f0589163c12257c2f3095d3ba620e850901123ba2790c3ab07313c7e197836c9e3b0c8c03346238da6188a316c62d0be717cc02c46558d9a195232cc69d0cb117ae2f586389e37143c29b4f198b6e1762787c5550511109621286d985561b6235dc6bb09bd174e29385d28db316dc2e485c709d23c3a2f4c5e90db13c5e2868f158a5214da789c0c701ed176629385d8878314342e243bf877e0f0401342918b6e0a4219ac337066a009a783c50d1e0d07be247849303dd1ade2f586b709bd3c462df84df0dae1b9c35b428d8b6e0a32787c54d05113c361998331004d3c2e011812a8dd71ab43754f098922124c01346838d861a0a783c5b70af20aac2e246438c861ab636886ac9dab3b5426f4f0585e612ca201c40300cd3c0e27884ed05113c06113827e9dff10942bc85c29dfb19d435846458d86191277dc26f00b2195c2f9c6c10be5096616a830083bb00d40e581dc849f093c2a682589df3183477bc6d50c51031605881b28187031406185609deb08a414443e387c60f9c2b04ef38396076a778c58104a50b5e02482d7065e0bfa729c48d09220bba726ce4d061a0c2c7274e4d9ca60c447264eef808e019a776c0c101b50fce060811101b50fbe1f983ef0ac10c76024831d00cd023e018808e8c631b5431841f1808e072c0f841f3808e07ca33ac6d30ce90ec61d880668d8b16cc28885770b891a0613b806689bb0c9c03344d589aa16fc36b85eb0cb61b1413f84db0a85135626a84d90a8609fc36386d10cbd0d4631d86811dba13741a84eeb8dce196a774c3a3065a0d3a76ec5091db93b66244856d0a063b62773c22904ad3b9624684a28c37186c36686049dc7074410a4ee184ea094a76fc6e90cbb1b6c32e4edd8112086276dc22504fd3b660e9849e9daf180436986909dab1b6c35c4ed38b6a1762372c6e70dc9056e044815a870710bc19682f3070525be104820712dd) (q (ReplayFast.packedGroup 6 0x19a633486728cf719a434b466d8cd219ea333c69d0ccd18de34e86368bcb1b542f246338daa19b22fbc6d30c65150e364854289bf1afc26f45f58d7a137a02cc5f700b117be2fa80588bdb17bc02c45e78bda0162005c5e7001517962f2800a84ff16c413f42838b620a0a2dfc5ad0b7d17462d785d08937122424d449d8912127224fc489093d1abe24886ae95af16d45a14ac38b6a2c72325c3ab0c952ad62878c1a825f16cc09745d98b6a17621e0c5b3078109660248258931b0114789488d8b6e3bd21f9c03307e522260198eec90e301cc04741ed808e07b20fac04703e90c0e0248302860f0124183430180920c0217fc04905fd0c1602483048baf16d42eb45d58b6a17522edc5b50bb5076e01a81da8b8f16cc2e342db89220b6a06dc03301b5029e02180a68977123c25d40f1808a03c2079c04501e503de02280f681eb011407a40a9808602a2051c0430145029602180a4812300c404840938062024a077c04501dd129624684a48953123425444b9891e12e225ac48f0969076601a81d883c300d40f041df806a077a177c03705dd0a262db8288851716dc145428f8b6e0a3a253c48d094d12ae24684aa8b9716cc2e545c98b6617222e2c5b30b89170e2d985c28dc716b437142778a1609da0f7c04703dd21b601b8e52901316d42c985d48fef097474a47c1814601ec3d2c07d09f91d96181849105b215823a8c561019a020e27a84f301063c223a1ceb7095a3a2a391c50303a60852371c5af15fd1b2e2c4858b15bd1ae635c843508622ad235ccac308762b5a251c5710642128a19bccf31b3a051c72340a1866e028404146af86360c8416d465b88261052326c133028e32b2325c529065e0e6a2f5c5eb0296053c64945eb9b52051c67f458d9aca340c1be8d628a9f32ec6b081551c8d12ce6978ec706fa3b0a24cc013002a04aa165c52909a20eb429b405b90c600dc13b803300b6004401a812f059612cc2ba82750a9e093c11085550abe07b414985ab096e12f42c68b430bd61264321877d056e1e72321c2bb05661fca2f5c74d0e8a0acc3a8458d8b5a00cc01b85eb0a0e1264103827f0cb6198437386c30dae1abc321858d0f21190e32187e310fe12c624584b08c8716b401980370b1b15a42df841907b512c628e85910b19126628385ad006200dc40287830fa220242448569040a078c28e859109621aa435586e70db61a8436b86b90d9612622f5c7650e9a1d143a8848b0a3a16440f18209131912ce0978863168612cc2058888896704bc5a18863006e09dc259888d0bbe102c43644b390c604bc16584b30bd62d0c02d801103a619340f686430f061e7415b864a8c87190c25b81d3006a39840f188970bbe102c438464d825e218c16585eb0f0e218c0978b430966193437182bb0fe51b8e10281d30912141c2b585ad006200dc40b8521042a18ec32086d10cd61a8c37186bf093e1b2e2df84df08320cac19f83750fed19360e988630966192e01a82b11cd9190e15982c1102d17ae5a1864c8b1b078c25844b38f821e941518750877717ac32d42cb859615d4114854e8597016c00881ed096e00d4018803704ee2d0c61282cb07760a8c3bc87cd0f7e0b040f18e61042233521ddc033006a1d143ba87490eca0b040f18e61047a35e2165c05b002207b401a803709660b2c2c683bb0ef21eec3df8521040a0b0424481e31d1a398424b84b10c86087a1ddc05b002207b4019803507761e4443f82c103c639847438d7904760b2473d43bb8b1a141c02d801103da018400781d30c9603bc1dd82c305821cd21ddc2230ad600d47308dc504be0eec11f464b844615ac2c6805b002207b4030800f006a1c8c16083bb047e096c12e8dc10b9e177c0798e6308921e2a1ddc4890b5a00cc01b864b0cd61b8c36585bf0a8610641dd857307b51c8e01a8e610bbe1c8c0f1878b172a1bfa391c871172a1c8a165c033006200d43ce87cd111a225c0e981e31cc2397c6b68cc5057e1d0c398813b028e37c470d818b0596370412e8e5c896716b40198031006a1d143ba87490ec61d9429082c10b1a15ac27f81e31cc233546bc84b30b7e055437e4c258fc61e843f9877d0e9a13fc0e98521040a0a8c10a82a303a615a427f84890b5a18ec32086d10cd61a8c37186bf093e16fc26f85df08320cfc3ef8c1b0fa92e560e08b94969b0a9437e464d88162cfa259c22309121b7c36e86c30da21abc32684b30962098c17884bd092e08ec5a644b7891e12da610ce671b86097c72f46498c9218f6361863c983700c401b83b506ed305e09d8ba69817082476d4c079bc632d409d8d5a896f131c2ca84b6980315cc2d54b95806600c401a8b948d1b1b0c3464bfd9b32390c0a38cee97e72fbc65c813b1bcd2fbe0998147194d153e01980350a9d2dce5b98b27028e2f32119c2330ac12e662d88209056609fa5cacd711c3a051c6654b93847e1a9635286c30c912e3e35186d10c752636258898d04fd2e2632286608d8f1b441dd86c6970b366411d8e9e96bb07dc6094b4f8a520ebc29b4b4d806600dc6bd8da3095a36925a4c035006e397474284971cf912de29284b68ba7114c2e94b438b262c7629385d484ef12342b884cb094504be13b8535025d153e13a82548a8f1b0c352412f8a9e00cc0188035006e09dc09785b50ab213dc2a3837110c6) (ReplayFast.packedGroup 6 0xf8417a4615817203ec30a80d49f53003c00a80669f4f003400980669f4b0c341bd83a4931b06644c6408b900e022a7d1c3250771016602082d300b11886080862080eb01d403b84fc931b0fa44c64fa186fa026a7c6c02b1f190bde16984ad05ed0ef61de83f8871f00c40334387870e0e3c27e4f838a162d3a26cc0bb0476034210dc1f91f05084e10984d9043511de23b81c49f3f04341f480f09f3b17bc7cdc65904d13e661dc850f06e93e5e03d80a69f2b052c77cc1b51df2034a7c9c1f5003a029a354c6a9190204dc6444f899f12053409b8b149f2301e47844f599efe3d6260acbe517c6305411e8b6c9f1f02b45ab4f8581f602e40704f8384b609a25fccf8318ba0c446364b5d9f0a2d745fc41d5847a07527c6c5f30c22034a7c5c07101453e265d5813516452f965f28b6f046e2da25f2c23904762f927c3c36301213e160ff81fb17c13e0e18a831318ad3e067c08149026e2d927c0cb6f02662eaa491c0b1016a2cb248fc91f1245022e306808a9ef33de4591814716dd3de60a48f789eff004c0484f7d84963db27bdc071014d3de60a68b108e070c6c3814f7797a204cc5d94f7598de04e45de4921820e02fc06d491f891a123c49084bf123d3dce24b8bd09ee303f407146718ce218727b7c041007a2e727b6c48d0926077a7b5cf6b17a121b628a886c9ed711cc62b4703891e12441f283028e031c0c38380668dff1bfc380806686bf0d7c18f82ee9ed3097c5c34f5b80663d6a7b3cbf9170208ec6144f659eca2cbc0a38b7c9ecb052c0a78b109ec72f8c24b8c1c9ec33d845eb8b2f028e04d45be8f5117713d867b08b190272052c58a8f5116213d860a7814302aa2e9c7a88b669ebf10ec4a74aad88822ab2781c10103f63c0a7aecbc7178608ec5b34f5b81823d660398f089eaf15242e14cd394de10c453a41cb8396076228ac5790a29326e669826119353d56117820b05113d4e0f684ba9ea3044c44442e38a1e0ecc17183709e9f14cc29784fc8353011402181a89e9b149426385369e97166c5614de38a1a0ab46f14e1b877a386a7a4c4d100cd3d1e28783b50a6d12be24584ae9e8b15bc1e04c0f8be2303a7a1c5730a29037e06f8dd89e83143477f42158c7a085279fc4c50a4a14da2e3c2af0b8d3cf6103827e85db0bb413b4f3b839607b278fc3a91e3d3ce62aa82509e6b0ef420b4f3385da0f6a2d3c05b00cd16962d385a50ac13cae07980cb01921582792c071011d0dde27084ef06e10dbe1bb84e706dd0dae1b5835d09f918be05a862f07493c76117820b051d3c4e32c86128d2b02d43158695036a0e940b0837901493c460b080a29e0702c4014803d017217b43068f029e1f13a427d83729e07051c0694621817604cc069457f8afe12aa1cec66d0c410e5e1cb839c9df7138427783729def045c20b460180de18021b2c30f0be10d5e1ab836509f90f460fe802d007a03fc2f943c5878a0f442b0469b8172034a045c0d1000e022a303c6070d353bd61c483f505fd3bb603980909dc301fc09541e984be07240f4460380d6026c04688070c05029603880a49db700dc78e4ec380de026a360c3170d8107560e481d49d6f00dc01883709d3f02240af40f5821203d274ac07302553a3629085d09d0b05dc68e4e7d8bd232d273dc23b196d398e145828d0aaa13c42ea45ff8bfe184272ec0c701e1394e0e882dd0955386e2c085609be3074c2b6849a9bc715ec2e24c378af21712619c2ab186630dc2e24dc38af60abc2e24335866a13f26e0c5d71da615547814cb58ad6141c65a4da580e2009a6d1c2a905a135ee1548d6384ea0b425a1c56b1685356e08380ee998b3cac1314cb5854616fa63ac2290515318e106828c98a7081c14e8f24989303dc4c680c9051518b631681b28aeb15d47704c3f821a03d261bc4e109d21ad2619c5450a9a3c0c2ea4c2f8452094a612c10901dd306e11485608ff31fe41d34c0b841608341df4bef80ea023a5cac2a911192dc62c985d696870a942df405985be19a402c46cf8a2215dc2e1469d8d7a0e62267c69d0d9d128e26784a285d3144c1748ee495bf144456f4b3b80f2028a58ec59b0bad1b4619686d08187030c06d4adf8aee3b9241fc07901491f062c985da82b706b40ad46e78a2615f41768ee487070e8c1c146db8a5a3b4a36ac5790b8d1b4e1f284168a2b145421485c28da316b4104829f1e211b362b785aa8d9313fc2df46c38a5a176a1cbc4ef072d1b0616a83028d7f041477d44d58b5a135235ec0430f811aee59d883e882b0edc20a44a3891a128a257c58f095d1ad62da8f0e8707146c1c1464d82961932354c14917dd1a8e2d88c0a8d3f00f45b845d38b6a174a140c5b10501034601580d083af00b40eb41d5805a075216fc02f05bd022e014808a811b00a404640e5807a0392071c03d01c5039e01e80e681c300f407040d58056035204ec03b0139026e01d809a813f00ec04f41e7807e079a0f4c03f03d1079601f81e481af00ac06b42e1805e0b820f5c03f03d5034e01580d285ef010417b42f980820be217ac04105e919fe36d867e8d3b1b9c35446718d8219c22ffc6c10bfd19e636086b48c0f1b0430346778d8219e2337c6cd0cdd183e366860e8cd71b3433b46418cd61902342c69f0d09189634f86248d2f1b0c35d46478da2191a339c6d10d45))) (q (ReplayFast.packedGroup 6 0x1cc013506b834601e40d350698b0200d4019825498a70cbc6294f1b8a4e3c6a7a9c5251ea5419e0e6820ea0cb0aa409643b9877214da21bc4371581418e523826314d9418653e826314a1417e29483949e8f14947a3505d85720a024e8c9c9056e2742368c4210da1416e154828aa0b303fc7ce5057858628f2828c57120a1415637284b8a0a7088c3238240a0a3164c251504f872a413618d83028947142c26584a320973cb42d54efb8a4e3c9a17dc2fb072d0dde77d83cb06ed412600e80210261073e0e781eca08314342b7c56f0b8540fe190803700863cb280ec10f1111404665b81551ab90d46044850906a12e4e1508b9299b712fc0f18cda894b142c26284a4a00f02e47c64fdd828e401a7dec06f1f79110e0bf84428973162c25c4fdb8a1e40726f8c5031be1370e2868dc29fa30c740338043072d2e4e2818df103a62e4a2f5c5eb1cb235a40aa8cc08373089c0dc8b989f9b3cfc57c4f838a1e3f3429b4c5387560e522e3c50718a515ee2bd85c68a23144434c44a7898a129a78fc3bb1db93ade15989be9733089c5cc4b1d888e2c7213fc20904fd394e2948398866b14a419a4b4f8a0a40422b2c565044e099c0e98f3d052a410432f49d99ca63b723afc75f02b2054465d475f9c8e053467946ef86420f6a25ac50f076a0ca41908fd11e8d098e37785dd0bc22ba437785dd1236098c14d86ef0bba2692131c6ef0bba246c3af82631f060ed428784b50a520cbc5a78eb708463c7c55682e700920c7481f81c305a112d62ee86ef13b20adc2c384b49f07177437789a5040e1bbc2ee89d90cc218f410b8a9c933f070c033475f8bba1bbc51089a50ace1bbc2ee82b70b0e089c7ed8f8309691bbe13186658af20f02131c5e104c63f742ee8263081a1024431875e896b0fec33286ef0bba26b425a4263852617847a08515133e17844898263152d40ee294903a9f07197c32386611e520ebc51089a504ce08fc0e98af11f063cfc25e8af7096227924eccfdb134912e628f843b0ba112d62e885210a3e2762203c5250971100e203840285fb13242ce852505fa12d2823c3b5090d411608380f29da73b4c376426384c6081c821c6610c7a085a791cf2304fd314e14e8c531e473c8c2df487990fa177443c50418c8e08fa624c199189140fe1398066a07b0114021819e84c70a6c7ed41b983c6197c5168262836f06dc02881b8a0770eac78d5037a06e2a0a81cc58703c612c42d08262a06f177454250098b62081c769c32d201114b629684551da540d628185f4a06701fc0985031971e1c8a352c6a5048140be03f8128a05b3bac350502b8a163b92814c59b0ac1409e28685c2a03300d401982569ebf083c27e443f887e2b2a556c3ab203240824aac955087e3d7a4aacaad12a940964ab8aeb08822ae2811c1a7034601e4053454b8a960fe2810c50f0756403216cc2d905fd407e6968ddf02d6391a80ec3ab20370cbc1b84ee382a6328234cc037006a12aa252cee30949111634c8444a0333c941cc44db89b6150413f5017823a247280ac13b197d404e2ca84b4a0230cb434b46d18a0a148c36844bb808e012425d423380460094119500f8916146c34b46958be21a521b4c32f06d140361978372842f02242848216a017365467481471c7940262848696a00f054c0aa8e3c86d30ea41cd435b86b60da427e50059bfe38d409a8ce2a00701d4048500189c23f46277836c851f3f441474f0b803e3c2a2a7c075011d0cde19b854f0296053c6454fff9b1a37fc09d8ce29ffb020403983729ff7011402181a68c9f076425546458412089c0f18263043e19143274f398a8a3ce27fcc50d158615142e245018a0212240e9820505421adc31c8edc998b078c6628ff7897e12c27fac01d004204aa7f9c2951fe5332604482a119910ede1db80669e7b089414a8f3c893715b4330865f0a8e191c24d85a1047d3fce112820704fe198431e87228b4f13442d34f9b83fa3e6a77cc1011df13e5607e8f9480b30c2c02c415b883a056a3b2c0490ec93ef60578fbc888701bc221496188ca25827edc2271fb53f8e0818fe29faf01147eb44d9820613627dfc0af1f7d3e860578fa085ef0c4c17b4ff1831e11da0eac1f703a93d660188f588c0702ac3014fed821a3fb27f7c4851f450b8e19882e2895f146c2574f3f8a163cfa77ac3191de91a7e07d869e8ba7166c2e9412f89ca04ba12cc31704b13bce01a8ef29fb7081c15b827e845b08b47ed4fed87da03ca7f5c57109491e960538f970f493fa6211845c9fcf0e347f2c19b107d3b5e76b83a49fc708ec06b45fb8bf606f27f0c3631dd93f7e5758fdd8bba2ba203fc08100fe13f27edc22b004d3f66294832f0a1e13f27ebc10900cd306e2db8c1a9fab0c64180443d92ba2b5421e8ac09fa7289430b809b000e03827e8c4e90b953f3e14e88ee9f9b143c29a8edb06d93eae18882d306f63eaa34dc0fb0d353f2e28584a49f933ec40704fc780d602ac0464fc58c2203527e1c32500cd3f0618d80669f7f01bc7d04fbd82fa3e827ddc19303893ee611d82709f6f0e7417c4fb5845a3bc2303c01b011d110e057837f08c6026c303844280db01b40464961820205bc7ca495f92c625842ee895e9f6703fc10080e104de3ec632c861e9cbb062c72e4faf82323bba7cac0b91f293eb603880909f57) (q (ReplayFast.packedGroup 6 0x123c24885cf18b60b3c1648bd1185a0a240808149188a06f429a8ef503d631720decc57016a06f20f5cc55095a07ac15b8a78988f065c59d4c45891a124c0fb8eb6972f0f74247849107c2413462a4b0b807e07ec2f64a5d859e2f420dec1ab1ed606f20f2cb7703de300c2ae848f0a9209940f2872303c62fb412a823b11a928065cb8a0104ca15442a48b0b022e16ac52e8c5d09d6138c24787e914be12b462a90790a6d2c2e585806500c201743de4b0b89d613cc19485f70a6a010c0248c5716a20e646228c548bef138c2a490350b4e0b342e241e596162e5c6238a0103f21234249826f0ca217dc0f281c91d6f076c5f64c47940200cc13284e30a92041407f8bd1173601141e78c590b860b3461685bd0f3e298a61ec0b3015e2ca47928b5096171c8c5cb8b0a983328041384be3897e31725f0d08518a92e5e12d8c4096172ddc08181f917da072411d81e50bee19441344a89859a30b2500ca0114c3167c8454a5d891e017c02487e7206a31542568c5c9403168462e49ef8bb626fe2e7821e930f123c249821d12e707d4601489982d62cf23facf05047f058c0b28b38843f124c500848d03be294c10f848f03ea08fc5f089bf04f60acc4b98eb6847f124c500848d03be294c10f823f04b62f8c4c3848f11321fd4529821f09ea157483e81e30522225c84b49bf891e124c0fa8a01091a077c3fa8a53043e08fc27a855d17f62f8412e8b8d008a26fc1488921212e2dac11d87cc937f3adc4df81d3132526fe54482b313dd261e4b989be8feb087c5298987057e28044df821f14a6261c15f8493140212340ef823f12e61fd24c3c4931402123410f81df14a608fc49a8967130e24ba500c723091e124c0fa823f14ba2fec44c855d20d2152412a821f14a609845c880bf020e28040794a5d8a9208fc2ae8255091e124c0fa8a53043e097412d8b8d008a02fc08380f3047e15748348a0187fa019a4c3c1d30feb2f8c12d81ef17c11e7e2a885490b56044c7a4421f843e08fc3cf8b9714c91e7e10f879f059a2f343f987f5047e15442a485ab0a6a311c32d847314b11e7e3f987f5047e15442ae848d092615243cf85ab09a2019c0ed811304a23054500479f8a92138c2e28a67091e29842468a5d047e15742498a65097e2c2c4c381db05460944500421f847e087c3cf89f3172f30642d08c3c8f3f07bc10f823f0aa215243cf879d18322ffc2d5825f09a2019c0868b96896312c45e34f05970e05dc5a04b098066124c24880790182009a583d01712b928c61138a2f840e3c8a4b9c9ef03a625ca4e9c9d3054a0a5c54749d3925a0a6447b49af971a2e942568b9c89633da45e2421f843e28bc0f184b0843f087c247849303ea274c5ff44b1891e123458384f509262e5451889b303be3c1210fc9af044e087c149827f0cc23ca4258848f15f1087e2a484e30b8a08fc4d7820904f6123c24981f50aba1234391825120fe14740f1821f16122f8283fc48d091e2c1c4d987cf146130f68458c509617422c61e4a2f891e124c0fa8bfe935f123c24981f517fe15442a4823f097a16ac27184eb135e1c8c29b855d091a123c44c81e316162c1c44b8565064a28bc03380d904a941f615989d394f2078c4e9423f8592425411f8c3d059e2f7c83e855d09ea0a242a484e30b8a40b445e423fa0fe08fa848c5910a3a0acc322423f823209e42ae82c909ea0a242a484e30b8a425413284eb091a14dc02d832500ce223c4538777212208fa83fc2c902324254275855d091a138c247854904ea406429b832500ce41fc4474b0b961629940f189f2a13f427c62f509da13a2f4a850c37904b10d7e246849106bd427e63684ad181142765e284ad17bd426e1808c5497e3315424b8bf091331fd444c81e30f3d42667b98bdea12f04940938f089d6f3adc50650958b52422a816d02d151e0a9c47b502d853a0a6c49648198c8208623e7cdf1205a3cf211fc7cf047e2062849cfa7011d305e60b9081828e04d45b249af891a123c84089ae9857138c275853686932ca41a48c56961330ac5848a36985730ac848c2a3053a2832847c48d091e0c8c269508d97062cf40b58ba6982f305c5b3508b865240d260fcbfb095a307a844c36105dd421e630846f18bd4216247849107d60c0a841cbe1092e300a840c9b7097e26ca83fc899097e22827b9cf7317852c2658481d3137141f60a4815117020f3c638507b87a60db2391c48d0926076a11fc2250ada081c0e987230c9208fa5facbf5092e31627c8c0c71f2121ee44f88a50bc621ea193c327206928be51a8a2f097e28c283cc31900cd3b4639582a10f8d3b3e15182a70e0134d67688d3506fa3b3a790c5290092010c1978f20a0ef0ffc22b452b8a56166425d50758a52139c1c28536a0e70c6c1928394a027131c809505d808a01241fc505b86920dfc3014fc188a2068a6adc0bf1ab534be0248fc0971308a482d458f8a3a087a2c4c2051db915060a38ce48a7f0594697453d8d0a2e2229cc3190605146e2c7851a89af16242e841b98b2206e226ac53f0a7214f42a084d486a7082482e434d86a6135c1a65035891e123426945478a8e37c25c4c4890b62081c81a421f85662e640f18b89043d08be117820b052141c62a683c09e0b074c5f4451b8a363c12252c57d09491ad629386b4a0df10842828b42a0db) (ReplayFast.packedGroup 6 0x6f45db836718d205141668c3489b3123c1bc825906fa2ed4049836718c204fc1e98b78837b1234248831f211106de1a484d9036e21c40de4a9198de31841f08ba095130aec10f41bd8012154427584f3091a138c24888f906420bbc1b98485022e06f42ed8a010756298610f85510ab6123c12c83f914bb2aac5b04a0196fe31bc0aa8b32930f01cc4b9cc6b06fa319247cc3cb001117c60848e5c836f13641a48095001213ac2798bdb16ce0d841cd8bd506fe0f2c247825917a62d9c1b08bd517b62f5c0aa8463163206dc3b28b8707c20fec20585f08ecb01143b241b78aa2156c0db883907f21d96063893686c31234248831f06be0bbc5eb836111f113661a48009091a124426c831f06be0bbc1b0876516ce2f5c47cc15516311d9623c818f0c251c160c7861988f6184e08b81c48c2340d43de805d0816071226cc00909e61234271849106420f2c26c45f1891e2ac42468aaf156612fc8478bde89b30bbc43883728887043c0c781c486930f4c00441bd831607120dbc42d0aa213ac5b080858bb6087a039c37f0702317a004c4eb09e6138c0048b77010a184462c85f116a206dc5d980c10886316c0398bd1090a315c1b6839b06fe3d641a48a9080e713ac221808509b206dc5d9861118b206f42798c5b0be22d441fd807318aa0e7c1c088fc89b306dc5d9861118b206f42f88b510886316c0b9800916ee030427984e318ae0db482d84d8888700245bb81b7176603042f88b510c22316404284f309c611ec23c898d17a20db45cd81bd02d63d6430941b78be22d443088c59010a1184221847b08f21c0c5e88c5718aa04e40b281b71f7d110e30885f116a231640428461091e124462d844317a204e430c83250e0a0de41c0909a8e0b02b40bf8ec3036f28940db46198c22110c24380848887184462c8c5b09e617c45a8808509d6138c2a4848518ae0e6c2e1840b06fe110c55e85dd157d184e59485f116a2184462c808508f21c0c62b834918aa0df430145f18c26184427184f30be20db4021800916ee2c245d98c5902861c12309c61118b2138c27985f106da3eb41a488f88be302142a884eb08f217c20dbc627036d184600483cf16ed17c662d85db043e173c6204539808636920dec14f037913667ac8b288607178410f430182260c9420b41dd821e0712072c5e10bba2492042c00916ee02141e78c58819f0d8c049408581ca02144288913083200245bb84f309c62ba42108a97019e0dd2042c41909e6138c07281dd010a0dd40f2826d9236106c47c41e5883a107c54e41dd80122ddc0728b2903ba107c43280cf9eb62ecc09c8145019d0776594800916ee13d42ae87191eb62ecc2388bd118820a44476827d151106ce2718f5681cb138c20c8f568117010c5844073891e124429c4009811600240398b29028e054c067ca8917a101ce0398c1d091e124c0678a0112e5033e045800910e23dda045c073183a07f41804009811601cc60e810300122e6c05c81b301a2186405c803d18ae01cc60e81030056123c248860b0c22185c2f98309061a315418183dd01ca097c2f840098116315c0398c1d0206033c015855d091e152430981dd0cae18443b284d916a200ec2f686310e462fb412a823b01a200240eb88d503ca09b45308be2926f124c248803120d913660ee861100e630743918bed09b2311c5d94765815e02cc05a8b5116522f4403881910145077604586190056022c62b861300e6307408181dd0be51c167d68b2883bb00fc6018073183a12343b281dd17da08ec3824765819e1574247854903e20952309c309061a2f82045c07301162ecc05d8c1d020606cc06886130cb224dc60c41b380e606cc60e408b80e6307404581b384760c02045c073019e15742a481b316521c8c5f68255011630b410888b28117022c1668bd08c53063459d41b3819e156c2a487648117022c05881bc811701cc60e81030c5206cc0458c40926f080449b47659fc20f6a314c073183a0754180c72317d90756314860d1fc5022e0ba817118b63f9c5a84073811629741808073028e052c5948fe118b1022e180808b037b21c4594408b930e07540de872317da0b3c5e88101011608443b2498781622972180c2cf060124de29a8c5c8be307bc6014301976602ec0de860d17a23ddc08080d103ab08d47b68bed047a1d92039ca5d03aa2d440398b2900d606f40f78c030c3200fc1808c57100e00ac0808723028e2fb47e381f70be218ac302893702e2310249bc09b074606d2039c2c9092612340ed8bed037a1834616823d011e01cc5d980bb027a03440808a5c83ab3c940f78c03037a18c43918bed165207543b2c2c91859075610881d48c3330f462b4301861224da0dec1ef180606f45cd80fb188a00ac01f8619060217b44c3876518ad261e05a8a5c8ecb0c9460181bd1736311430c83010d6615442ae8557091e152408c832718ba261c1ee8b970eca316c62a8479095a105c2cf84c0930f02e407d80e504c23102180cb9b091e12441848937064e31741878c5506020c0c1c4838b07ba316c5a881850d3d0c9e2d48326926f12342478936837b06f4620493797f216a426941bd89ea15740de898716a23adc10f82c1058a0aec16482890b9e24dc0ce8c5a9d6f15440f5c4eb0ba906f62a884eb037a175410f41bd980618d431484f50aba)))) (q (q (ReplayFast.packedGroup 6 0x2401b83210bf102ee05d81651df108fe035810100120c845a58b3d16ae2d1459c81fd210a2d4c020830d0b95037603580dd047d0bbe0358101008a012430882ef047f02e477c823f11310bbe00485c3067601ac5ce8b3917060c34177461180d60c8c00483cb18d22d5c5cf816b1f29183e1e5847118d1181602285f9821a019a231c00907960f4c0358f6510e200241e583d308c601aa04ac48d09260252036c13500d9172e09980bb1f19169e58d8f7d16410bbe0b282ee88c7118c5dc813316f9118e09c814b16c90ea61d48139026e30e21d4cbb902a22eaa1cac1651f7d0d86020803f18090d7e0f78b5c864702d47c742ef86fa18ba129c02b005a2da2041cba5061e2e72039c55b0aba21c4066406b80d600240398b410e46020c29a8bdf0aa215742a483d316ce0d8481f8bc70b563d7412a85a111ad020e615804309c60c8c81a886d0822169a039c009010601ca050c5d508b5020e01b855109d613d41e983cb04a606f424282ef0c26010c0ca8191031a020c2ed83a901423c22129c32109d6138c1af825306050d7e2718321022e13ac0e2840b060740d429b4253891e0ffc360840b064221b41e583d30b8600dc27584f309c6094c1b9830316ae2cdc5ac8b53073204fc47c8b3d06f61c145ad43038926124402180710605094e1e5848f07fe1b0419083d3006e06f412982ef00860c84436811709c6169a177cb3716b2055458742538aa215242d582ef0d0101ce004803707a60c841e5825300e50c9e1c5825880e701cc6154303804e020e2ad855d032206340664073864213ac279848f010640d403983ff0d820e641ca81950c31020e190886d0b86045c04183b5064e0d7c2a8830286bf138c1d585a7008a010c0238b3916962d1c12f87d686070eac56188ff0606241218bc5e11211020e0418037063e0d7c1e9825285df123c021804716a62d7c5a384ad10b5094e08b8485059e019c1668eb704a503b6021806681070de46158073864240d42058117006e154427582ef1e92176c022804314c22d6a035c00901da01ac0418009062e123c1bc825900e60bbc4b9444398da0df463342ef88f60f2c279848d09220c841778705022e154427584f50aba2b0c5948291043e0ffc7c183498e1e1c9c131870c862f00241a4831684a7094c10f431786be0c7c18b84850aa22b0c10f82cf059a094e2ae848d09c6124c2a485cb04a6077c60a87c90bbe1eda1c7cc150e0d0c5e08b803700cd06de1bc8435204904561bc843516c1027623e8442812b076c5ae4083891e0de412c848d09222f4c1be838117aa2f6c18f81bd05de2c6419d8fc70bfa183c1e9855109d62d9c34d8479170e0fa4584406b81da0024035808317a602742478259012a13ac2798462813b12342488bd3062e0bbc19d848f04b206f41c48b1917b6180c0c48bcc81070024246849101060c7c0de82ef06760454595860302c2027208ac48d09220c7c17780d3891e027e1d582588107002401b8c2b0646020c02487bc810713cc2758095073200246158323006e1c4c3de406b81da002427584e3036e01ac1c78537091a124418f82ef0676020c30181610c21026e07d9006810706f418f8095006e034c58a806f0c36027c028809b0c0a183c2fc8b13008a020c08a80bf1642040c588409f837a027c0f78b1f043a2c9a069c1bd05e2154427584f30ab618440c5818f16260fe41cf8b3307c223ea04fc1bd012a00dc58a861b00de027c302860f0bf22c4c0228083016e02fc0698b108c3705f45934611890a184a1c7c48d09220c8c177833b05e218442fe8fc70a6a0c8c04a84eb09e60e3a308c48d09220c8c177833b05e2025427584f30c220584301861b071f0e6459681170e260e3a30dc60f0aa213ac0de85f91626064c2ed8b27137e2cca2fcc69b07a62c4204ec3b50c2501ae246849117aa0c7c0de82ef16320cec03580ab011a17e4512809d03de2f1410e8bcc888f111c22981c48c030a742df41b781da06da2e1c48d09220c8417741b789e60bc4275809507420e6447e40ed801206dc0768ba707962f5c09f83d316cd0d9e057809509d613cc24782590d820de41cd83a507ea1a443fa860081db06dc1b380ec89b3136409e813b16451366588814116dd03b600483cb01da0c8c18f8c2a81db045c07684f3006e154427a855d091a138c24882ef06e60f4c2428ac3043e3f5c03383a908ae0ffc14887ff0fb6098c43043a994c22802076c48d092213cc275809501da0e6418f902105dd03b627980370aa2156c2ae8557091a138c24784910a92012418b86c101060bbc1b983a9022e071407683d30ea10d9e04a800909d613cc24781bd06ce0964231c70307350d9e0db846300120d9c27981bd09d602541cc84d9091a138c248854907a60c8423d811705de3eec0e28aab02c202bc59483dd0c36170c47cc8f91571186e5dc8b7d17423b0c30d869e965315442758b098baa115a47cc41f157d184601b83230c21118e00483d300122c240de84d9091a124447c832105de0cec5948bb5176e2ee40578463061a0e943488a2516a23e840c48bae96a301a40474b2982fe2ca46308c69015e3efc304867b08ce3e92594c17f027e2dec5bc80af08c60c3476b8fbe96132ef41e98b7f027e31bc1b3c367012513660de84d9176e0b3461a813d028a2dec1ec8c689557) (q (ReplayFast.packedGroup 6 0x2c640ca8eb708b5014600282d316260b7427984e300a20dc459680af161e022c58a80bd011a2ccc1bd817b000d02360578b0f03de2c7c0048b19162600140ca808d165e0d1423d82cf164211b412f8a3e811b043c23b405180122c6400282d31626014402a808d161e14d459a809b1666027458a80bd0c36038c30e867705f212b40f78b1e813714d459a8b0f00660bc4002855109d613cc2ad848d091e10b41c083f9073e2abc4198ab1092e12fc2d38ab304ca1e7a046c0091632001416982f116261544275855b01162c5405e808d000e0de404d8b3307f2027c2418085822a021204fc00505ba13cc27183751fdd026e087819508fa0712046c08b162a05e4593400980aa001405880ad0012248c587853503de2cd458f808316560b4c256808d1626027c58a80bd02c6026c05d82f9073a3dc205dc0831656001416e84f307c22ccc1c68479064a0f3c7cc409b801202c40468b13124602b458781ef163e14d459a8083165612b404d80430aba123c2a48b11064a3cb43918b2104aa2c6c11d825f13fd027e002808316560b4c0458fe716222ccc0b783e11f6e1a7a046c0b10012248c29a8b35015a2c3c0f78b1f01062cac256809b00863e44046409b800a1234247803510fe125c58d408d801202c40568b0f03de2c7c4918535166a020c59584ad000a1c8c58d8497162a154427584f50aba12342478b270522059c53c8965033a176c54489ec801300247928322801302b4004808d16a6001429a8b5f092612340ed8b45092e00c4247832501362ce40f78b47095a22047968b4b04be296a04dc32500621812003c05100aa001a046c0ad0012001429a8b5f092612340ed8b45092e0c6402b8389019e2d6c0248b5908ca42145ad8031035613ac2468b3902de3cb45a581ef168e097c49e8a5503420da477640838716015a004c0090a923f8400282dd00863d6c038c55b07b501ae00282dd17e212b4841400980e200240534057891e12447ea40098a6a124c24681db0aa213ac1c6838b0012015c2ed89bf18a1015e249848d03b614d41c6838b001215742a884eb09ea176c148821f00ae173c621405783de124c24681db00ae173c5ff4057891e12b453c805717d20aec15b89c680af0014246848f092e2bb2004c1ef000a12342478c1117ee31946398497095a2bb2003c0e30c3a19dc17a400580120f2c1e985c3064200dc27984e300ae0dcc29a80051702001c5bc806b040207ec5b68faf16d501ae035800500120f4c0418b6d020a015c58880b10052138c1e585c309e60dcc29a8b810176118c020830f181d020e035805700120f4c0028b11016200a419084e30796170c27983730a6a2e04231833b006e40fc7968b37008a00e40248fc716c62de42fe80fd06c9001605d800909c60f2c1e985c309e6015c1b9853500d615742478549000a02c40568b35161e0c9c0f7903f16562c7c3918255164212b458d823b076a289a002c463000a01ac08080bb0bf5001e00484e30796170c279805701a60dca002c4e300120f2c2e184f300ae0dcc24780d70136001404f8b2a800b035c04d81bd00d6040406e80090642138c1e585c309e6015c1b9853508c60cec01b81b51f8e02340348005000e3e3411f8961010601148428f09018e2ed2041c48f01060c9c59c423f8012123c1298327047e2ed2129cb530e062d6a11fc48f064e3f9c63240d781ba002427183cb0b8613cc02b83730a6a118c19d806b006e2cd40da8fc717822d7c0218fe71f2231cc4b08ba4813701040358101005600242e1805708c60cec1908037061e06f404d85ed1f1a183400380d7011a08d45898f6d008a2c6c7968fe3164106f600484e30796170c279805706e614d4391835e81bb002427183cb07a6170c279805706e614d4231833b00d62df45978c7104a604040588c6100820c3c06e808d000e07bc04a8f8c81bb00241e583d300ae01ac59780b116fa040405d84630bf502ee02b80090796170c19d806b017606f459780b104a6318411f80dd1771094e00483cb00ae2cbc27185c309e60dcc231833b0642123c12c83270e0642141bc8b5918de2e840c28602847f01ac00483cb00ae06f459780b109c6170c27983730a6a31c405d81010056118c19d830f047e2d647e38807161607bc606423f80120f2c27185c309e6015c1b98535037a31c459780bb00d600dc02181ef1f2230347818ba0837b11c403541b58162037631085ff00d902ee00483cb07a601ac2388b7c80af00241e583d300d606f402b80bb16fa11bc5bd40bb80ae21c400481bd079601ac05d80dd08de11a45ac8bb918de1884381860b210e28941ca40dd80d600240de860f00ad02ee438800906420f4c01b855b0aba02ea02bc871001206f41e9832100d600dc2ad855d00ae0c8c05dc04300e23c242fc80cc80af21c400481bd08c60f4c2e1833b00d606ac05d8b7b16ca037459b8165047e1824512867b0c4e06d402b83a506ce0df45bc423f80d6059400483d3091e0e5476190a116f10376249848d03b600241e980bb16d206f45bd887104a6118c2e1833b064201ac01b855b0aba010c03881ef207e3c245b58b6d019a00fc0fb8105210a2de4186869481770024231806b006e02ec02180711e1202dc7888ef8817721c4249848d03b600240de8463064201ac01b82ef1e5a037411f80bb1706) (ReplayFast.packedGroup 6 0x1efc07981e301e21eec285869881e3018c24a84bf09a6373c3fb8b4881bf1b1c1ed408d80de037a006c06f001a023406fcad70f99023617b805b09c201bc04680df1012229206fc06f0546037a046c2f700b6143c01b8277002207b425b808d0fde1df43a687e30faa1f94077c5ad040a1474129408d85ee016c270806f011a037e4048774811b0bdc02d84e1006e09dc037806100c60234404888e811b00440f684b700de00d40e98e5f15ae1e740f18896801b00d417b806f00c2003c008800d113e1f0c3b4889b054607b413c87e901c6220c0e98c2101e6174c077400d85ee01bc030800f00c600343e687c70ef21d2429387a10bc61ed458e8f2701e21eac39b8ecf057e037a006c1c905ea01840e482790a4e003c0068b1d1e4e03c40958319011a00340518033006233746c18dd11a4a37ec0bb813b0df10c6617b83191da21dba18cc2a31699072603781c90ee906160c2887a83930bdc03788a505461e740308011006a018c0f687f304f2099c7338e7903a6078c44781c9112d0c3e2a2806f15861f32186c2090b1d0bde17b82ef95ae0bba17bc2ef1e820bd606b8ac305dd0bc610482070e890bbe0378866822b078c28d406f822a218c037875683430a6c0e98f1f1e7901be03782ef03422152177c5151039068638b87870342370c3d741a18a2a08140e982a11dba18e40d08eeb05761a8a0d5c23b19bd061e2c08ee6822b045417785dd10be038c2ef85050b721734030806308162cfc0c38f3703ce09d42b4880101a610640d542ef822a038c3c387af0bbe1774177876908161d72177c5210b5e0184031820510ae094e15185050912074c1778ed905e232d436f863d04a61a5a178c33f0696206426f42ef8546141435086a70ce61adc32086dd04320d0c65a42538682086211fc525202504562dc85dd0bbe045402d850f0816208208ac827030a04520e4c50b0391079e01980350b020aa477341c9806a00dc25341bd84ea16aa0dac035006e144c25541ab856e0a7451841a1806200d440e87fd055633220c3c7ef0bbe1f7a0c2c42315690486677849719ed045628a81150bba178443b411595ce177c44d40ed80c200cc01b80631e6a0f6a071c035006e15f406ec50b0955035e030806301ad02ee23a80ba81af166c20b40d3806600dc2c090690abe0f6a05dc033006e15142a983da813f37a47428dba813b387c72b84971c9d026e6b390151bd9025e6448d5f026a3542046c7d90f5e099c42f40878a0e28ba039c089198d01c66f88295206101be2bb851080d71cfc220883680af0f1c1ea856080a3098c473400b8a8a002c56188f68017002c2b988f2801715e42ee88f4800f002c003805100ae002c0578535173d0146005800700a22e7c05780579e4a2ce2028c007019e002c5d280570aa215245d081b300a22e442d5806b0b422b9c20f891880a30024005805080d72e942a88549172216ac2d08afa80af00240058b87090a012e6158329081640d2005c0070096023c009800b00620c943de405584be3eca029c0710009012e005800709d6138c08b85370652424a005c007001201ac0048073174e02f4003860700122e9c0038031000a0b74246849300aa2d043fa806f03b614d45e1909903de002c024805706320e240d08f2d096224f2005c00500122f4c1698bdf0096014c0178bc5213a072400585e50cda18d417b809703cd01ce0038009000a0b74246848f092601cc5ea8087126e011c02481db0a6a426484e8880810f0014004800700e62f547f080c100e30b742a4807080e7001c00480af168201540458072810b0e2402b406b97aa02bc7928b4080ab00c424984910a7101461678b86800f015418d8007016601440558b57008600245ea811709d6138c2fb853680ab001c05580b300a22d5c021800917aa045c1678055065217da02ac007016607bc84f8007016607bc6048b9f000a0b7427984e306e2123c611825f1482021c472405180a2045c1928007015614d4035804901062ce45af82cf169607bc5a3825f00ce0014246803500aa1f8a035c2cf010a14d40f789af00d602345af8b53095a2d1a035c1ef0aba123401a803320d2026c0358c1f0f760b345f2409b8aba41a4019803518263d9c614825f0f41021629a83250aba123424781ef059e02140468035006621fc83487e50f7e3d9c00282dd092e420c7b1825f1715023608b832501d902162478b39168e2d2c12f87e70fca1ef202ac4971689014619280070156002400282dd091a123c5a08043010614d40f78bc5213a01447968035213221fa028cbdf170e15442478549178e16ac12f85a114bd001e0038b2b0e062ccc2a884eb13de2c9a003cb13000a15442ad82f105a6014458880b900aa10b41f083f9011a021404d809d161e06141c08006813b0f8400282d3107e0de40038187164d026e04283e1162a05ec4a9408587c210b400282d30aa213ac0b08085000d02360048b19000a0b742ad854909020f6a02ac00916322ccc02a8b0f032a045c23d8009038a2c6202ac05116262ccc0048b19162202e400282dd0ab6152408b83db1fe20b3458a84d90c3601bc34d860b0c460482028cb1300122c6402a8053000a0b74279805107ba0f84599847b011a2c3c0578b2d064a0c0429a81ef0b3e2cd41e78b1f095a3e641bc82f71dfa1302046c3dd0012))) (q (ReplayFast.packedGroup 6 0x146426b41ad8c963e2c810415f81121a0c31e89d9069905760df806282470cc416d404f804a01361a982da80071d0c75e400190b2120c24f8293005a00ac23282a9000221d439487c50eda000c3f68223009a221423e856d0d4901363b686f7005200b401583f911462a1c3f685190f2e081416082190c7218fc37286250ba211ac0af40038a06142444282ed1055000623780010a0e1d6c379876107f2177c3b9400184f600b4017802b090a122400087b30eb61c6c40f856b06a2414c3ee4001805a00ac24e856b000216fc36e86470e12088c12040018ad6000c000804d009e00a4016802b16861b7437086470c4a0904121815f02ba088c13781ad0ca2188c091449d8dea0fe42ef87ca89130bb4242c029005a1d843dc8cb50dbe18f410c82050f1d119642c8489093e0a4c158858104ea1194408876d040e2b5c451849d207616ac41d87ed0b2e1214424449d805200b401784bd09962214281849d171e0862232c4a70962141c014802d043218ec339846515ae12ac2ef82ed10d512ae176888a8913216424f8293103600a4016802f005612ac43a872910221db41038509043218fc3128685091112ae253884f0a0a00a401684ab043212c610382050f0112ae2ef8029005e00ac31d863f0ce618943428465069a11cc74f86f10e3e0fe439744a78eb6177c56b8772894733e466c84ad1a01127e15782ab1e86410414985c10ff61c543d68755005a00bc24f83511035127e1038029005a00bc3398ed9109e206c42983ff1dba210431c863f0d0e1a141c1834d106a0e842658f148913057c239834c88cb00b401784ff08c911be27f846f067d121619187968907102c42e432385820c8a23ec02d005e15b424f44778482192410c446f8f2600b401784658ad2127a08fc0bd02f2047a231c0c1033604a220dc1e515d100360069096882b00347a44403801a34ba1fcc00d20a10efe00684a2877700347e84335801a0cd21dbc00d08050ec600683b0874b00341db422d801a08b21cec00d1e590e560068c0a872700343a84391801a196a1c4c00d0f790da6006841486cf00347984365801a3c321a9c00d077d0d160068eee863b003418e4027801a009a1a1c5b702590c8e0f183228683274416082bb14790ce60408338867f15a436443278b6a40a2191c51b0dd612e218cc00d1f850c3e07f80e08343081c0d042538b5a094a17bc56d172509562948254801f0acc0074071840e01c217ac5070c0106de2e681b685e304247dd41b9856606e2177c581185d0b5e2c08c1a84a3160412842578b02095a12ac32f155908862d68b4e80b300bc02c4215801a0ca43de41e7849a072a036c34700d9075615382a311b5072608e8352836b0e4c1c884fc830b160412a40f187d230fa077c0a907261af2008c50f047e12dc247812f1e9a00440e782d71e9d03b60db895c818b040c0a381d50189038e57d8a9b0842246206fc0290156179a06bc00d133d01b6058806c81a707e412f826f1f62039a05dc0bb160a107449640bb88361084493408d852a081c0e98503042a1b7a037c01f004604c2033c96312760adc4a14063801a019a030c00d09ba412a02dce331a360df471840378a16132c7f5403584ba3e12019cd33043a3a5a008c50f0a4a0ecc2648536801b0034008822120d21604164901880231f6401980610022016c2b484ff00de00d43ce864304123c8c14f8730806b00d401980610022016c2b484ff006e0a7410385c71e46178c159878b1df61cd201bc03300c2004402d856909fe00dc2df86d71dd62e643a2403780c2004414f86fc806b00cc03082ef0022016c2b484ff0f2a1fa410482b31e460a743b44033802216f420c82ef001a16040768419002200cc55a87d508421c2a019c061006a0994177806f0066227c3ca8f2f056606e4448403388321e1c03085870022016c2b484890b5a00342c08033006e2e6406f865e80c300d413282ef00b60234008806f102e1e0c3e8880d0b0e178c40085271e4e3cbc39d8a79057e331201ac00d05de004402d856909fe02340378033006a093c1498061102e1e0c3e8880d00c616fc36f8f291fee3cbc53c406381760032030c00d006a00cc12782930022016c2b484ff05e2018400690690aaa01bc0318ac30f39018e00690690aaa2b0c321406181763c8a02dc08d001a00d401b805b01a6201202dc0d70022003401a803701c615fc3b1829d0fc62e6411382b30cc2197c7948a2d00c2016c44140618fc601bc0308063111e40e4797887e81c7142c42a40d7801a00d401b879101a7142c2bf40bb8832034a046c1e70019004617b8011105a1e64006876f03ce204c3f7872b0063081414d821707762e62008c2f700de22940068581036a143c02d8063011a0bdc03788a5001a16040da850f00b6226c44387990062004401a8f2f03ea224c25f81e710261fbc3b7830d03c6336c1088e6480b70bdc02d407389f60dc2007c5910c89003600682f700b6143c270803704ee003c03780610022018c0f684b710121e744528775111e20c40778896801b003c030800d04f201cc78c8ac30176035a039c0e300de0184018803500c6227c3f987750e62223c078826703a601cc41840f185ee01bc0c2400d801a0bdc158408d9e5e134a007c06100de1f3404682790f861e8400881ed0ef2003c1878f2f1e96) (q (ReplayFast.packedGroup 6 0x4d464844cb823209e2221c44316bd025e26b809709963b8c6a545fb994a051c6a745f9800a2de45b6810500b117de60b8b1921022c440998b148beb053c09c8ca68bdb015c12380c28bcb053465645cd997e05046f645cb993e051c6a345c7997a055472a45c39b7e391c0bc8dec8b832f5c5e48145174d16fe38184888b7b323c0a78da68b4f169c2de8ced02a234022dec14d029e3af22d3ccc31c82056472d445f8b7a117c2d38c8302b2359a2dec5bd029a05240a88c908b7b402c0a5814f1911169e0ab8fdd197d117e65c8fdd1abd02d622f80b48b23352412e8d90860b0c6c18243c5878a0dba2c7c13b1979030e08980c28b13052c0a78c948b0f051c0a58c7e8aff055466145399ba23a641308e78809b0134013402b805600bc0148c8c8083010429c40b5816a34dc07f8d5c8adb0c6c36941ff83fe07f41008e768a07140c7508ddd04be3a42281c5031baa096c6e5450384ba0984740423384ba098474140ad84ba0984711409f815a027a0b2c4910465027e04f81651a26060c6d6445f820215b202ac0bd00a907fe73581ff1d5508f673d8cb281f703ec6c881ff1add03ee0fe82011ae502d6081810101f636e2059c503047902b60b2845f02e205b468440ab815a02ac05980af18f102ae65e80ab1a3d02b605880b5015a31f22b6c10501fa34f22b4c04300c5150619484168a7300ec687451d818e03ca28cc43112390fae18d83eb0a2f043420b42e785ce018a289c5b508b5144627184f306e1140e0fd82011c4508f671681f91c6d08e611c823d1cd113fe060903289c3043420144df83fa3ee201ac0fb04ba00d426ecfb104d11366631802689af025c0a686a8899704f40a08c82812f2fcc04b445f9b6237a40b58d1482cb05940be816702f2342a0b2c09f02ca058c68644418882117a069c0ff01a513061728026895712ac11488dd0aaa2b0c12088f68957155456184aa896f178c49544ab89560adc15988c6895723a415d88c08897112c36d43bf8ae20efa253c1cd03b1122627984eb0731121609982828907354c6f48147195111f67238d9d0266382222fcdef08e63852220c46708d637aa21fc139026636a221ec48b0a46081c2d88509065a40242fa86610d1e3cf45cc838313f1019603280db0ddd088e112822288670acc15d8a44882704ec09a8d60880b41ac098435192ae29d408e8912824304841a88aea8447088c51d41b788c206da1c8c153029a35a21a8c43f12ad0b2e1658cbb1c72054c6b042cb882605241a842418582230a033cceb1b2e051c71f403180ce0af4018421991da0adc47042118422125c4d0403180622962090c121087210cc56a412192ba10c44a94031856a2a12016c02f005a00a4666400f801e2a1452c82b313d5003e00789cf058228ea007c2bb056e2712000cf45059a00042688031001e04847fd9023021a018a090d04100622b5c23a9076818b04340cf400fa0822b5c018800f08ea1172007cf431e8a370c820847d090a0b2404980010a6a2b5c24a81e107960f3c0078e731d4a39246cf8cf51d823b1c11d8147068e2332007c001097a00c4242821908fa370c00784aa80d7255421c84350862252a007c405001e0e42000cf451b86410423e8485059200c424a83cb15ae1b342cb82cd03c2000423a83911ff6129c007c06b0879000628690411e8600c424185370a2e121424a8dc303c209040f98f4501260b3423e82c90d9a165c56b83cb079e08642cf8419000212dc1848441091206ac1658121001e03140b0845f094d110673a8e611c3a39a46b88e711996080401f810108e602d40a38c0e818b12241658121028e003c467844111b5003e0a380c511aa232400788be896f121424a8dc303c23d14166904108fa0b24366859715ae00c41e582ab082212dc24e84a6890711fc7d142cb9c96125c72141ab9b42125c6cc40319e8a0b247a28f430126410424284950796370c1e7847d0b3e090420c800109821b340f982cd0b2e078401882cb091239d47308e691ae239bc6658313040200fc08281ab01621afc316825f02c230fc6e241ab828e06ac66542cb9c5e387411d8d608063143416584830a1a0b2c6e182190822018c380874b0f4600c43bd44c1898210446e187b10829130625e8485043211f43e784c089073d0c6e187a9090513062088759082912ae81284ab036f06dc21c894c896f2b5c22e8063207a12c67d38fa9026112ae4d387cf1445129e7608ecb092e39ca24fc7890fb606e442d449d94ba2d545754485890a410424e84291531127623e821913423d1448a82070526370c50d90431e7912262448497170912266d0823b1d4d086610c848589962b7c1e5904084333d141558ad714fe3d14155824114f211f41498dc31e8214541ff8cd304321bb431e8a0711da27344c48a7714d2074c2c444838822018a23ec47d09060aec15b89c2890711f47a282ab14720b044e6447d95ae3d141558a7f15ae294c15989e6855b104420a428f8b0208a4156828e88df06fc20a44659cda3a6411d8d92882715046c9422b8456076a0e1c1c30826018a140c20905760a021fcc231024a0a2a1a8cd61029a322a1a6cd931b06096c6bb41f19de607c4262902a86630ffc1fd8ae685b71434293853684f7094411581ec84df16847d9424385763a32120cf450b2a131c16486cc8433) (ReplayFast.packedGroup 6 0x33921ccc2bb13d101560ca81170e3e01542b68541063b41d472940558e3e1154166818f032a064c08b816100aa0a3414584f109f61554600831d0731015602a885104290156000859f022e103c1a2800f0e1e380474c8dd91d6a0154743472f99e60504704471f859a063c08b871f15ce150422b8e631ff23c6c387842b04da3af42d08e9a8e5733746c1813b1bf51c7e08b8ad7081e1c7c2078c0100c60c7400b8f530c1d1c7e2ca860f00c51c2614882b08c1f21cc42287e110fa20e4191878c847738d46b3823b1c41058e0b1860e8a7f14fc4dc85e3136d14fe2f085df136913362668062839b07340ed44c18a6614bc35e416d9e3a0a3410684c082cf05b40b3853e82db382c0b88d1682c705b40b381631bb905b6703816d1b650c3e12e830e85471c2438f82a28e53066c59d471f8e120a94153897a8e1f1c3c35bc6b7054e0a7c4c546b793520a6c54146118d6e184480f471b93d617744f4471795ce2bac53a826314991c5665c81431bcd1c3e4928fcf117100c60188a8512860b0c51d470b8b0a2b6205dc0bb154d0a8e46982a311711c264d48925054228a21f9c3f305a10d5e1ab8092895712ac778435797de0d5a14ac8f511b20a5445d47078f4a067a382c8c30e0a0b1416088a88e0b23a415f88b08e0324b40ea88bc8dfb274c506829f146d1bee15389748df30a7415188ca80a323d402889288dd71bac4b446f7829e38e237ac5dd15cd1bce1d980628de3030481746eb928e098c4a0400d89ea157400682908d4f107c35346e593ea202c547469d8a520eac34e46e18bd621c421f46dd88560f2c7ed45cb8b9636fa369c6bf079e180a366c21d0d91161e2c38d2085ef178417b46c999b235fc0a38e2a8d8f3674704813b19e51a965818a8104c62952028c05112591a7e81b85dd0d3e2c1217bc5e30d4906862b28263147e260c4fe81a114a9088e504898b150228ec111826705ed1afe35f8d69198204ec6f7443393aa10cc53546bf8d7e356409a8c928d7f051c0998cae81cb039449346a98d52178c2f0892c8d5324a42ef892a860713ac27183028acb2a1451589ab14b2159458145c38d52170a35bc6b702da05ac69646b79bbe05c468846a98d5205b40b18e088d5336d40b38dde8d4f2bec8308afe8c7f0c8431f430b800a0c4c1858c668d4b2a3c51b89f514ce2c34350c26703711a7e1318a568c7300540098043008a04ac2fb86390df51a6e634847317ad1a660218049072d1a3e347872c8d2f0cb42804695867e2682348cedf04851a3e2ef871c8d0b0ae44b146818666029a33dc3fd08023e9a0bfc17f1a3919ce27284f706e116fe33a82f889bf19cc5ee8ba903022f3a231c8ad122610e448e41b7915e22c445582631151015e1a9805681db03b481281b712a10d4e2a6835283ef040c26f40df810204c203cc07908c500ee01d80de83d307dc0f4439b8b7e0e6a33bc52918a5018619280608ce719cc0b48175176119ce6278167177d19b609c8135165d10de81281b7086d196e0cf83e90349152e2a2854a873713cc275839a8c9b0f9c1f681a68c93325c0aa8d368c8f16dc142800d0ac117b663c81551a0510d648988fd086a24721edc25d04b637321a9c5590aba17b216ac049004e0d4c16a83da8afb15f479943418682191c54682b314c9191e1a089f28c8b0d24399461995fa2af421d8ad08c13124424784f309d6413a301c6090c0604e40a78cae8c0737bc0a18cc08a33244c28c8906826f180c09b8def02a2385a09bc137028a3962301ce3f1c0a04e475d41578c8a055c3018d67026e355a301c619028a352a0abc64502ae052430146458c8a357c30c8d948c8b055c71e81331c05190e08280fd1bad10fe321843f1bde04fc6b4443f887e052c6ac46439c2e36a40998e588c6b3dd45ed460999fe385c09a8e588837106c09b81511775106e61d81391759056620d860902b1171e438845e8137026c31a85c7194205546a545c7828604fc64145bd8b7a171c6b245bd8b7a051c0a58cfa8c830fe45c480da878b08ac0f0417b97de0a320b7c17b078a05a40b78db482f737b46df817b1cb1181e0608e948b13181c766457f8b12396c2bf8d6a8c0f0e0469945fb8bf604d40998c868b1f163c6aa86071bd5163e2c78607026a323a2c7c58f1ac918fe192836e8c7726144b881e3136117d62fa8e4482af055c30c813f1bcd0e4e2a4855d0ab60e4a31cc7f5211918d6326809b0272053c640462f827604fc09e8ce88c4f3464706821d1bf1188675e8e1904fa3b220acccbd02b238ea30ec1e50b9b17942e68e3c82cb059417f461b8c3632c40a78e188c3704d409c8d0084db0794136451180be017420b44d78b0209242d5409b89ae026a1e2ce1702c637821e1c3c5079a0f0c1e585110ac10f1602983c48c33052c0a881391aa118466df81831a41183e7228dbd02f237aa2faccf1028e366a039c4e900e517962f285f519d204d4701460b828a056465045e5826e05442f245898b1236ac0a38d008c1305440a78ce68c0f04cc0a38caa8b0f161c683460589c613cc1b6437589c613cc1ba422b84563bc2260c3650982013226ccf5507f21362115c22b049d106e72a8eb9029a33ea136c26d122507960f2841b08422a5a301c13d1bd9180605f9044808300f402045ff9b16051c670451d821a147226bc64d1aae))))) (q (q (q (ReplayFast.packedGroup 6 0x118410f8001025e00dc7ec8bef0dba408201bc1d5062a288c57f834f04061b7c31e89a70442084c0e881d3006e2bca110c221134d075619581d5054a25fa105ca7f0416294a1a7c41f15fd04e6802834f029e04e4652434f869e37921abc3571b1a38d40a38ce286af40440a5814f190d0d3e0a18cb6862b00ec102827f884a0522129c27f0319088e792864b012508860448a9e840b0884071c03b1df6038a101ccb520de265a071c1490076038c1028aff15a62afc37189e510ca07045ca8da3040608344d28a5104e6023c1608223153a0ec42118f0e84470224129420595a608144328222840b2afc54e832d13ca288457f851f0dc62944160832309722bdc376863d134a0a8428082050a12129457842538a3e12e45928ed281c7052401d80e3062a07045ca82a91b4608341fc89a714a609cc0e7808f054e03cc1a78089153e108c129434f9936339218ac0e3029200ec2ee83150bba07045ca82a91b4613a42788d6304e62b444f18861149e0e9403183230a6e132457a4315957a07046bd4253876a3c3a071c03b01c6094a17ac1e31d1d094e12988690445094e54f8a230b5a1084282906f0dbe1a0c560832d134e02241a783a113ce269c560832d0a46081417a900f1f99038e01d835701c6177420589e281c7038c2ee825308162b42129c5dd04a627ec50f832300222872129c3b50816293c4d1832305822bd425c8f471e7e1bb425e854715dd088e211822281c7147c2d685dd01c6285c4cc884315262b44283820506d20cb483782530dbe2b348078f3f159d038e2ee835b0816287c0718a4f062a32d21adc98112f22654837831585820c521abc03b0bba102c55e432b946e0a844dc414980763d040a442f59582288c4d3869715e509fe2e786be84870a5c14d897c82930524110c03b075e113434c8304829300ec77d814914fa052457f89ad15a62794110829b134908862c582430dd219741048f0114a1052601d8357029229fc2ee8a7a8293052443482210832108454f8223896a0b92110cafd0ac6088417a89a68443088c52941498dc60d6c0a485dd15a105260a485dd13c5052621d858b0a3e0a7c10482bb0292090c37686e90cba09fc26d853b04420a7c32e84db0bd2147c0e0836b083204fc09c85bb0bba358476a8a9b0656143c1da907a86d7177417a89a286b7177455e4357881600ea18ad0550dad0c1620482e5881a018a0a4c2bb02910a06159829f08420a02111c29f0dae3bac105cb9913cd039614b8412809b16dc1d58fd9011e082c026407d855641c4145404d804e0b94039403b922601340728c330075019e2fd806680770eec072850d009a15e481384290a4e088c2da803b158617642a884551f460b6c2a08399021a13f40cf807d014d088e072804d034341240378579204e10a428685270b6a176456184550aa20ce403f8f5e81cb01341dd803b034203941118527158615541cc82908447115436181a30a8a154c08683eb0c02105c33b842b0ddd01de049808f06ae0dac1ad850f00ee0db20d0c04d077600ec07285d90a4e263422a8f2f060a2b2c11182930d6a0b4427481190341088e0f98ab913c2293457281e305e637247478e8904ba0b2473f40e5809a3cbc35b8a7513c229341868ae4809b01341dd851901ca15e44938ae704463c1c6e183c111de234c1498413118903961dd8ae701ca013618a8665062a013401d84d5012e17c41e983cf1fb6187226ac03b0776013426a4315809a0eec573803b0a3a3c1c01d83bb009a2b9c28e83150af2409c1e7800f0319147626a85f105921b7404d9021022609b42a090050b42186c72d44d581263c9404780770a22067c0d2810d07d6115c3798e52873313a47cb80c503410e1e2ee83988503135436842238b061c2a0d0c5110237150418c8536809b0134332851c809b0eec573851d0af2409c2868f071b860f2c824864f001e15941dd8ae70b06013401d851d02363c1c6e18579204e10a41e5850d2092193c0ec85b3052614444f0852103423c5c18c810d044610b42e886e90cba0a0453a4223a09241ac0d3820f070e00145f48c51092e1a920d0cae7097a0684111404d8076115c02645f188ae1274369451d87763f7c57344ef822615b2273c50f0a9d12ce72a8e13026a33ea241cf811791104e15d86910d450eee20784110e6105260a484b887232f6c5bf814716650c5628a8092831b120c2098cbb0266322a033cd5d196e04ec6f2405580aa019a0a4cedf050104de09b843f0c6a015a02ac39119820524649404d8a3a408a01dc2cf022e1ccc02a81170bb200ec0268329077501362948699015e41cc031403b822e00ec2a084c70c1e105201dc03b00aa06340928127022e02bc1668f5508060c5477b851100990c5608b8403047e183c39b404d864201320c6c117035206342378540831b045c0578063059a1364357828a8077045c01d854115ce0154166849d031a1994387418d9d7e168474e40af89ce13bc29b403b80aa058439d818d0be200ec2378049108a1f8443e883910060adc21d84b28077000408b82cd0e1e21c4201823f03e6003c75a8eaf1d323acc6ec8d291d0e339418a820101fe097c057837f1fa600ea39dc055022e06a439bc40f00c51cd62c08ef10aaa16aa357c55f0d5d015608b80550e670c94398c85100c51c7e7008d930276) (q (ReplayFast.packedGroup 6 0xdca16dc53f0542033216cc1c10022174c08a871f001e0bdc1ff834085ab023c33d80108113004413f81d5037e070416685d307ba0584490864107fe045411982f70682022215dc0eb055b07cc17e8344854b03741a085e114a509fe32d801084c3299c53285e314b109661a08ddf1d46034c74941d58a4a0752121c87915cd08f6121823d13e1090e2f085e313e908f62ef89f281bb000457380dd04ce293211ccbd9019a015c11d423395ce1a7c5754221844205040a98d4e8443321c09e8ca4842714e412e825b1b8d030e1f380c2841b08cc1ed8dd68297053c0a58c7684171a9c38b42079d3637fc0a08ce2840736fc64f81351b6905b669e8d7504c23612074c0e904b205b20eac59d05fa12ec0ae41d3851a0f2c03941d1822209e20dacd7d028e335a01acb8716ce2f1c5e68f5d0069055600285f900b2051c595412f825e301a012cce9004a380a09fcfff02aa050c09f8c8682ab32940aa8d4e834333c40a78e4482cb17342f2860b0e29057e7048e47026a33ca09dc58906f60dfc698412f825e321409a8d4c825f051c0998ca2824b31ec68281471a3504560ea81d106b503a6039837105120d9c2aa855f20b9039680d868106e1038e133853881bb2b9c51589fd04c62822062cf891791023611c8d71046e3612044cdd91d32034c74340879d163ac410e8d2a806f3d54824402582763652011ca4307462922008c01100463d0401d402380220094011803700023cbc7fc829315a230cc28a80871426283c5028977137a27e40468a18810f29bc4ed8a4b0d422b3a012c0230022000406e4023802200040438a1f002214340438023004a3c1c28a8c370526031479780890746280c4dd8a11061a27da044c0110a2a008c0438089018b1784511408d856610f2043c02308c2021c01b80111e5e14340008ac30a8a409c2a88ff90a4e30cc2d98515011a0e8416d82cd0f4a0f2c194854109a604343279049033d023604380898022149c56185510a1a16cc8018545204e3fe4619802308c200dc16683cf1f4606842c7408780223c1c0088023004a00dc00084610a2a0234043808915fa147c54d8a7b065a268c577853d1dd1022628a808d091e14342d985252006118422b842f011217841d182211f4633f2046c001085e023457e858b13c6039453d408d811217844d38ee90cfa1a1c1c18af8811314542f08a9e810f149428684c51e7e15dc1dc831f1dc9009601b8a15002200940008037157a00447978c33006e2aec5368297148e099c0dc89d6804b00440118037004a1784560402580022af2011c03b04fe00460118a210046004401b80e315ae178c50f402380462b4c01b802301c600942f18ad0804b2b5c0084023802200dc011802501c62b5c7978afb15ee159c528826701122a7404384bd097e090a043c585095e133c2d14025802200dc07180231e5e178c20f8ad7004a268c73e86aa804b2bd4527811513c5008e01b8abf002200dc07185e315ae2af2008c011144200dc07185df144600460088037004600941cc80e2804b2bfc011c03701c6177c01b80e30022178c57e4011806e038c23080110046009404386b914e2023436580e513b90236538884b0b2a0efc4cd8adb13ba0aec7f94087804600dc06240258046004401b821301c5008e01b80e3004a2b8c20f8ab7002229cc37e808715c2122c04682ed004502362b58a950da2277a043c41f109a16541df802395ba008c4ce402595fe00dc071834f00221bf40438ac114fe00941768af3067e1b5c775820a810f08fc097840f05b20232012c2250ad6107c10186df0d061a3401289970866021a046c5730b2a08fc20781648047023419f4011806e008c0088ad3006e03140114011818a00440748af714a20c8c4f240e9818a2afa044c3830d161a24356867f0a363ba431d4011818a038c218846108ae0044049842b04da022467f40c58bbe038a011cad5004600dc57f80e316aa118420f82a51582115c07482ed14a6031465a8694818b1b7c79480c481d3024c215822119fd031657c811513cd00961c18ee91365008e2ca803701c6087c2db84610ae6103c11f801105fe030c215801f0046009416a40378a5a00dc06283151446178450f40c5806e0c5406280dd95aa178456840c5806e0dac18a80c50bc23c1c53d84310b1603944f140c5806e0dac28a803706d603a47838afd0a1a087c2d98093044229fc4348a9f0a1215e461b9027024a0b341e5815f01ba3b9432784a7099a41240da80c482bf081c112856705422bcc0f081d308ee32cc24d8484824b0c54074836b1e0e2bf42c285670656143404982210af2409c61b8a7f153e081c11285b1059a0f3c1e581250da641240ec864f19a2074c579412588c20a842358467162e320c65e83ad082e043408c8c97047a0f7c0f0815f0a8503a618a89a70bc2268a066c2ad0bbe1784519404da0763c842db800d1fb208345f78fdb20423b6c026839507b2049411880e901990dae18a836b0bbe0e662f08afa86d72bf42f18afe86d3107c57d435b853e1bea195c41d153d0ab651b85e3146900de01b8f21055a40ea121c6e715e100de0008315048600da109c4310b16177c109424388c2177c049826d085627940448cf305822942044ca9d01122692109c9e501ca29f20eac1d10486282a0e8c2a1052e0a944c84037862a) (ReplayFast.packedGroup 6 0x13e4274854f09e213e4274802705520abc07b82491ab608c435e81cf013e0f3c09c80df039508c627884f909d21bc207bc23109e213e4274802705520abc096818d05921af403385d50aaa166c0c281cf20ce04bc00d825b01ee027c0e5423189e213e427486bd004e074415782a91ab604b4117c09f00e9074601382a9025a0abc0c680750166074415c82c5151e178c54640ef9e9e0d542154031a0660054194839c804f03bc01384f50aba00c44388290817702ec7f440ef806203bc01385b70443024c0b1c52709cd03be01880270b6e0034049845d0177143c294854e804f02ec2ae8027006213d414840df81be097412d8c991b5e04d46db40df82c6097c66a8e25026a37d205dc0bb004e00c473182cd001a00c42db80bb004e2b0c2aa829109d203bc2cc8e6318660884490809f0592009c018822f03ea00340e583cf1242003409c80df07b6057a110c00d006216dc05d80271586155414884e901de166411781f51cc630cc09780f1031a003404f82c900ce096c0e5c93f1276178c4a040bb801a184c05d8027012e05c61e7816482c736ec64e81351b6102b60568db881770b3401882ab01760f3c01882ab0166003403a80270426063205dc027013624840068075013e170c01885b70152130405980ef204202ec0b140e38bbe2b1206ecf7916322f240a98b66804f009c2ae84f500620a2415580dd08561544006800505ba2b0c07140dd9ec240740294027801a08840b880311fea3c2c24c85b7036208cc287807f004e08c414484fb1676072c2878f2f1e9603740aa41cb88ba116c1d58fdb0396394a119cf0708550886006861302e20fcc22f41cb87ae0fba0b8c2cd02e101d64af80750bc2178c4b640bb88da2b9c0e580ba84270b1415f826082e33d440b841cb8a4216bc28585dd154a26a45148b01067a14020d0c1a11d8905c60068ff500620a1c15585b702aa3f6421581e5066e084c2de82c916760d5c0a5898d0b9605c412e81cb1e5e07d436689308397003422d81cb08020ff47d442138b6e0a1c1c28f4e82e3052c19b81710306192430841cb866e00c4155800d029602cc10e82c90396257c7cf82128397033423684730d92072c11d42138c220b1423680ba8297161c0a585ec83d7016461841e18152027a0e8c0b315ce40dc1c3868480eb25a42ef896a806300340968031059e0b2403a81d1012d01d601882c9059e01d42da81d11ff2024c5f7800d025a0454241813f9fb2055203ac00d00cb023c33d845a80630034309800d025a019403a809700ce17dc0c682b10b66143407780311e5e03c40f9809f025e096c49c403180ea0194006812d012e0ac42fb85b30a1a03bc0c6845b07d2027c0068341027e00c203ac07503ab003430940758126143c792808f001a06c416882b10b6601d42a881b31586033c1cd845c80cb07541588065158615141e7902681bb3f6c19786c10d3901960ea82b1001a019422d4031801a04b406e803106a237f20eac00d03ba0b420e9c01b0226036a0d8c5270a5211720aac4591e9611720a3c2a1052e263a09fc5e112b9049e2cd81eb064d03ae110872a81d33f6c1ec902081c73f6c22e40df92ae107c4ad40d389b2049c01340119b3e051c724400d80220ffc265800c816708f438d8ae6801f02cc00740c39e4a067a059c3410bc2178c37240a7842614e46ec825f1d0d02261ec80c101be0dc2032c5b307aa0f3c0d980c2801b0034008804501d6018c1fe8010801b019400880a7001a06fc16683c10806152a006c0a70022003404482d0814f004405380490636100403140a7801a3d4403280110ba60fec1ff840107fa0ef42b48063068a193400b82cd03b2029c16d80cd062a1192053c3fb05460cc43db80e30fc101960068011031e0b440328089855601f620083fd09610196032801103e60bf4200834480cb0044006818f10e2066c0cc844907ba0584032807d0856079419b83570b0e172c36483db043a034c4e585e3138901f6032800d031e0b4415888710336004422485d307ca022432683ff00fa2b9c43c84010de50226032800d031e0b44158828510e2066c0cc80110c9a01f429a808903620cec05a801105a20ac42db84490ba61004373831903c2029c1f183cd066e0d5c23881d2814f2d740aa4089801a063c008887105a20ac4032819b0c9a01f429a8285033202cc00882d107fe0ac42db85d302c21b9c0f0803507c60f341ab857f047216841b4407d850a16dc1e140659ea20032026c427208d00360088065008600341fe815c801b01940218011076e0194008800d0b66143402681ef05763f047c985250f490136006807d000201940088f250ba601340978067031a096c152404d802201944908fc10cf6029a006c01100ca0b4479282b1001a10ac04d89211f823e5c148855506a50036021800d0b6e3c94287804d0f4a14bc1bb4065802209fc0df82ad04fe0b3433280890126004413f81d5037e070416685d301d219041fc828b085607942a6855f027e1b1c0e9806502b9074e02283db05fd03a600881c10ba60f740b0811505b224841ff842b03ca096417b823281131454008827f03aa06fc0e082cd0ba6022416a82d9009a0fe4287801103a601140c986f301d1074e00883ff0a1e074c37982ed0e3e0c5610982ff97ce1fc2176c2db0545074e14684fb03a6))) (q (ReplayFast.packedGroup 6 0x674168808f0216006c32d80f280f300c403b8199008a00ac04b8165020e0f6404485b300f210aa044c03100ee06640158165012e0f241ec8107008a009c2c080890a1e03a422b83f507ee048c2b0822d06661bcc1b84089805600c403b819902ca009c2c0809c80ef03c4018c03100ca01dc04480c3006102761e0842a80ef00c403b85130cf6023a03bc077006202ec0494077811200c4015809d17de06c403b409d88362f645d48145179502264388030806f160402381f1045a0942018c02b006205c401883cf006d01ce2568846806f009c018802b006e0b4412581111e96149c044809d00e63d2c180409d8a6614c4285815901aa169a044c031005600dc168802702223d2c293803b025a2234274830100e7150429b4037805600c40b880310056009c2c083c101c200dc21583d900e603644468088806f1ca40708031004e00ac2c083c101de091405980b500ea00ac01b80270b020f8c1028511013a046c44640ef80560b42070c0310056009c2c083c105a20444070842b0de6039612180e50bc6177c45040e5914e178444e40e1806200ac1688027048a16041e0823d006f16dc01b40b58c22084c05a40d588e611b41e98e21197e39441088e3c8113143c06081310112004c37940b795ce21bc25f8872816b1d7c37b8ce4806f082c5ec8c3b029a2cc2018c02b004e16041e0845f0856025c01b82cb05a200c4446818703b61b9c250853500e500c6139850f0b020f04258800f076616d429380311e3500ae166802a815b017c81a40ab8cda2ee40a78b1480ff2f145c38007000a00bc7b785ef0c6e42740f4407d80fa2f1c07f8b8680fb03f40828b9080b70664096402b80b601f4228802b0592009c275855d09c61c8c0c28041000a0b747d1832502260f3c849837480fb00ac2a88ac308ba016c1f48027055204b4015855115860abc27584e300820e34117406f8e46061202dc02b004e13ac2ae84e305921c8c0c283010083422c29b402b859a00aa016c3f707e20b5a015c02b005a010402d83cf00dd01e6379867280df13dc2768027055e01bc03c8045020e1bcc7c140798b6a0aa4157820b17b22eec09a80c3166101be2da84e5085a144c22e80750756403412a8f250d75016e020802d004e00ac123807f055e01bc02d80270b020f242b08fd901de083c0cf8f7b0a1e0f64072406f80560104016805b00de174c22a850f0a4e1804383406f805a016c81e80270056010415482af0a1e01bc792854f033e14bc800810705cd01be105825880b701fc09f8041805a009c1578041085607945ec8bbb026a024c5984041804e0abc2158027055e0aa40158249005a024c020813900b6174c797845500760794293860103e6067c06f87a50a6614c425984730046168472d405b83ca0962020c42b1ab604e40f285c302be080c12e81ca805b009c015807f05520abc056802d10e216d406a85b5016d00b601580c1004e0aa40e680ad02620204229904900de066403f887108aa01e41268249055e160411a842b03ca00ec2da8f2f1e9e0c1c055804107a6044c20b802d0a8207d418484a900fa083402d40ad8056009c154807f055e02b4060802710e2038427281310416004c05a80d90de60222070c871016e0356077850f011102de060850f026240cc2978ffc815b009c157802b055201e4123807f085602b40f280b5801e312a056c0c1004e16040988081015a0f8c22b40ad9e9e13bc729409d801e0684236805a80fb01f42368471083a107c04e8aa880fb07fc03e8e3520b236fa03ec64308e63e74754405b834211cc723402b8056016c032c5b50441016e02d802b00ca21c40498f250cb60d74792819f019e0fac729845680cb00ac01382a9055e21c4007820b08f9016e02d85b50056058c049802a80b70194015c2c9004e0abc0e8812f00fa01fc154802b0856115422985b50a4e143c07787a51e36067c19485168057114c01d845502c2066c0cc8f2f00de0c1c013904903da10ac19d85b5046a2b0c293850f01de155427e9033030a0d6405b81db092a06340158125016a11cc0568e2300b608744e040b58bfe38ca015c18d005602ac05a80d508e6010472680e103f2389c6db82e10ce20c3a070c7f90be63f142c640d5816a140c06a821b036a38a206ac6510ca6185c30680e101aa35120c6cbfd0bea0c4417084730cd2358430a8dba80fb009c15482af00fa003c0c6407d83a2009c15482af00fa078636e845683a304bc03f802704661154154809b04662b0c2aa85530592149c824806f0b6a06140ed850b09fa15f419c412f804e0aa411c812d055e07441648f2f031a019c0f9812f04b6072c07886dd03c108e604d81cda0ca009a07bc5810aaa3caa03fc4f909d213c42a780f7004e0aa41578239059201fc1e781cc841f0fdc30041cd831a009c0e681850aaa2b0c00741cda07a009c2c081cd20ce01ec0cf810d09e213a403184cd0a6e0c7c815407f89e213e4274807f2092083a11dc2610bbe1784531423981ee13c427c84e9004e0aa411c845308aa0b247cb85d50aaa08ec30084ff033d08ee27884f909d2026c0c2807f20cd08e607b80270b0208e4123823b207a046a12cc00f02bd046e27884f909d2044c1f1811a847b0f8c180423b804e08e427884f909d20aa427f4239804e08ce15482af0463003c19b40f789e2) (q (ReplayFast.packedGroup 6 0xfc28883dd009601bc21680ad002600140488b3500820d2c388404b80c202b4024830b008a001c0238039006a00140178ba1181a318463880fd03f60b4c25685bf0bcd00260048035000a0b740258605064a044c031404b806a014a020c06102a2053c591802b1665002601a803f001206cc1364009806a001416e80530226002418c8604801300d40298113063200d4029803518d203146388bd7007e0184002848d091e012c045870318c200241d18347165e01dc7d680410912240c48284bf1201002600282d3006a31a4638831300120b7c319866f0d2617f41d3837906fa2d647f28fad177201b4597404b806a31a4638800500960d1c0498b2e80970184573848d091e2a8425f8aa2808300d4030802b075100fe02583b50082012c23c807300d613ac2a885db043e01242798043073e156c82e803503660184002805b069601e401f8b3280f33dfc020407389d601242798043073e156c2a8905d00c202b40228ba516be319c5f58c7280d7156c2a8905d00c202b40248047008a00d42478c71181a3184548807280b70184246848f1052209425f88228083010419282e4807f26b42ee8618806b01842a8855b09ea15742468493006a017c02e803f09020f3c77b905d1fe2076c22382910c8a00ac12b8026807f00d402e801300be018405d806f007e0f3c20b8429011e18e403584511f46016a01fc035017600fc037c0610aa2156c82e8510807f02ec0378035002600fc7c3806a80df00d4030872d0e4e178c38e406b817600d402e805f00c213d42ae802b00f20a24258405b808601242448061015a123424787270e421c9438984bf088500fe01a805f00c20c0a01ac3cf007e138c2a485c5059a00d201fc05b006a001416e84f309c600fc1b883b30711016e0358040807f02ec215403589c6152401a85c5012e00d405d805b01ba0314030855109d615742ed8c2b01aa1c8c7788c15018500d6391855d0592061405d805b012e03142a884eb09c601bc2ed82ab0a6e07bc1af807d010a058418c810d000e00fc0d380350156020c185407d89d615442ed80a1043d01be2a884eb0ab6152403782b10c8e176c10f80a100f9025e06284eb09c6033c29b4085843e018438281b7189a314421c8061123d01f63828463189901ae05d83630855016e1e7805b09c615242e280bb00b601ac030855d00fa3bc43918c1511a623642f188d680fb0354020406b80c215742468493004e076c12b405b859a0f3c39180bb00c200ac0628005005e010404280970616027405a82c9055607bc1af812d00b60584003807d0c5a01aa06ac325073902d60628041010a0c2c04b80cf0e4602ec030802b000a00bc2a88557059207bc1af831901f20434003839300d60e3405a80a8813b010406787230176001416e85510ab615742a4806f08563f6c1d98155073a191c04e40c580c2422a061c0cd11a502ee23f804081430e442e78b728083138c2758061008102760c282b080ff06446ad406f8e461574164818500dd01ae185806b00fa2f1c03f8bc280d701ac10081fb17f501ae61481f91825018605080610aba01ac391825080d7027402e801501b63db4030809d014201ac1c7409d882215442a480610b560ca4031406182320994050806b0aa213d42ae848f0a92103c04e806105121ffc38686ff21221c92055c005005e02ac31640a1859215442a480a10b5502d60b0862c815704040828b6c814b1e6c44a830d0fe102862a884eb0baa102c10f8001065201ac208868f00c502762d48c2a812f07bc1b040899e2607da037c4f50aba1c22035c06f00d6102c2ae848d092602240ee82cf001a076c128408980de01ac08b840b0aba07142ba800c80df0b34035c06f011202ac03585510a9214d40de408980de02241e7887107521702044c06f00d61544044853509ad0226037811300d615442a480db002a0182037c05300de02241c8848f0922102c1ff904d00d60c9427584f30f8212741cf84110ad10226000806f08160ffc2a884eb0baa0782037c0cf00d70ffc035840b000a0b7427984e301120dc403783cf0b9209b461c8bd7029a2cba037c06b011202ac037855109ad022e6378c6908d22f5a044c06b00ee0224304806b081613ac3e083cf093a18d203bc00505ba03041e78076811301bc2a885490b56027413a800c80ef18147ac406b80d6003403785510a9206f2035c3ff013a102c275860900ee0e4403587c1043d01de04e840b09d61f04044821e80df102c00282dd09d6138c03b87c1043e01bc1ff83cf0ade022c01d860504da1a6a045c3cf09e6182400282dd09c6022c035837103ca31ba045c5510aae182403583cf0c0e04da037c5a90aba01bc27580770f82087c205808b07220ffc304806a811713ac03b87c1043e102c1ff8089891e12448268609014a01ac5ad8bdb16fe31ac4c3813308e62ef44a78765011101de205855109d602841ff8097079e01dc045839b1611025e05081130652001416e83cf0c0a025a055c3cf1ec102862d4855d013a01be037800c813b102c2a884eb07fe028204bcf7f00c502260b58ba2807f00fc01e8b8c80f33e240628b1902822e9a03bc0ab16322f5c0a18ba680cb11842248148805b00ac013803100ca08a4145802d1891019601580770062016c03280971ab6114c300407780f200c401580770332) (ReplayFast.packedGroup 6 0x2d60a08dda80bf0b341678206805f02ec0ee802f006a112c054402f816a02dc02f802e8177043c5c480db0036028a05bc59f0bba3d0437540b5823a0b0c51c4025813602d416680250c5e050464840b59aae32b40a98025059a026a056c411002901ae1f6806a81570774002c409000901660c58058814b34f411b8d38813f24642f18912813b027c0528909013a243204fc09f15ae2442052c09f122223ac0528ad701562432052c0a5121e23ac14e88b68157230c46f85271e4e22b415a82271732198432f8f29145a40e4797890a814b027c0188910813f027c48785dd121a177c2058908813f00044868f41062d02762f085e3122200c44874099958e178c56440958242003428c4091821a0172002c00501ad01ce0028072810f00141824041800a0102042c00502b9020e00284cc80c70014379405f800a070a02ec0050631011e0028214808b001420a4043800a0e2200bc00506c90056002806280272b5c01585d8800b004c205800510d2005c2ee88608027001400b85b901ca1c6402e8043038a005c2dc801307fe0812009c71900ba010c0e2800d002a004c02f8045055204c40d44045802e00142dc80e50e32017402181c5001a001400b8047008a09d404182a7014e2f9a041c005002e177c3bb405f8e32017402181c5001a16040028045031e2e2402f80031e42115c041859704ea02542d54083800a005c2dc80e480bf0b34021c0850e32004c00a80430256003402e805f09620aa40418ffa810b010c38c8013002a04ac00b85b9009311841fd82048087010c022903d013e1cfa002cad7010a176429580170e32017402280050056071402487db0ffe1c64022829f013a099424f40858bb2113c39f8013002a1764227812b0086011404f847b0bb1019e01d895680b7149c02d4017802e3c1c43240499e321c64022800d1712113c0c78004802f1c640248017000208fc40a80910149005e00b8771002a004c098801700ce1e6c40a8719207a06a40e0802b00063c843f880b5107a0acc05588a680cf1e6c38c8013102a0a6c1048015008604a43a0811d05720724330863d00ce20bc790883d01323452033c2170e31005e6e18719002e1d1c05687530e9e1dac3a5852b052e099c0dc8766802f370c02e82790e320054009800d0252036c00b8043008a0764042829b00ce1dfc39c87a30572021c23240678e32370c009808f00ba09e400a800d0252036c28680671dfe0712033c719008e011406f8066810b017413c8719002a004c00681290086011439e87850fa6203c3d382bf04ce0212056c7770ee21d3c00080ac816b1fc440a8263113902b63a982630ed502ae3cd8049008e14ac7a5889510961fc417982f4814304ec69a409d83e6029a04bc4050345021e166809e810b37f46e981771a4d01ce2d9850d00e501f601385d880b3031c6124053815e417a025c43701d900fe13e811e806f0454025403380fa0812018c0311e5e245a018cdc30a1a30cc61b8293118623b40188001123100c647081b904ce2342011c0ff1f9209aa001c097001a02140c78c750326014c00180471b860b3c0118091014e1fac3f8851108a611442ee803080470214001800d031e31d43ff400980b200fa001c085059e0854029800d1b861604042815d064240ac1158193064a025c08b856d032a063c05780190012000c0ed82511e7208b4561867b08ad000e04983cf064a02bc0f282070642002400c800d18ea007401b840707fa00ec001872f07b6021c0198023013a09f40a084a314f102762d08626810f27242f189ca8007029c0018087138d025e0068085031e31d40c980530b0209d40df80950b561cd479c83d304ee076c00b8736812b003413a81bf15ae3d14268846f098e0d143ff8091014e2f9c0524091853e0a6c3b8408b9e7609ea042c08500a700340328de300a5021600680839ac600b203ec00d051e052203cc603111217aa025c04b052900d65838a7e805f00bc15e9057128900c62b18a53006a29fc4f38281153d0016002803080ef001407b402d800a00b202bc00500ad01ce002833480df00147ec406d800a3d3a035c0051c35018600285a480b7001427e4059853e0a9c4c7405388c21124102404f85520bba025c6f9116a0a6445940419eaa034a01fca8b053626d201cc11d14f500d68318ac0805f251415b893e803f007c017818102ea0624689402f803e059c6f7817d1a45007e00f802f02fe37a2017c16902e6345200fc1671c9100460088cf480330c741cb4009803e006402740078b8e055a002c005006a0184020805d007e156c2a8851120ba002427a855d0c26111c0d9818f043e0a441058348800b00d40308041007e014c28883dd015a01241858045000e011c01c8005005e0b74246848f174230346308c7103f60b4c256888105f22fd433a8f7d0bce03fc6134041818a002427584e30a6e0c941c4400980c2001416e848d091e124c0048047009202b4020909d17be22040ed8f7280830024030848d091e010402587210e4e12fc392404b8012011c03080ad000a00fc28883dd00960104247848d016e016404a833b008a001c037804902a206bc01581ea80b301240238013000a123c02d8091083a0d2c58f8b2b095a1c92020c009008a001c03080ad0092011c0028ba518ce03f4020833b012a0162020c00900c2)))) (q (q (ReplayFast.packedGroup 6 0xb3400780050016043c0e280090bb2000c03180471e35002600780050016043c0e2800d0b02017c04282cd059e022c00c8009014e0ff43004019801e0014005810f038a00346f1801880130014387800f000a002c08781c5005e02142f0840f0011003e1668665000a003c489800b021e005400c840f00850066005810f002a00140e282cd059e19047aa83f90082015c0c581ed05c610ac1368022801f001416780211225002e00280690072063c0058913001e2dc401b400f80d2002c01c818f03160b34167800f003202547aa8f07048207b438080a68033003c00582cd059e00647aa81d9007a2342007c00b059a0b3c17784ab0031002e0348039031e062c0058005059a0b3c0068ef105de0164038855510e200fc05385d7001e054c66a8c9d04be337a01cc069037e0b341678039001a16041278085078a020c175902a807f1b141154039807e01a400282cf122600e400c8021806e15cc0104037806e178c48c40378062246a00cc2cd0cca00140348913037e0b3446180430b3e0164022807f006e07cc0448e8709c202440c9819103c63ab400c8eb31a520e04481404380a2177c25b4039859a0b3c0278f55011a0a3414581d909d2153401c803d0b8a033201fc069000a0b3416780771226010c01f808d0516090401c8f07096e24b201fc2cf059a01a42558095007e064c0188037014d010e03b8042812b176401f407780d206fc00582cd059e003477880710ab2021404a8077014d0256006824f0b0204f404a80eb078a024c02382e8812b3bc42ac825d04b601dc6d7408d9b82063c731403f9186090401f408980160b341678e990206029c6ec8f3b017200f4736808901a101fe11f8117080501a6002861280c315e402f4059859a0b3c02387348043164c01040398a9a1554010c0470b55002e010800b00b20b3403f8c2501920a2c00d8069059e01841a6825b1a9e09f4051809d139900860058059059a01fc61280c90516032c01082cf007203d40348061069a35346ba827d139a0afc16089331292099c11b8127128a35b42b881de80ff002c08482cd059e023403f8014811b0b3c03080690016064c04a82cd000a023204ec25b043a341204acd8104b6363a046c4ab0212005448981910326042404680f307f2027421780950db623f2046c5d3064a0bec21a407f82120034778855900ef0ff403b4069859a0b3c0058109000a2dd40e282f11b3e01a40068ef100ee01ae1fe801480d30014489846700ba366a030c00b00b2001416682cf039e0a3403480611b263614038808d1e7600f450f8001006d01a608481c501160032030c00b00b2010e16681cf051a07cc10c88c31e5e00fe15988f680170b3c030807f01560b3403580051e76002c2cf80610086045c02e804706420c6c18480b101f6164401f8d39014a350c24b84c30d6618c40eb81c703d900fe12e80b51ade361c6c484970176130c6c786b1016e28943118d4f1f7a00fc6828069032a028a005c2cf00c201c479d82cd00d6002c69e80a5143e011c2d08d4880170b3c0308f3b00fe02ac166806b039e001412e80b51ade010c08b805d008e0c8418d8d8b1b22361c6c484970176363c05b828d1a9e09f40058fcb11e102ee2e78fab08ce0dec1f0866b088902de0c78ff112ae11b46c640b584ba05e40c18d4f0c523412058cd8b04ba3512055c2cd059e36146a080ff1e7600f46b881fd011a09c432b86790086011c19083091b4206ac261408d8b42011c6d0407f859e018400281d500e30b34167808a80d7360c6c9825d1a7d01860b680611af2097c6a0406184ba096c69d4023841a008a02fc2cd0781015e438817a807b023423240399ab63ed4612403380722562017d02d13260a7c4dc4029828e287a012c94912ce24bc038893480273c9400980331bda0094014800d02ca09246ff8105049a37cc0fe8247195a02c411a8161177600bc13486570caa18ac0dd8461007a385c0ce802b1b6a0f441e383d300c2383c1898e18807b2eec21681a3017e3fb402b402f80660594014800d002600941248dff048e38245dd825d005e36d2019c013004a01fc7048db50066097402f403380520034012810f032a004c70b807f00be36d401983e108063842019cdb51c12058411a826501fe039c30f865904d2086c019808b1bed00a601280ab00d6004c0128165016a09246ff824d1be608d46568ded1ab636d407e803d1bee097c05480291c260e341c58e1702de38441f080e71f36187a014c02906220f4c707402983fa02c40148f9c816b00940e980a280d7028c00e81ec806707e40fe8df703ce37ca017c92100d61802011ce93041a377c12f8ea28027004c67981351c8e05041668eb0802700bc0b28013059204e2009c02f004a004c4908033001a008c12e8938802700bc0b28025046a093412481390026008c05a81fd0176356c01940b59c4204d46674033993e04d46df40239ab6170a009c025005e059405a801308920ffc0154013804a00bc05a819d02c205941248139046a00cc230802b0b3e004c25984731b7e02f412e802280270e340098456816b068c30085d307fe2e242bd83fb001d00be0178195032202dc2e7805f02c20b3405a80bd04ba09bc187861f0cce0b1c0238620816b02d464f40bb817a097407f84dd061d02de67f8141059a3aea017c02f0049) (q (ReplayFast.packedGroup 4 0xc00480230bb2004401784610856143c1e586dd004e127402a8075001a408c010809101020dc2017c011010e00ba015c0870006002401180110bb20f3c00f8017005600be013806680571afc230846700ea163c04881a2804f10040354017802e3c9443880030012008c0d2401780060024011801f0bb2004400b401f8006002401185d90022370c00686650556009c4ab801f019e21c422080330bc200d200fc0111b86003433282ab079e000c00480230bb204b400f40278cca370c00683cf0006002401185d9002201340138093003f094c4ae4017810e01d2008c161003e2cec438808700060024011812d1e0e3c64215864b0096005c00882130165005e2878ff5068603041ec8ee1002e01b41b8401f80060024011801f010e058400180090046028c054801d003601ec039842b09be01ba013c2ab0259008e23a802c80430aa4004802b0006408c0638130801f003c0438912801f2b5c01b400b8bc23d044894009881e02b2002c50f06d9000e0048ad70002002c001800503aa23a447185df11cd00260058003000a018400485d9004e003a00cc0990bc2038a004c00500060022005c003000a0b341678dc3001600245618f4b0aaa3bc40ee803b14a2178c527400f813e239a005c059021e103c00a40098476295c37a8a588007) (ReplayFast.packedGroup 3 0xb24003800d1b46370c00b85d9003e008c048810d002a18fc2708197072e0584013826d00ce028400c40238462030404b401f8006002400680050592368c00b8dc3000e004404d8113002a017431f81a5090e09b400940078012000c4388f25000e00345c481a5002f0194016400797de024c04783330a1e005c008800710e20024001801f0043021c016401f844610fc823804a802f16d402d40078226017483d40058022000c0038113002a01741908329015e005c0028092802f000c00880070226017400a83290642100c36a800906de1024013802d0bb2014c136849d1d7639640a68cfe802300ac00b801f079e))) (q (ReplayFast.packedGroup 2 0xc01080150022021c0028b3b014602a4009801d003601ec0d6807304d9001604385d9002a001c00280110006005c089840300ba0e5c025860320ca01e200bc0870bb20054003800505920044004800302960cdc1ab86e10b9e06244b580750b4215ec36c86cf004900560068dc30092000c0048011000a) (q (ReplayFast.packedGroup 1 0x1628a800112323c1c0008f4115ce00146e18a1f001a00a40198a7b000208944b782830cc61894003815b12b1001e00089a2800b000454d40038012) (ReplayFast.packedGroup 0 0xc0078087122600243548003000a002c001891d006200046e18f4100f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21704 : (runProg 6 (evenMask 217) (s21704,get4 s21704 0) p21704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h45 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21704 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4394,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z5326 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6416 u95 95),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3382,(R Z7353 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z219 65),Z4676,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1471,Z5566,Z1471,Z1471⟩,⟨(R u108 Z2493 108),Z6732,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3674,Z7582,Z3674,Z3674⟩⟩,⟨⟨(R u4 Z557 4),(R Z4853 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨(R u53 Z2759 53),Z6879,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z721,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z721,Z721⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7104,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R Z4197 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R (R Z5395 u45 45) u109 109),Z1235,Z1235⟩,⟨Z2368,Z6508,Z2368,Z2368⟩,⟨Z3430,Z7407,Z3430,Z3430⟩⟩,⟨⟨Z322,Z4728,Z322,Z322⟩,⟨Z1517,Z5687,Z1517,Z1517⟩,⟨Z2602,Z6764,Z2602,Z2602⟩,⟨Z3775,(R Z7699 u95 95),Z3775,Z3775⟩⟩,⟨⟨(R Z621 u45 45),(R Z4884 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5986,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u53 Z2821 53),Z6942,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4028 u78 78)⟩,⟨⟨Z753,(R (R (R Z5166 u45 45) u86 86) u109 109),Z753,Z753⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨(R u64 Z3070 64),(R Z7143 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4589 u45 45) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1313,(R Z5449 u91 91),Z1313,Z1313⟩,⟨Z2421,(R Z6570 u95 95),Z2421,Z2421⟩,⟨Z3534,Z7451,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,(R (R Z5731 u45 45) u109 109),Z1571,Z1571⟩,⟨(R Z2691 u56 56),Z6790,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3823,(R Z7773 u95 95),Z3823,Z3823⟩⟩,⟨⟨Z660,(R Z4964 u91 91),Z660,Z660⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u57 Z2927 57),(R Z7044 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4116⟩,⟨⟨(R u96 Z794 96),(R (R Z5211 u87 87) u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6286,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3204,Z7202,Z3204,Z3204⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4640 u45 45) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1358,(R Z5502 u91 91),Z1358,Z1358⟩,⟨Z2454,Z6638,Z2454,Z2454⟩,⟨Z3594,(R Z7492 u95 95),Z3594,Z3594⟩⟩,⟨⟨Z514,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z514,Z514⟩,⟨(R Z1738 u42 42),Z5810,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2737 117),Z6833,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3878⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨Z1963,Z6096,Z1963,Z1963⟩,⟨(R u121 Z2945 121),(R Z7073 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4165 u86 86)⟩,⟨⟨(R (R Z916 u84 84) u86 86),(R (R (R Z5285 u45 45) u87 87) u109 109),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u64 Z3270 64),Z7287,(R u64 Z3270 64),(R u64 Z3270 64)⟩,(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4402,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z5333,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6426,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3390,(R Z7366 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z248,Z4688,Z248,Z248⟩,⟨(R Z1495 u95 95),Z5576,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6738,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3682,Z7590,Z3682,Z3682⟩⟩,⟨⟨(R u68 Z577 68),(R Z4869 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1818,Z5862,Z1818,Z1818⟩,⟨(R u53 Z2763 53),Z6901,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z725,(R (R (R Z5107 u45 45) u86 86) u109 109),Z725,Z725⟩,⟨Z2008,Z6176,Z2008,Z2008⟩,⟨(R u57 Z3010 57),Z7121,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R (R Z4224 u45 45) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4504,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2391 106),Z6526,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3470,Z7417,Z3470,Z3470⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R (R Z4736 u78 78) u91 91),(R (R Z332 u72 72) u87 87),(R (R Z332 u72 72) u87 87)⟩,⟨(R u96 Z1527 96),Z5696,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2610,(R Z6770 u95 95),Z2610,Z2610⟩,⟨Z3784,Z7719,Z3784,Z3784⟩⟩,⟨⟨(R Z646 u78 78),(R Z4901 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5998,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6992 u95 95),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z4041 u78 78)⟩,⟨⟨(R Z757 u95 95),(R Z5176 u86 86),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z2058,Z6236,Z2058,Z2058⟩,⟨(R u108 Z3098 108),Z7167,(R u108 Z3098 108),(R u108 Z3098 108)⟩,Z4268⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4613,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1326,(R Z5461 u91 91),Z1326,Z1326⟩,⟨Z2434,(R Z6580 u95 95),Z2434,Z2434⟩,⟨Z3568,(R Z7458 u95 95),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4784 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5752,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u120 Z2698 120),Z6796,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3839,(R Z7792 u95 95),Z3839,Z3839⟩⟩,⟨⟨Z664,Z4978,Z664,Z664⟩,⟨Z1939,Z6052,Z1939,Z1939⟩,⟨(R u121 Z2932 121),Z7051,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u1 Z814 1),(R (R Z5219 u87 87) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z2169 106),Z6310,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3208 u128 128),Z7220,(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4308⟩⟩,⟨⟨⟨Z175,(R (R Z4648 u45 45) u109 109),Z175,Z175⟩,⟨(R Z1415 u32 32),(R (R Z5524 u45 45) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2463,Z6658,Z2463,Z2463⟩,⟨Z3613,(R Z7513 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z520,(R (R Z4812 u78 78) u91 91),Z520,Z520⟩,⟨Z1750,(R (R Z5821 u45 45) u109 109),Z1750,Z1750⟩,⟨(R u117 Z2741 117),Z6844,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3882⟩,⟨⟨Z709,Z5054,Z709,Z709⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u57 Z2951 57),Z7079,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4178 u86 86)⟩,⟨⟨Z941,(R Z5296 u87 87),Z941,Z941⟩,⟨(R u108 Z2222 108),(R Z6366 u95 95),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3331,(R Z7298 u95 95),Z3331,Z3331⟩,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5358,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6438,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3417,Z7379,Z3417,Z3417⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z4698,(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨(R Z1499 u95 95),(R (R Z5655 u45 45) u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6744,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3689,(R Z7599 u95 95),Z3689,Z3689⟩⟩,⟨⟨(R u68 Z586 68),(R Z4875 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),Z6913,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4004 u78 78)⟩,⟨⟨Z736,(R Z5113 u86 86),Z736,Z736⟩,⟨Z2018,Z6190,Z2018,Z2018⟩,⟨(R u57 Z3014 57),Z7126,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4510,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1280 121),Z5411,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,Z6542,Z2407,Z2407⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z345 4),(R Z4750 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5720,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2635,Z6777,Z2635,Z2635⟩,⟨Z3793,(R Z7737 u95 95),Z3793,Z3793⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4922 u87 87) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u117 Z1903 117),Z6016,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7018,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,(R Z4046 u78 78)⟩,⟨⟨Z773,(R Z5185 u86 86),Z773,Z773⟩,⟨Z2067,(R Z6260 u95 95),Z2067,Z2067⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7179 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4284 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4624 u45 45) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1336,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1336,Z1336⟩,⟨Z2445,(R Z6594 u95 95),Z2445,Z2445⟩,⟨Z3581,Z7464,Z3581,Z3581⟩⟩,⟨⟨Z461,(R (R (R Z4791 u45 45) u78 78) u109 109),Z461,Z461⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5793 u45 45) u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u120 Z2709 120),Z6803,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3861,Z7837,Z3861,Z3861⟩⟩,⟨⟨Z668,Z5011,Z668,Z668⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R u121 Z2936 121),Z7058,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4134 u86 86)⟩,⟨⟨Z864,(R Z5232 u87 87),Z864,Z864⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6318,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3237,Z7238,Z3237,Z3237⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4654,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1420 u32 32),Z5557,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u64 Z2470 64),Z6694,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3637,(R Z7533 u95 95),Z3637,Z3637⟩⟩,⟨⟨Z541,(R Z4820 u78 78),Z541,Z541⟩,⟨Z1765,(R (R Z5826 u45 45) u109 109),Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R Z6850 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3894 u78 78)⟩,⟨⟨Z713,(R (R Z5071 u86 86) u87 87),Z713,Z713⟩,⟨Z1973,Z6132,Z1973,Z1973⟩,⟨(R u121 Z2974 121),(R Z7086 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4184 u86 86)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5310 u87 87),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2228,Z6374,Z2228,Z2228⟩,⟨Z3353,Z7307,Z3353,Z3353⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4420,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z5385,Z1101,Z1101⟩,⟨Z2348,(R Z6498 u95 95),Z2348,Z2348⟩,⟨Z3424,Z7393,Z3424,Z3424⟩⟩,⟨⟨Z301,Z4708,Z301,Z301⟩,⟨Z1507,(R (R Z5681 u45 45) u109 109),Z1507,Z1507⟩,⟨Z2581,Z6751,Z2581,Z2581⟩,⟨Z3753,(R Z7688 u95 95),Z3753,Z3753⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R u68 Z1851 68),Z5970,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z6930,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R (R Z4020 u45 45) u78 78) u109 109)⟩,⟨⟨Z744,(R (R (R Z5157 u45 45) u86 86) u109 109),Z744,Z744⟩,⟨Z2026,(R Z6200 u95 95),Z2026,Z2026⟩,⟨(R u121 Z3036 121),(R Z7137 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨Z88,Z4528,Z88,Z88⟩,⟨Z1300,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1300,Z1300⟩,⟨Z2411,Z6554,Z2411,Z2411⟩,⟨Z3527,(R Z7444 u95 95),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4761 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1567,(R (R Z5725 u45 45) u109 109),Z1567,Z1567⟩,⟨Z2662,Z6783,Z2662,Z2662⟩,⟨Z3803,Z7755,Z3803,Z3803⟩⟩,⟨⟨Z656,(R (R (R Z4958 u45 45) u91 91) u109 109),Z656,Z656⟩,⟨(R Z1919 u109 109),Z6034,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2916 57),Z7039,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4064 u91 91)⟩,⟨⟨(R Z782 u32 32),(R Z5192 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z2078 u72 72),Z6278,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3158,Z7191,Z3158,Z3158⟩,Z4289⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4629 u45 45) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1340,(R Z5493 u91 91),Z1340,Z1340⟩,⟨(R Z2449 u109 109),Z6614,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3586,Z7483,Z3586,Z3586⟩⟩,⟨⟨(R u106 Z482 106),(R Z4797 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u65 Z1700 65),Z5801,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),Z6814,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3874⟩,⟨⟨Z672,(R (R Z5033 u45 45) u109 109),Z672,Z672⟩,⟨Z1955,Z6086,Z1955,Z1955⟩,⟨(R u121 Z2941 121),Z7065,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4160 u45 45) u86 86) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5266 u87 87),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z2180 106),Z6336,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7248 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩,(R (R (R Z4338 u45 45) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4668,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1444 u84 84) u91 91),(R (R Z5561 u45 45) u109 109),(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨(R u108 Z2485 108),Z6716,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3647,Z7578,Z3647,Z3647⟩⟩,⟨⟨Z546,(R (R (R Z4841 u45 45) u78 78) u109 109),Z546,Z546⟩,⟨Z1789,(R (R Z5831 u45 45) u109 109),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6865,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3974 u78 78)⟩,⟨⟨Z717,(R (R (R Z5080 u45 45) u86 86) u109 109),Z717,Z717⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7098 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u4 Z978 4),(R Z5318 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨Z3372,Z7330,Z3372,Z3372⟩,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4396,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5328,Z1023,Z1023⟩,⟨(R u108 Z2273 108),Z6418,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3384,Z7358,Z3384,Z3384⟩⟩,⟨⟨Z225,Z4682,Z225,Z225⟩,⟨Z1472,Z5570,Z1472,Z1472⟩,⟨Z2495,Z6733,Z2495,Z2495⟩,⟨Z3675,Z7584,Z3675,Z3675⟩⟩,⟨⟨(R u4 Z560 4),(R Z4854 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1815,Z5842,Z1815,Z1815⟩,⟨(R u53 Z2760 53),Z6886,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3986 u78 78)⟩,⟨⟨Z722,(R (R Z5095 u86 86) u91 91),Z722,Z722⟩,⟨Z1998,Z6170,Z1998,Z1998⟩,⟨(R u57 Z3000 57),Z7118,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R (R Z5396 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2385 106),Z6510,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3441,Z7412,Z3441,Z3441⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),Z4729,(R (R Z328 u72 72) u87 87),(R (R Z328 u72 72) u87 87)⟩,⟨Z1518,Z5688,Z1518,Z1518⟩,⟨Z2607,Z6766,Z2607,Z2607⟩,⟨Z3778,(R Z7701 u95 95),Z3778,Z3778⟩⟩,⟨⟨(R Z625 u45 45),(R Z4886 u78 78),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u68 Z1860 68),Z5990,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),Z6943,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4030 u78 78)⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5169 u45 45) u86 86) u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z2032,Z6222,Z2032,Z2032⟩,⟨(R Z3076 u44 44),Z7145,(R Z3076 u44 44),(R Z3076 u44 44)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4592 u45 45) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1314,(R Z5451 u91 91),Z1314,Z1314⟩,⟨(R Z2425 u45 45),(R Z6574 u95 95),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3539,(R Z7453 u95 95),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4776 u45 45) u78 78) u87 87) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,Z5736,Z1572,Z1572⟩,⟨(R Z2692 u56 56),Z6791,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3830,(R Z7779 u95 95),Z3830,Z3830⟩⟩,⟨⟨Z661,Z4972,Z661,Z661⟩,⟨Z1933,Z6044,Z1933,Z1933⟩,⟨(R u57 Z2929 57),Z7045,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4118⟩,⟨⟨(R u96 Z803 96),(R (R (R (R Z5214 u45 45) u87 87) u91 91) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6294,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3205 u128 128),Z7205,(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4642 u45 45) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1363,(R Z5506 u91 91),Z1363,Z1363⟩,⟨Z2456,Z6640,Z2456,Z2456⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩,⟨⟨Z515,(R (R Z4806 u78 78) u91 91),Z515,Z515⟩,⟨Z1739,Z5816,Z1739,Z1739⟩,⟨(R u117 Z2738 117),Z6835,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3879⟩,⟨⟨Z706,Z5041,Z706,Z706⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4166 u86 86)⟩,⟨⟨Z935,(R (R (R Z5289 u45 45) u87 87) u109 109),Z935,Z935⟩,⟨(R u108 Z2216 108),Z6358,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 Z3276 64),Z7294,(R u64 Z3276 64),(R u64 Z3276 64)⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4404,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z5338,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6428,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3412,(R Z7367 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z249,Z4689,Z249,Z249⟩,⟨(R Z1496 u95 95),Z5584,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3683,Z7593,Z3683,Z3683⟩⟩,⟨⟨(R u68 Z580 68),(R Z4871 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1822 4),Z5867,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6902,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z732,(R Z5108 u86 86),Z732,Z732⟩,⟨Z2010,Z6178,Z2010,Z2010⟩,⟨(R u57 Z3011 57),Z7122,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4226 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4505,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1270 121),Z5402,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6536 u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3471,Z7419,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z335 4),(R Z4737 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1530 96),(R (R Z5717 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2611,Z6773,Z2611,Z2611⟩,⟨Z3786,Z7728,Z3786,Z3786⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4902 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z6997,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4042 u78 78)⟩,⟨⟨Z758,(R Z5177 u86 86),Z758,Z758⟩,⟨(R u120 Z2059 120),Z6254,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3100 u128 128),Z7168,(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4278⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4616,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1328,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1328,Z1328⟩,⟨Z2435,(R Z6588 u95 95),Z2435,Z2435⟩,⟨Z3570,(R Z7459 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z428 65),(R Z4785 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1644 96),(R (R Z5789 u45 45) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u120 Z2703 120),(R Z6797 u95 95),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3841,(R Z7794 u95 95),Z3841,Z3841⟩⟩,⟨⟨Z665,Z5003,Z665,Z665⟩,⟨Z1942,Z6058,Z1942,Z1942⟩,⟨(R u121 Z2933 121),Z7053,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R Z5220 u87 87) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6312,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3209,Z7221,Z3209,Z3209⟩,Z4309⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4649,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1417 u32 32),Z5531,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u64 Z2464 64),Z6662,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3620,Z7518,Z3620,Z3620⟩⟩,⟨⟨Z526,(R Z4817 u78 78),Z526,Z526⟩,⟨(R u106 Z1752 106),(R (R Z5822 u45 45) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2742 117),Z6845,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3883⟩,⟨⟨Z710,Z5055,Z710,Z710⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨(R u57 Z2953 57),Z7080,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4180 u86 86)⟩,⟨⟨Z942,(R Z5297 u87 87),Z942,Z942⟩,⟨(R u108 Z2224 108),(R Z6368 u95 95),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3341,Z7301,Z3341,Z3341⟩,(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4414,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u24 24),Z5364,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2285 108),Z6442,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3418,Z7384,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),Z4702,(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1500,(R (R Z5672 u45 45) u109 109),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6745,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3690,(R Z7601 u95 95),Z3690,Z3690⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z6917,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4008 u78 78)⟩,⟨⟨Z738,(R Z5114 u86 86),Z738,Z738⟩,⟨Z2023,Z6192,Z2023,Z2023⟩,⟨(R u121 Z3026 121),(R Z7128 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4232 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4520,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1282 u91 91),Z5415,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2408,Z6544,Z2408,Z2408⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4752 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1564,Z5722,Z1564,Z1564⟩,⟨Z2639,Z6779,Z2639,Z2639⟩,⟨Z3794,(R Z7738 u95 95),Z3794,Z3794⟩⟩,⟨⟨Z653,Z4938,Z653,Z653⟩,⟨(R u117 Z1907 117),Z6018,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7023,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,(R Z4048 u78 78)⟩,⟨⟨(R Z779 u32 32),(R Z5186 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u120 Z2068 120),Z6262,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7182,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4285⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4625 u45 45) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1337,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1337,Z1337⟩,⟨Z2446,(R Z6596 u95 95),Z2446,Z2446⟩,⟨Z3582,Z7468,Z3582,Z3582⟩⟩,⟨⟨(R Z462 u42 42),(R Z4792 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u1 Z1663 1),(R (R Z5794 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u84 84),Z6808,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3866⟩,⟨⟨Z669,(R (R Z5021 u45 45) u109 109),Z669,Z669⟩,⟨Z1950,Z6074,Z1950,Z1950⟩,⟨(R u121 Z2937 121),(R Z7059 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4136 u86 86)⟩,⟨⟨Z882,(R Z5234 u87 87),Z882,Z882⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6322,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3258 u128 128),(R Z7239 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4656,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1432 96),Z5558,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u64 Z2474 64),Z6702,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3641,(R Z7536 u95 95),Z3641,Z3641⟩⟩,⟨⟨(R Z543 u91 91),(R Z4823 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1782,(R (R Z5827 u45 45) u109 109),Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z6852 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3902 u86 86)⟩,⟨⟨Z714,(R (R Z5072 u86 86) u87 87),Z714,Z714⟩,⟨Z1974,(R Z6134 u95 95),Z1974,Z1974⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7093,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4185 u86 86)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5311 u87 87),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2232,Z6380,Z2232,Z2232⟩,⟨Z3355,Z7316,Z3355,Z3355⟩,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4481 u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u24 24),(R (R Z5391 u45 45) u109 109),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2362,(R Z6500 u95 95),Z2362,Z2362⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨Z303,Z4722,Z303,Z303⟩,⟨Z1508,(R (R Z5684 u45 45) u109 109),Z1508,Z1508⟩,⟨Z2582,Z6754,Z2582,Z2582⟩,⟨Z3754,Z7693,Z3754,Z3754⟩⟩,⟨⟨Z599,(R (R (R Z4881 u45 45) u78 78) u109 109),Z599,Z599⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5974,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u53 Z2818 53),Z6935,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4021 u78 78)⟩,⟨⟨Z746,(R Z5163 u86 86),Z746,Z746⟩,⟨Z2027,Z6202,Z2027,Z2027⟩,⟨(R u121 Z3037 121),(R Z7139 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4545,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,(R Z5424 u91 91),Z1302,Z1302⟩,⟨Z2418,Z6556,Z2418,Z2418⟩,⟨Z3530,Z7447,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4766 u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1568,(R (R Z5727 u45 45) u109 109),Z1568,Z1568⟩,⟨Z2665,(R Z6784 u95 95),Z2665,Z2665⟩,⟨Z3806,Z7763,Z3806,Z3806⟩⟩,⟨⟨Z657,(R Z4959 u91 91),Z657,Z657⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u57 Z2918 57),Z7040,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4066⟩,⟨⟨(R Z783 u32 32),(R Z5196 u87 87),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R u64 Z3172 64),(R Z7193 u95 95),(R u64 Z3172 64),(R u64 Z3172 64)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4632 u45 45) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1346,(R Z5494 u91 91),Z1346,Z1346⟩,⟨(R Z2450 u109 109),Z6618,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3589,Z7484,Z3589,Z3589⟩⟩,⟨⟨(R Z487 u78 78),(R Z4798 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1706,Z5805,Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6816,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3875⟩,⟨⟨Z676,(R (R Z5034 u45 45) u109 109),Z676,Z676⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨(R u121 Z2942 121),Z7069,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4161 u86 86)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5277 u45 45) u87 87) u109 109),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u106 Z2187 106),Z6338,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3263 u95 95),Z7253,(R Z3263 u95 95),(R Z3263 u95 95)⟩,(R (R (R Z4340 u45 45) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4670,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1447,(R (R Z5563 u45 45) u109 109),Z1447,Z1447⟩,⟨(R u108 Z2487 108),Z6720,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3651,(R Z7579 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z548 4),(R Z4850 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1796,(R (R Z5835 u45 45) u109 109),Z1796,Z1796⟩,⟨(R u117 Z2751 117),Z6870,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3976 u78 78)⟩,⟨⟨Z718,(R Z5081 u86 86),Z718,Z718⟩,⟨Z1982,Z6146,Z1982,Z1982⟩,⟨(R u121 Z2979 121),Z7099,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4192 u87 87)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6406,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3373,Z7343,Z3373,Z3373⟩,(R (R Z4389 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4398,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z5331,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u108 Z2274 108),Z6422,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3385,Z7359,Z3385,Z3385⟩⟩,⟨⟨Z228,Z4685,Z228,Z228⟩,⟨Z1479,Z5571,Z1479,Z1479⟩,⟨(R u108 Z2498 108),Z6735,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3677,Z7586,Z3677,Z3677⟩⟩,⟨⟨(R u4 Z563 4),(R Z4856 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1816,Z5852,Z1816,Z1816⟩,⟨(R u53 Z2761 53),Z6890,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3987 u78 78)⟩,⟨⟨Z723,(R (R Z5100 u86 86) u91 91),Z723,Z723⟩,⟨Z2005,Z6172,Z2005,Z2005⟩,⟨(R u57 Z3002 57),(R Z7119 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4496,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),Z5397,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2386 106),Z6512,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3456,(R Z7414 u95 95),Z3456,Z3456⟩⟩,⟨⟨(R Z329 u72 72),Z4730,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1519,Z5691,Z1519,Z1519⟩,⟨Z2608,Z6768,Z2608,Z2608⟩,⟨Z3780,(R Z7702 u95 95),Z3780,Z3780⟩⟩,⟨⟨Z637,(R Z4887 u78 78),Z637,Z637⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5993 u95 95),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6982,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4032 u78 78)⟩,⟨⟨(R Z755 u95 95),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z2052,Z6226,Z2052,Z2052⟩,⟨(R u108 Z3086 108),Z7150,(R u108 Z3086 108),(R u108 Z3086 108)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4596,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1317,(R Z5453 u91 91),Z1317,Z1317⟩,⟨Z2426,(R Z6576 u95 95),Z2426,Z2426⟩,⟨Z3540,(R Z7455 u95 95),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4777 u78 78) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1573,Z5750,Z1573,Z1573⟩,⟨(R u120 Z2693 120),Z6793,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3833,(R Z7783 u95 95),Z3833,Z3833⟩⟩,⟨⟨Z662,Z4976,Z662,Z662⟩,⟨Z1935,Z6046,Z1935,Z1935⟩,⟨(R u121 Z2930 121),Z7047,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z5215 u87 87) u91 91),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6298,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3206 u128 128),(R Z7206 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4305⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4644 u45 45) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1394,(R Z5507 u91 91),Z1394,Z1394⟩,⟨Z2458,Z6642,Z2458,Z2458⟩,⟨Z3596,Z7499,Z3596,Z3596⟩⟩,⟨⟨Z517,(R (R Z4808 u78 78) u91 91),Z517,Z517⟩,⟨(R u106 Z1743 106),(R (R Z5818 u45 45) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2739 117),(R Z6839 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3880⟩,⟨⟨Z707,Z5042,Z707,Z707⟩,⟨Z1966,Z6106,Z1966,Z1966⟩,⟨(R u57 Z2948 57),Z7076,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4170 u86 86)⟩,⟨⟨Z938,(R (R (R Z5290 u45 45) u87 87) u109 109),Z938,Z938⟩,⟨(R u108 Z2220 108),Z6362,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3319,Z7296,Z3319,Z3319⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4410,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z5339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6434,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3413,(R Z7368 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z250,Z4690,Z250,Z250⟩,⟨(R Z1497 u95 95),Z5585,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6740,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3684,(R Z7597 u95 95),Z3684,Z3684⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z4873 u78 78),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R u4 Z1825 4),Z5868,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6908 u95 95),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z733,(R Z5109 u86 86),Z733,Z733⟩,⟨Z2012,Z6182,Z2012,Z2012⟩,⟨(R u57 Z3012 57),Z7124,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4228 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4506,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨Z3472,Z7421,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1533,Z5718,Z1533,Z1533⟩,⟨Z2623,Z6775,Z2623,Z2623⟩,⟨Z3787,(R Z7734 u95 95),Z3787,Z3787⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4903 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u53 Z1874 53),Z6006,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z7005 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4044 u78 78)⟩,⟨⟨Z762,(R Z5181 u86 86),Z762,Z762⟩,⟨(R u120 Z2062 120),Z6256,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7173,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4281 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4620,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1331,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1331,Z1331⟩,⟨Z2436,(R Z6590 u95 95),Z2436,Z2436⟩,⟨Z3575,Z7461,Z3575,Z3575⟩⟩,⟨⟨Z436,(R Z4787 u78 78),Z436,Z436⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5790 u45 45) u109 109),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u120 Z2704 120),Z6798,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3854,Z7819,Z3854,Z3854⟩⟩,⟨⟨Z666,(R (R Z5004 u45 45) u109 109),Z666,Z666⟩,⟨Z1946,Z6060,Z1946,Z1946⟩,⟨(R u121 Z2934 121),Z7055,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5227 u45 45) u87 87) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6314 u95 95),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3211,Z7223,Z3211,Z3211⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4650,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1418,(R (R Z5534 u45 45) u109 109),Z1418,Z1418⟩,⟨(R u64 Z2468 64),Z6666,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3633,(R Z7522 u95 95),Z3633,Z3633⟩⟩,⟨⟨Z532,(R (R (R Z4818 u45 45) u78 78) u109 109),Z532,Z532⟩,⟨(R u106 Z1755 106),(R (R Z5823 u45 45) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2743 117),Z6846,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3884⟩,⟨⟨Z711,Z5056,Z711,Z711⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u57 Z2955 57),Z7082,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4181 u86 86)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5298 u87 87),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u108 Z2225 108),Z6370,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,Z7303,Z3351,Z3351⟩,(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u24 24),(R (R Z5365 u45 45) u109 109),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2287 108),Z6494,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3420,Z7385,Z3420,Z3420⟩⟩,⟨⟨Z281,Z4704,Z281,Z281⟩,⟨Z1505,Z5679,Z1505,Z1505⟩,⟨Z2560,Z6746,Z2560,Z2560⟩,⟨Z3691,(R Z7603 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1837 4),Z5966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),(R Z6923 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R (R Z4017 u45 45) u78 78) u109 109)⟩,⟨⟨Z740,(R (R (R Z5130 u45 45) u86 86) u109 109),Z740,Z740⟩,⟨Z2024,Z6196,Z2024,Z2024⟩,⟨(R u121 Z3027 121),Z7133,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4242 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4521 u45 45) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1288,Z5416,Z1288,Z1288⟩,⟨Z2409,Z6546,Z2409,Z2409⟩,⟨Z3500,Z7440,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4754 u78 78) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1565,Z5723,Z1565,Z1565⟩,⟨Z2660,Z6780,Z2660,Z2660⟩,⟨Z3797,(R Z7739 u95 95),Z3797,Z3797⟩⟩,⟨⟨Z654,Z4951,Z654,Z654⟩,⟨(R u117 Z1909 117),Z6022,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7031,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,(R Z4054 u87 87)⟩,⟨⟨Z780,(R Z5190 u86 86),Z780,Z780⟩,⟨(R u120 Z2070 120),Z6266,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7184,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4626 u45 45) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1338,(R Z5488 u91 91),Z1338,Z1338⟩,⟨Z2447,Z6602,Z2447,Z2447⟩,⟨Z3583,Z7475,Z3583,Z3583⟩⟩,⟨⟨(R Z464 u42 42),(R Z4794 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1689 65),(R (R Z5795 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z6809 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3868⟩,⟨⟨Z670,Z5022,Z670,Z670⟩,⟨Z1952,Z6076,Z1952,Z1952⟩,⟨(R u121 Z2938 121),Z7062,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R Z4157 u45 45) u86 86) u109 109)⟩,⟨⟨Z885,(R Z5257 u87 87),Z885,Z885⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6326,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7242,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4665,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1433 96),(R (R Z5559 u45 45) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u108 Z2481 108),Z6704,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3642,(R Z7537 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R Z544 u91 91),(R Z4824 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1787,(R (R Z5829 u45 45) u109 109),Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z6853 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3910⟩,⟨⟨Z715,(R Z5074 u86 86),Z715,Z715⟩,⟨Z1975,(R Z6136 u95 95),Z1975,Z1975⟩,⟨(R u121 Z2976 121),Z7096,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4186 u86 86)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5312 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3357,(R Z7323 u95 95),Z3357,Z3357⟩,(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4482 u45 45) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R (R Z5392 u45 45) u109 109),Z1146,Z1146⟩,⟨Z2363,Z6502,Z2363,Z2363⟩,⟨Z3427,(R Z7402 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z304,Z4724,Z304,Z304⟩,⟨Z1509,(R (R Z5685 u45 45) u109 109),Z1509,Z1509⟩,⟨Z2583,(R Z6755 u95 95),Z2583,Z2583⟩,⟨Z3756,Z7694,Z3756,Z3756⟩⟩,⟨⟨Z602,(R (R (R Z4882 u45 45) u78 78) u109 109),Z602,Z602⟩,⟨(R u68 Z1854 68),Z5976,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R Z6937 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4024 u78 78)⟩,⟨⟨Z749,(R Z5164 u86 86),Z749,Z749⟩,⟨Z2028,Z6206,Z2028,Z2028⟩,⟨(R u121 Z3039 121),(R Z7141 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4548,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1305,(R Z5428 u91 91),Z1305,Z1305⟩,⟨Z2419,Z6562,Z2419,Z2419⟩,⟨Z3531,Z7449,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4767 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1569,(R (R Z5729 u45 45) u109 109),Z1569,Z1569⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,⟨Z3808,Z7764,Z3808,Z3808⟩⟩,⟨⟨Z658,(R Z4960 u91 91),Z658,Z658⟩,⟨Z1926,Z6038,Z1926,Z1926⟩,⟨(R u57 Z2920 57),Z7042,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4068⟩,⟨⟨(R Z784 u32 32),(R Z5199 u87 87),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6282,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u64 Z3174 64),Z7196,(R u64 Z3174 64),(R u64 Z3174 64)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4637 u45 45) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1347,(R Z5498 u91 91),Z1347,Z1347⟩,⟨(R Z2451 u109 109),Z6622,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩,⟨⟨Z493,(R (R Z4799 u78 78) u91 91),Z493,Z493⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6829,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3876⟩,⟨⟨Z677,(R (R Z5035 u45 45) u109 109),Z677,Z677⟩,⟨Z1959,Z6092,Z1959,Z1959⟩,⟨(R u121 Z2943 121),Z7071,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4162 u86 86)⟩,⟨⟨(R Z914 u84 84),(R Z5283 u87 87),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2189,Z6340,Z2189,Z2189⟩,⟨(R u64 Z3265 64),(R Z7259 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩,(R Z4341 u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4672,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1450,(R (R Z5564 u45 45) u109 109),Z1450,Z1450⟩,⟨Z2489,Z6725,Z2489,Z2489⟩,⟨Z3671,Z7580,Z3671,Z3671⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1799,(R (R Z5836 u45 45) u109 109),Z1799,Z1799⟩,⟨(R u117 Z2752 117),Z6871,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨Z719,(R Z5086 u86 86),Z719,Z719⟩,⟨Z1984,Z6154,Z1984,Z1984⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7101,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u4 Z984 4),(R Z5320 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6412,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3375,(R Z7344 u95 95),Z3375,Z3375⟩,(R (R Z4390 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4400,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R Z5332 u45 45) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u108 Z2275 108),Z6424,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3386,(R Z7364 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z243,Z4686,Z243,Z243⟩,⟨Z1481,Z5575,Z1481,Z1481⟩,⟨(R Z2504 u128 128),Z6737,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3680,(R Z7588 u95 95),Z3680,Z3680⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u53 Z2762 53),Z6897,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3988 u78 78)⟩,⟨⟨Z724,(R (R Z5101 u86 86) u91 91),Z724,Z724⟩,⟨Z2007,Z6174,Z2007,Z2007⟩,⟨(R u57 Z3003 57),Z7120,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R (R Z4222 u45 45) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1248 57),Z5398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2388,Z6518,Z2388,Z2388⟩,⟨Z3469,Z7415,Z3469,Z3469⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),Z4732,(R (R Z330 u72 72) u87 87),(R (R Z330 u72 72) u87 87)⟩,⟨Z1520,Z5692,Z1520,Z1520⟩,⟨Z2609,Z6769,Z2609,Z2609⟩,⟨Z3783,(R Z7703 u95 95),Z3783,Z3783⟩⟩,⟨⟨Z639,(R Z4888 u78 78),Z639,Z639⟩,⟨(R u68 Z1863 68),(R Z5994 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6983 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4040 u78 78)⟩,⟨⟨(R Z756 u95 95),(R (R (R Z5171 u45 45) u86 86) u109 109),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z2053 u56 56),Z6234,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u108 Z3092 108),Z7159,(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4260⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4604,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1320,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1320,Z1320⟩,⟨Z2433,(R Z6578 u95 95),Z2433,Z2433⟩,⟨Z3566,(R Z7457 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4783 u78 78) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1576 u32 32),Z5751,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u120 Z2697 120),Z6795,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3837,(R Z7784 u95 95),Z3837,Z3837⟩⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u121 Z2931 121),Z7049,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨Z811,(R (R Z5217 u87 87) u91 91),Z811,Z811⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6306,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3207 u128 128),Z7217,(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4306⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R (R Z4646 u45 45) u109 109),(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1398,(R Z5508 u91 91),Z1398,Z1398⟩,⟨(R u64 Z2462 64),Z6646,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3611,Z7512,Z3611,Z3611⟩⟩,⟨⟨Z518,(R (R Z4811 u78 78) u91 91),Z518,Z518⟩,⟨(R u106 Z1749 106),(R (R Z5820 u45 45) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2740 117),Z6842,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3881⟩,⟨⟨Z708,Z5046,Z708,Z708⟩,⟨Z1968,Z6110,Z1968,Z1968⟩,⟨(R u57 Z2950 57),Z7078,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4172 u86 86)⟩,⟨⟨Z940,(R (R (R Z5291 u45 45) u87 87) u109 109),Z940,Z940⟩,⟨(R u108 Z2221 108),Z6364,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3327,Z7297,Z3327,Z3327⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5354,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6436,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3415,Z7373,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z4692,(R (R (R Z275 u72 72) u78 78) u86 86),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1498,Z5586,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6742,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3686,(R Z7598 u95 95),Z3686,Z3686⟩⟩,⟨⟨(R u68 Z583 68),(R Z4874 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6910,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R Z3996 u78 78)⟩,⟨⟨Z735,(R Z5112 u86 86),Z735,Z735⟩,⟨Z2013,Z6184,Z2013,Z2013⟩,⟨(R u57 Z3013 57),Z7125,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4229 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4508,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2406,Z6540,Z2406,Z2406⟩,⟨Z3475,(R Z7435 u95 95),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z341 4),(R Z4748 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1539 96),Z5719,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2634,Z6776,Z2634,Z2634⟩,⟨Z3789,(R Z7735 u95 95),Z3789,Z3789⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4920 u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u117 Z1900 117),Z6014,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u88 Z2895 88) 120),(R Z7006 u95 95),(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,(R Z4045 u78 78)⟩,⟨⟨Z771,(R Z5182 u86 86),Z771,Z771⟩,⟨(R u120 Z2064 120),(R Z6258 u95 95),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7175,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4282 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4621 u45 45) u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1335,(R (R (R Z5485 u45 45) u91 91) u109 109),Z1335,Z1335⟩,⟨Z2437,(R Z6592 u95 95),Z2437,Z2437⟩,⟨Z3577,Z7462,Z3577,Z3577⟩⟩,⟨⟨Z440,(R Z4788 u78 78),Z440,Z440⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5791 u45 45) u109 109),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2706,Z6802,Z2706,Z2706⟩,⟨Z3858,Z7827,Z3858,Z3858⟩⟩,⟨⟨Z667,Z5005,Z667,Z667⟩,⟨Z1948,Z6064,Z1948,Z1948⟩,⟨(R u121 Z2935 121),Z7057,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5228 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6316 u95 95),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u64 Z3221 64),Z7225,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4652,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1419 u32 32),(R (R Z5551 u45 45) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2469,Z6690,Z2469,Z2469⟩,⟨Z3635,(R Z7531 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R Z540 u91 91),(R Z4819 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1761,(R (R Z5825 u45 45) u109 109),Z1761,Z1761⟩,⟨(R u117 Z2744 117),(R Z6848 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3886⟩,⟨⟨Z712,(R (R Z5070 u86 86) u87 87),Z712,Z712⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u121 Z2973 121),Z7084,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4182 u86 86)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5302 u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2226,Z6372,Z2226,Z2226⟩,⟨Z3352,Z7304,Z3352,Z3352⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u24 24),(R (R Z5382 u45 45) u109 109),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2293 108),Z6496,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3422,Z7392,Z3422,Z3422⟩⟩,⟨⟨Z291,Z4706,Z291,Z291⟩,⟨Z1506,(R (R Z5680 u45 45) u109 109),Z1506,Z1506⟩,⟨Z2576,Z6749,Z2576,Z2576⟩,⟨Z3696,Z7619,Z3696,Z3696⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R u68 Z1848 68),Z5969,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6929,Z2806,Z2806⟩,(R (R (R Z4018 u45 45) u78 78) u109 109)⟩,⟨⟨Z742,(R Z5137 u86 86),Z742,Z742⟩,⟨Z2025,(R Z6198 u95 95),Z2025,Z2025⟩,⟨(R u121 Z3028 121),Z7134,(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4524 u45 45) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,Z5417,Z1299,Z1299⟩,⟨Z2410,Z6548,Z2410,Z2410⟩,⟨Z3505,Z7442,Z3505,Z3505⟩⟩,⟨⟨Z387,(R (R Z4759 u78 78) u86 86),Z387,Z387⟩,⟨Z1566,Z5724,Z1566,Z1566⟩,⟨Z2661,Z6782,Z2661,Z2661⟩,⟨Z3801,Z7750,Z3801,Z3801⟩⟩,⟨⟨Z655,(R Z4952 u91 91),Z655,Z655⟩,⟨(R u117 Z1913 117),Z6030,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u120 Z2906 120) u128 128),Z7038,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,Z4058⟩,⟨⟨(R Z781 u32 32),(R Z5191 u86 86),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u120 Z2073 120),Z6270,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7189,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4628 u45 45) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1339,(R Z5492 u91 91),Z1339,Z1339⟩,⟨(R Z2448 u109 109),Z6606,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3585,Z7477,Z3585,Z3585⟩⟩,⟨⟨(R Z466 u42 42),(R Z4796 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u65 Z1698 65),Z5800,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),Z6812,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3873⟩,⟨⟨Z671,(R (R Z5029 u45 45) u109 109),Z671,Z671⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u121 Z2939 121),Z7064,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4158 u45 45) u86 86) u109 109)⟩,⟨⟨Z888,(R (R (R Z5260 u45 45) u87 87) u109 109),Z888,Z888⟩,⟨(R u106 Z2179 106),Z6334,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7244,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4666,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1439 96),(R (R Z5560 u45 45) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2484,Z6713,Z2484,Z2484⟩,⟨Z3645,Z7562,Z3645,Z3645⟩⟩,⟨⟨(R Z545 u91 91),(R Z4825 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1788,(R (R Z5830 u45 45) u109 109),Z1788,Z1788⟩,⟨(R u117 Z2749 117),(R Z6854 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3966⟩,⟨⟨Z716,(R Z5079 u86 86),Z716,Z716⟩,⟨Z1976,Z6138,Z1976,Z1976⟩,⟨(R u121 Z2977 121),Z7097,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4188 u86 86)⟩,⟨⟨(R u4 Z973 4),(R Z5315 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2234,Z6390,Z2234,Z2234⟩,⟨Z3359,Z7328,Z3359,Z3359⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4485,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R (R Z5394 u45 45) u109 109),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2364,Z6506,Z2364,Z2364⟩,⟨Z3428,Z7405,Z3428,Z3428⟩⟩,⟨⟨Z307,Z4726,Z307,Z307⟩,⟨Z1510,(R (R Z5686 u45 45) u109 109),Z1510,Z1510⟩,⟨Z2585,Z6760,Z2585,Z2585⟩,⟨Z3763,(R Z7697 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z620,(R Z4883 u78 78),Z620,Z620⟩,⟨(R u68 Z1857 68),Z5978,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z6940,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4025 u78 78)⟩,⟨⟨(R Z752 u95 95),(R (R (R Z5165 u45 45) u86 86) u109 109),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z2029,Z6210,Z2029,Z2029⟩,⟨Z3052,(R Z7142 u95 95),Z3052,Z3052⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4552,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1310,(R Z5447 u91 91),Z1310,Z1310⟩,⟨Z2420,Z6564,Z2420,Z2420⟩,⟨Z3533,Z7450,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4768 u78 78) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1570,(R (R Z5730 u45 45) u109 109),Z1570,Z1570⟩,⟨Z2668,Z6789,Z2668,Z2668⟩,⟨Z3809,Z7766,Z3809,Z3809⟩⟩,⟨⟨Z659,(R Z4963 u91 91),Z659,Z659⟩,⟨Z1929,Z6040,Z1929,Z1929⟩,⟨(R u57 Z2926 57),Z7043,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4092 u45 45) u109 109)⟩,⟨⟨(R u96 Z790 96),(R Z5207 u87 87),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6284,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3183,Z7198,Z3183,Z3183⟩,Z4294⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4638 u45 45) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1349,(R Z5500 u91 91),Z1349,Z1349⟩,⟨Z2452,Z6630,Z2452,Z2452⟩,⟨Z3593,Z7491,Z3593,Z3593⟩⟩,⟨⟨Z512,(R (R Z4804 u78 78) u91 91),Z512,Z512⟩,⟨(R Z1734 u42 42),Z5809,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),(R Z6830 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3877⟩,⟨⟨Z678,Z5039,Z678,Z678⟩,⟨Z1961,Z6094,Z1961,Z1961⟩,⟨(R u121 Z2944 121),Z7072,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4164 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z5284 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,⟨(R u64 Z3267 64),(R Z7261 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4674,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1469,(R (R Z5565 u45 45) u109 109),Z1469,Z1469⟩,⟨(R u108 Z2491 108),Z6727,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩,⟨⟨(R u4 Z554 4),(R Z4852 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1813,(R (R Z5837 u45 45) u109 109),Z1813,Z1813⟩,⟨(R u53 Z2758 53),Z6878,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z720,(R Z5087 u86 86),Z720,Z720⟩,⟨Z1986,Z6158,Z1986,Z1986⟩,⟨(R u121 Z2981 121),Z7103,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨(R u4 Z986 4),(R Z5322 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6414 u95 95),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3376,Z7349,Z3376,Z3376⟩,(R (R Z4392 u45 45) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21704 ok21704)
